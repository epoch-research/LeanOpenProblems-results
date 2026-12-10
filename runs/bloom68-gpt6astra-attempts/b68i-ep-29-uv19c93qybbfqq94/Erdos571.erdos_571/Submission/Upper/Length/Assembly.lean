import Submission.Upper.Interface
import Submission.Upper.Length.Trees
import Submission.Upper.Length.Iteration

/-! The final two-apex graph copy from disjoint chains and equal-length arms. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Erdos571.Upper.Length
open Finset Function SimpleGraph CompleteTree ApexSubdivision

private def pairEdge (m : ℕ) (e : Fin m × Fin m) :
    Edge (completeBipartiteGraph (Fin m) (Fin m)) (bicliqueSide m) :=
  ⟨(Sum.inl e.1, Sum.inr e.2), by simp [completeBipartiteGraph], rfl, rfl⟩

private noncomputable def edgeEquiv (m : ℕ) : (Fin m × Fin m) ≃
    Edge (completeBipartiteGraph (Fin m) (Fin m)) (bicliqueSide m) :=
  Equiv.ofBijective (pairEdge m) ⟨by
    intro a b hab
    have h := congrArg Subtype.val hab
    have h' : a.1 = b.1 ∧ a.2 = b.2 := by simpa [pairEdge] using h
    exact Prod.ext h'.1 h'.2,
    by
      rintro ⟨⟨x, y⟩, hxy, hx, hy⟩
      cases x with
      | inl a =>
        cases y with
        | inl b => simp [bicliqueSide] at hy
        | inr b => exact ⟨(a, b), rfl⟩
      | inr a => simp [bicliqueSide] at hx⟩

/-- A pair-indexed version of the actual `PathSystem` interface. -/
theorem universal_of_pair_paths {V : Type*} (G : SimpleGraph V) (ell m : ℕ)
    (core : (Fin m ⊕ Fin m) ↪ V) (apex : Bool ↪ V)
    (hcore : ∀ w c, core w ≠ apex c)
    (hadj : ∀ w, G.Adj (apex (bicliqueSide m w)) (core w))
    (p : (Fin m × Fin m) → FPath G (ell - 1 + 1))
    (hs : ∀ e, (p e).val.start = core (.inl e.1))
    (ht : ∀ e, (p e).val.finish = core (.inr e.2))
    (hicore : ∀ e v, v ∈ (p e).interior → ∀ w, v ≠ core w)
    (hiapex : ∀ e v, v ∈ (p e).interior → ∀ c, v ≠ apex c)
    (hidisj : ∀ e e', e ≠ e' → Disjoint (p e).interior (p e').interior) :
    universalGraph ell m ⊑ G := by
  classical
  let E := edgeEquiv m
  have P : PathSystem (completeBipartiteGraph (Fin m) (Fin m)) (bicliqueSide m)
      (ell - 1) G := {
    proper_side := by
      intro u v huv
      cases u <;> cases v <;> simp_all [completeBipartiteGraph, bicliqueSide]
    core := core
    apex := apex
    core_apex := hcore
    path := fun e => p (E.symm e)
    start := by
      intro e
      obtain ⟨e, rfl⟩ := E.surjective e
      change (p (E.symm (E e))).val.start = core (.inl e.1)
      rw [E.symm_apply_apply]
      exact hs e
    finish := by
      intro e
      obtain ⟨e, rfl⟩ := E.surjective e
      change (p (E.symm (E e))).val.finish = core (.inr e.2)
      rw [E.symm_apply_apply]
      exact ht e
    apex_adj := hadj
    inner_core := fun e i w => hicore (E.symm e) _ ((p (E.symm e)).inner_mem i) w
    inner_apex := fun e i c => hiapex (E.symm e) _ ((p (E.symm e)).inner_mem i) c
    inner_disjoint := by
      intro e e' hne i i' heq
      exact Finset.disjoint_left.mp (hidisj (E.symm e) (E.symm e')
        (fun h => hne (E.symm.injective h)))
        ((p (E.symm e)).inner_mem i) (heq ▸ (p (E.symm e')).inner_mem i') }
  exact ⟨P.toCopy⟩

/-- Complete the lengths using actual right-hand tree arms. All three kinds
of separation (cores, apices, and distinct edge interiors) are checked here.
The case `r=0` is included: then an arm is a zero-edge path. -/
theorem complete_from_chains {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (ell m k r : ℕ) (hell : 1 ≤ ell) (hlen : k + r = ell)
    (f : (CompleteTree.graph m (r + 1)).Copy G)
    (left : Fin m ↪ V) (s : V)
    (hleft : ∀ a, left a ∉ copyVertices f) (hs : s ∉ copyVertices f)
    (hls : ∀ a, left a ≠ s) (hadj : ∀ a, G.Adj s (left a))
    (p : (Fin m × Fin m) → FPath G k)
    (hstart : ∀ e, (p e).val.start = left e.1)
    (hfinish : ∀ e, (p e).val.finish =
      f (leaf m (r + 1) (Fin.cons e.2 (fun _ => e.1))))
    (havoid : ∀ e, Disjoint (p e).interior
      (copyVertices f ∪ univ.image left ∪ {s}))
    (hdisj : ∀ e e', e ≠ e' → Disjoint (p e).interior (p e').interior) :
    universalGraph ell m ⊑ G := by
  classical
  let right (b : Fin m) : V := f (some (b, root m r))
  let u := f (root m (r + 1))
  let core : (Fin m ⊕ Fin m) ↪ V := {
    toFun := Sum.elim left right
    inj' := by
      intro x y heq
      cases x with
      | inl a =>
        cases y with
        | inl a' => exact congrArg Sum.inl (left.injective heq)
        | inr b => exact (hleft a ((mem_copyVertices f _).mpr ⟨_, heq.symm⟩)).elim
      | inr b =>
        cases y with
        | inl a => exact (hleft a ((mem_copyVertices f _).mpr ⟨_, heq⟩)).elim
        | inr b' =>
          have h := congrArg Prod.fst (Option.some.inj (f.injective heq))
          exact congrArg Sum.inr h }
  let apex : Bool ↪ V := {
    toFun := fun c => if c then u else s
    inj' := by
      intro c c' heq
      cases c <;> cases c'
      · rfl
      · exact (hs ((mem_copyVertices f _).mpr ⟨_, heq.symm⟩)).elim
      · exact (hs ((mem_copyVertices f _).mpr ⟨_, heq⟩)).elim
      · rfl }
  have hcore : ∀ w c, core w ≠ apex c := by
    intro w c
    cases w with
    | inl a =>
      cases c
      · exact hls a
      · intro heq
        exact hleft a ((mem_copyVertices f _).mpr ⟨_, heq.symm⟩)
    | inr b =>
      cases c
      · intro heq
        exact hs ((mem_copyVertices f _).mpr ⟨_, heq⟩)
      · intro heq
        have he := f.injective heq
        cases he
  have hadj' : ∀ w, G.Adj (apex (bicliqueSide m w)) (core w) := by
    intro w
    cases w with
    | inl a => exact hadj a
    | inr b => exact f.toHom.map_rel (root_child_adj m r b)
  let arms (e : Fin m × Fin m) := (arm m r e.1 e.2).map f
  have arms_mem (e : Fin m × Fin m) (i : Fin (r + 1)) :
      (arms e).vertex i ∈ copyVertices f := mem_copyVertices_self f _
  have arms_start (e : Fin m × Fin m) : (arms e).val.start = right e.2 := by
    simp [arms, right]
  have arms_end (e : Fin m × Fin m) : (p e).val.finish = (arms e).reverse.val.start := by
    simpa [arms] using hfinish e
  have pavoid (e : Fin m × Fin m) : Disjoint (p e).interior (copyVertices f) :=
    Finset.disjoint_of_subset_right (fun _ h => mem_union_left _ (mem_union_left _ h)) (havoid e)
  have cross (e : Fin m × Fin m) : ∀ i j,
      (p e).vertex i = (arms e).reverse.vertex j → i = Fin.last k ∧ j = 0 := by
    apply FPath.cross_of_avoids _ _ (arms_end e)
    · intro hv
      rw [FPath.reverse_vertices] at hv
      obtain ⟨i, hi⟩ := (FPath.mem_vertices_iff _ _).mp hv
      exact hleft e.1 (hstart e ▸ hi ▸ arms_mem e i)
    · apply Finset.disjoint_of_subset_right _ (pavoid e)
      intro v hv
      rw [FPath.reverse_vertices] at hv
      obtain ⟨i, rfl⟩ := (FPath.mem_vertices_iff _ _).mp hv
      exact arms_mem e i
  let paths (e : Fin m × Fin m) : FPath G (ell - 1 + 1) :=
    ((p e).join (arms e).reverse (arms_end e) (cross e)).cast (by omega)
  have paths_start (e : Fin m × Fin m) : (paths e).val.start = core (.inl e.1) := by
    simpa [paths, core] using hstart e
  have paths_end (e : Fin m × Fin m) : (paths e).val.finish = right e.2 := by
    simpa [paths] using arms_start e
  have inner_cases (e : Fin m × Fin m) (v : V) (hv : v ∈ (paths e).interior) :
      v ∈ (p e).interior ∨ ∃ i : Fin (r + 1), 0 < i.val ∧ (arms e).vertex i = v := by
    have hv' : v ∈ ((p e).join (arms e).reverse (arms_end e) (cross e)).interior := by
      simpa [paths] using hv
    rcases FPath.join_interior_cases _ _ _ _ hv' with h | h
    · exact Or.inl h
    · rw [FPath.reverse_vertices] at h
      obtain ⟨i, hi⟩ := (FPath.mem_vertices_iff _ _).mp h
      refine Or.inr ⟨i, ?_, hi⟩
      by_contra hn
      have hz : i = 0 := Fin.ext (by simpa using Nat.eq_zero_of_not_pos hn)
      have heq : v = right e.2 := by
        rw [hz] at hi
        exact hi.symm.trans (arms_start e)
      exact (paths e).finish_not_mem_interior (by simpa [paths_end e, heq] using hv)
  have hicore : ∀ e v, v ∈ (paths e).interior → ∀ w, v ≠ core w := by
    intro e v hv w heq
    rcases inner_cases e v hv with h | ⟨i, hi, hiv⟩
    · apply Finset.disjoint_left.mp (havoid e) h
      cases w with
      | inl a => exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a, mem_univ _, heq.symm⟩))
      | inr b => exact mem_union_left _ (mem_union_left _ ((mem_copyVertices f _).mpr ⟨_, heq.symm⟩))
    · cases w with
      | inl a => exact hleft a (heq ▸ hiv ▸ arms_mem e i)
      | inr b =>
        have he : some (e.2, rayVertex m r e.1 i) = some (b, root m r) :=
          f.injective (hiv.trans heq)
        have hd := congrArg (depth m r) (congrArg Prod.snd (Option.some.inj he))
        simp only [depth_rayVertex, depth_root] at hd
        omega
  have hiapex : ∀ e v, v ∈ (paths e).interior → ∀ c, v ≠ apex c := by
    intro e v hv c heq
    rcases inner_cases e v hv with h | ⟨i, hi, hiv⟩
    · apply Finset.disjoint_left.mp (havoid e) h
      cases c
      · exact mem_union_right _ (mem_singleton.mpr heq)
      · exact mem_union_left _ (mem_union_left _ ((mem_copyVertices f _).mpr ⟨_, heq.symm⟩))
    · cases c
      · change v = s at heq
        exact hs (heq ▸ hiv ▸ arms_mem e i)
      · have he := f.injective (hiv.trans heq)
        cases he
  have hidisj : ∀ e e', e ≠ e' → Disjoint (paths e).interior (paths e').interior := by
    intro e e' hne
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    rcases inner_cases e v hv with h | ⟨i, hi, hiv⟩
    · rcases inner_cases e' v hv' with h' | ⟨i', hi', hiv'⟩
      · exact Finset.disjoint_left.mp (hdisj e e' hne) h h'
      · exact Finset.disjoint_left.mp (pavoid e) h (hiv' ▸ arms_mem e' i')
    · rcases inner_cases e' v hv' with h' | ⟨i', hi', hiv'⟩
      · exact Finset.disjoint_left.mp (pavoid e') h' (hiv ▸ arms_mem e i)
      · have he := f.injective (hiv.trans hiv'.symm)
        have he' := arm_eq m r e.1 e.2 e'.1 e'.2 i i' he
        exact hne (Prod.ext (he'.2.2 hi) he'.1)
  exact universal_of_pair_paths G ell m core apex hcore hadj' paths paths_start
    paths_end hicore hiapex hidisj

end Erdos571.Upper.Length
