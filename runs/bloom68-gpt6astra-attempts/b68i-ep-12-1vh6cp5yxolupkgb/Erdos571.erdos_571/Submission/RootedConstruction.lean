import Submission.RootedGraph

/-!
# The rooted all-edge subdivision/apex operation

`Mk F k` subdivides every old edge into `k` edges and joins the old nonroots
of each original colour to a new root. Only colours used by an old nonroot
supply a new root. In particular, no isolated apex is added.
-/

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.RootedGraph

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

variable (F : Turan.RootedGraph)

/-- Only the original nonroot colour classes give apices. -/
abbrev UsedColor := {c : Bool // ∃ v : F.Nonroots, F.color v.val = c}

noncomputable instance : Fintype F.UsedColor := Fintype.ofFinite _

abbrev MkVertex (k : ℕ) := F.UsedColor ⊕ (F.Vertex ⊕ (F.Edge × Fin (k - 1)))

/-- Inclusion into the shared two-apex vertex model. -/
def mkInclusion (k : ℕ) : F.MkVertex k ↪ ApexVertex F.graph F.color k :=
  (Function.Embedding.subtype _).sumMap (Function.Embedding.refl _)

def mkGraph (k : ℕ) : SimpleGraph (F.MkVertex k) :=
  (ApexSubdivision F.graph F.color k {v | v ∉ F.roots}).comap (F.mkInclusion k)

def mkRoot (k : ℕ) : F.MkVertex k → Prop
  | .inl _ => True
  | .inr (.inl v) => v ∈ F.roots
  | .inr (.inr _) => False

noncomputable def mkRoots (k : ℕ) : Finset (F.MkVertex k) :=
  Finset.univ.filter (F.mkRoot k)

@[simp] theorem mem_mkRoots (k : ℕ) (v : F.MkVertex k) :
    v ∈ F.mkRoots k ↔ F.mkRoot k v := by simp [mkRoots]

/-- The rooted construction; the useful length range is `0 < k`. -/
noncomputable abbrev Mk (k : ℕ) : Turan.RootedGraph where
  Vertex := F.MkVertex k
  fintype := inferInstance
  graph := F.mkGraph k
  roots := F.mkRoots k
  color := apexSubdivisionColor F.graph F.color k ∘ F.mkInclusion k
  proper := fun _ _ h => apexSubdivisionColor_proper F.graph F.color F.proper k _ h
  independent := by
    intro x y hx hy hxy
    simp only [mem_mkRoots] at hx hy
    rcases x with b | (v | ⟨e, i⟩) <;> rcases y with b' | (v' | ⟨e', i'⟩) <;>
      simp only [mkRoot] at hx hy <;>
      simp only [mkGraph, SimpleGraph.comap_adj, mkInclusion,
        Function.Embedding.sumMap, Function.Embedding.coe_subtype,
        ApexSubdivision, ApexAdj] at hxy
    all_goals first | contradiction | exact F.independent hx hy hxy.2 | exact hxy.1 hy | exact hxy.1 hx

/-- Nonroots of the construction are the old nonroots and all edge interiors. -/
noncomputable def mkNonrootsEquiv (k : ℕ) :
    (F.Mk k).Nonroots ≃ (F.Nonroots ⊕ (F.Edge × Fin (k - 1))) where
  toFun v := by
    rcases v with ⟨v, hv⟩
    rcases v with b | (v | p)
    · exact False.elim (hv (by simp [mkRoot]))
    · exact .inl ⟨v, by simpa [mkRoot] using hv⟩
    · exact .inr p
  invFun v := match v with
    | .inl v => ⟨.inr (.inl v.val), by simpa [mkRoot] using v.property⟩
    | .inr p => ⟨.inr (.inr p), by simp [mkRoot]⟩
  left_inv := by
    rintro ⟨v, hv⟩
    rcases v with b | (v | p)
    · exact False.elim (hv (by simp [mkRoot]))
    · rfl
    · rfl
  right_inv := by intro v; cases v <;> rfl

@[simp] theorem Mk_a (k : ℕ) : (F.Mk k).a = F.a + (k - 1) * F.b := by
  rw [← natCard_nonroots, Nat.card_congr (F.mkNonrootsEquiv k), Nat.card_sum,
    Nat.card_prod, Nat.card_fin, natCard_nonroots, Nat.card_eq_fintype_card]
  unfold b
  rw [Nat.mul_comm]

theorem Mk_roots_nonempty (k : ℕ) (h : F.roots.Nonempty) : (F.Mk k).roots.Nonempty := by
  obtain ⟨r, hr⟩ := h
  exact ⟨.inr (.inl r), by simpa [mkRoot] using hr⟩

theorem Mk_nonroots_nonempty (k : ℕ) (h : F.nonroots.Nonempty) :
    (F.Mk k).nonroots.Nonempty := by
  obtain ⟨v, hv⟩ := h
  refine ⟨.inr (.inl v), ?_⟩
  rw [mem_nonroots, mem_mkRoots]
  exact (F.mem_nonroots _).mp hv

def mkOld (k : ℕ) (v : F.Vertex) : F.MkVertex k := .inr (.inl v)
def mkInternal (k : ℕ) (e : F.Edge) (i : Fin (k - 1)) : F.MkVertex k := .inr (.inr (e, i))
def mkApex (k : ℕ) (v : F.Nonroots) : F.MkVertex k := .inl ⟨F.color v.val, v, rfl⟩

@[simp] theorem mkAdj_old_old (k : ℕ) (x y : F.Vertex) :
    (F.mkGraph k).Adj (F.mkOld k x) (F.mkOld k y) ↔ k = 1 ∧ F.graph.Adj x y := Iff.rfl

@[simp] theorem mkAdj_old_internal (k : ℕ) (v : F.Vertex) (e : F.Edge) (i : Fin (k - 1)) :
    (F.mkGraph k).Adj (F.mkOld k v) (F.mkInternal k e i) ↔
      (v = e.val.1 ∧ i.val = 0) ∨ (v = e.val.2 ∧ i.val + 1 = k - 1) := Iff.rfl

@[simp] theorem mkAdj_internal_internal (k : ℕ) (e f : F.Edge) (i j : Fin (k - 1)) :
    (F.mkGraph k).Adj (F.mkInternal k e i) (F.mkInternal k f j) ↔
      e = f ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := Iff.rfl

@[simp] theorem mkAdj_apex_old (k : ℕ) (b : F.UsedColor) (v : F.Vertex) :
    (F.mkGraph k).Adj (.inl b) (F.mkOld k v) ↔ v ∉ F.roots ∧ F.color v = b.val := Iff.rfl

theorem mkInternal_reachable_left (k : ℕ) (e : F.Edge) (i : Fin (k - 1)) :
    (F.mkGraph k).Reachable (F.mkOld k e.val.1) (F.mkInternal k e i) := by
  induction hi : i.val using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hn : n = 0
    · exact (mkAdj_old_internal F k _ _ i |>.2 (Or.inl ⟨rfl, by omega⟩)).reachable
    · let j : Fin (k - 1) := ⟨n - 1, by omega⟩
      exact (ih j.val (by dsimp [j]; omega) j rfl).trans
        ((mkAdj_internal_internal F k e e j i).2 ⟨rfl, Or.inl (by dsimp [j]; omega)⟩).reachable

theorem mkOld_reachable_of_adj {k : ℕ} (hk : 0 < k) {x y : F.Vertex}
    (h : F.graph.Adj x y) : (F.mkGraph k).Reachable (F.mkOld k x) (F.mkOld k y) := by
  by_cases hk1 : k = 1
  · exact ((F.mkAdj_old_old k x y).2 ⟨hk1, h⟩).reachable
  have reach : ∀ e : F.Edge, (F.mkGraph k).Reachable (F.mkOld k e.val.1) (F.mkOld k e.val.2) := by
    intro e
    let i : Fin (k - 1) := ⟨k - 2, by omega⟩
    exact (F.mkInternal_reachable_left k e i).trans
      ((F.mkAdj_old_internal k e.val.2 e i).2 (Or.inr ⟨rfl, by dsimp [i]; omega⟩)).symm.reachable
  have hne := F.proper h
  cases hx : F.color x <;> cases hy : F.color y
  · exact False.elim (hne (hx.trans hy.symm))
  · exact reach ⟨(x, y), h, hx, hy⟩
  · exact (reach ⟨(y, x), h.symm, hy, hx⟩).symm
  · exact False.elim (hne (hx.trans hy.symm))

theorem Mk_connected {k : ℕ} (hk : 0 < k) (hc : F.graph.Connected) :
    (F.Mk k).graph.Connected := by
  have oldreach : ∀ x y, (F.mkGraph k).Reachable (F.mkOld k x) (F.mkOld k y) := by
    intro x y
    obtain ⟨p⟩ := hc x y
    induction p with
    | nil => exact .rfl
    | cons h p ih => exact (F.mkOld_reachable_of_adj hk h).trans ih
  obtain ⟨r⟩ := hc.nonempty
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨F.mkOld k r, ?_⟩
  intro x
  rcases x with b | (v | ⟨e, i⟩)
  · obtain ⟨v, hv⟩ := b.property
    exact (oldreach r v.val).trans ((F.mkAdj_apex_old k b v.val).2 ⟨v.property, hv⟩).symm.reachable
  · exact oldreach r v
  · exact (oldreach r e.val.1).trans (F.mkInternal_reachable_left k e i)

theorem Mk_admissible {k : ℕ} (hk : 0 < k) (h : F.Admissible) : (F.Mk k).Admissible :=
  ⟨F.Mk_connected hk h.1, F.Mk_roots_nonempty k h.2.1, F.Mk_nonroots_nonempty k h.2.2⟩


/-- Left endpoint of the `j`th edge on the subdivided old edge. -/
def pathLeft {k : ℕ} (e : F.Edge) (j : Fin k) : F.MkVertex k :=
  if h : j.val = 0 then F.mkOld k e.val.1
  else F.mkInternal k e ⟨j.val - 1, by omega⟩

/-- Right endpoint of the `j`th edge on the subdivided old edge. -/
def pathRight {k : ℕ} (e : F.Edge) (j : Fin k) : F.MkVertex k :=
  if h : j.val + 1 = k then F.mkOld k e.val.2
  else F.mkInternal k e ⟨j.val, by omega⟩

theorem pathLeft_zero {k : ℕ} (e : F.Edge) (j : Fin k) (h : j.val = 0) :
    F.pathLeft e j = F.mkOld k e.val.1 := by simp [pathLeft, h]

theorem pathRight_last {k : ℕ} (e : F.Edge) (j : Fin k) (h : j.val + 1 = k) :
    F.pathRight e j = F.mkOld k e.val.2 := by simp [pathRight, h]

theorem pathLeft_internal {k : ℕ} (e : F.Edge) (j : Fin k) (i : Fin (k - 1))
    (h : j.val = i.val + 1) : F.pathLeft e j = F.mkInternal k e i := by
  have hj : j.val ≠ 0 := by omega
  simp only [pathLeft, dif_neg hj]
  congr 1
  apply Fin.ext
  simp [h]

theorem pathRight_internal {k : ℕ} (e : F.Edge) (j : Fin k) (i : Fin (k - 1))
    (h : j.val = i.val) : F.pathRight e j = F.mkInternal k e i := by
  have hj : j.val + 1 ≠ k := by omega
  simp only [pathRight, dif_neg hj]
  congr 1
  exact Fin.ext h

theorem path_adj {k : ℕ} (e : F.Edge) (j : Fin k) :
    (F.mkGraph k).Adj (F.pathLeft e j) (F.pathRight e j) := by
  unfold pathLeft pathRight
  split_ifs with h0 hlast hlast
  · exact (F.mkAdj_old_old k _ _).2 ⟨by omega, e.property.1⟩
  · exact (F.mkAdj_old_internal k _ _ _).2 (Or.inl ⟨rfl, h0⟩)
  · exact ((F.mkAdj_old_internal k _ _ _).2 (Or.inr ⟨rfl, by simp only; omega⟩)).symm
  · exact (F.mkAdj_internal_internal k _ _ _ _).2 ⟨rfl, Or.inl (by simp only; omega)⟩

/-- A rank used only to distinguish the direction of a subdivided path edge. -/
def pathRank (k : ℕ) : F.MkVertex k → ℕ
  | .inl _ => 0
  | .inr (.inl v) => if F.color v = false then 0 else k
  | .inr (.inr (_, i)) => i.val + 1

@[simp] theorem pathRank_left {k : ℕ} (e : F.Edge) (j : Fin k) :
    F.pathRank k (F.pathLeft e j) = j.val := by
  unfold pathLeft
  split_ifs with h
  · simp [pathRank, mkOld, e.property.2.1, h]
  · simp only [pathRank, mkInternal]
    omega

@[simp] theorem pathRank_right {k : ℕ} (e : F.Edge) (j : Fin k) :
    F.pathRank k (F.pathRight e j) = j.val + 1 := by
  unfold pathRight
  split_ifs with h
  · simp [pathRank, mkOld, e.property.2.2, h]
  · rfl

theorem pathEdge_injective (k : ℕ) : Function.Injective
    (fun p : F.Edge × Fin k => s(F.pathLeft p.1 p.2, F.pathRight p.1 p.2)) := by
  rintro ⟨e, j⟩ ⟨f, l⟩ h
  rcases Sym2.eq_iff.mp h with h | h
  · have hj : j = l := Fin.ext (by
      have := congrArg (F.pathRank k) h.1
      simpa only [pathRank_left] using this)
    subst l
    have hef : e = f := by
      by_cases h0 : j.val = 0
      · by_cases hlast : j.val + 1 = k
        · have h1 := h.1
          have h2 := h.2
          simp only [pathLeft, dif_pos h0, mkOld, Sum.inr.injEq, Sum.inl.injEq] at h1
          simp only [pathRight, dif_pos hlast, mkOld, Sum.inr.injEq, Sum.inl.injEq] at h2
          exact Subtype.ext (Prod.ext h1 h2)
        · have h2 := h.2
          simp only [pathRight, dif_neg hlast, mkInternal, Sum.inr.injEq, Prod.mk.injEq] at h2
          exact h2.1
      · have h1 := h.1
        simp only [pathLeft, dif_neg h0, mkInternal, Sum.inr.injEq, Prod.mk.injEq] at h1
        exact h1.1
    subst f
    rfl
  · have h1 := congrArg (F.pathRank k) h.1
    have h2 := congrArg (F.pathRank k) h.2
    simp only [pathRank_left, pathRank_right] at h1 h2
    omega

/-- Every new edge is either an apex edge or a labelled segment of an old edge. -/
abbrev MkEdge (k : ℕ) := F.Nonroots ⊕ (F.Edge × Fin k)

def mkEdge {k : ℕ} : F.MkEdge k → Sym2 (F.MkVertex k)
  | .inl v => s(F.mkApex k v, F.mkOld k v.val)
  | .inr (e, j) => s(F.pathLeft e j, F.pathRight e j)

theorem mkEdge_mem {k : ℕ} (e : F.MkEdge k) : F.mkEdge e ∈ (F.mkGraph k).edgeSet := by
  cases e with
  | inl v => exact (F.mkAdj_apex_old k _ _).2 ⟨v.property, rfl⟩
  | inr p => exact F.path_adj p.1 p.2

theorem mkEdge_injective (k : ℕ) : Function.Injective (@F.mkEdge k) := by
  intro x y h
  rcases x with v | ⟨e, j⟩ <;> rcases y with w | ⟨f, l⟩
  · have h' := Sym2.eq_iff.mp h
    simp only [mkApex, mkOld, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, false_and,
      or_false] at h'
    exact congrArg Sum.inl (Subtype.ext h'.2)
  · rcases Sym2.eq_iff.mp h with h | h
    · have h' := h.1
      simp only [mkApex, pathLeft, mkOld, mkInternal] at h'
      split_ifs at h'
    · have h' := h.1
      simp only [mkApex, pathRight, mkOld, mkInternal] at h'
      split_ifs at h'
  · apply False.elim
    rcases Sym2.eq_iff.mp h.symm with h | h
    · have h' := h.1
      simp only [mkApex, pathLeft, mkOld, mkInternal] at h'
      split_ifs at h'
    · have h' := h.1
      simp only [mkApex, pathRight, mkOld, mkInternal] at h'
      split_ifs at h'
  · exact congrArg Sum.inr (F.pathEdge_injective k h)

theorem mkEdge_covers_adj {k : ℕ} (hk : 0 < k) {x y : F.MkVertex k}
    (hxy : (F.mkGraph k).Adj x y) : ∃ e : F.MkEdge k, F.mkEdge e = s(x, y) := by
  have oldint : ∀ (v : F.Vertex) (e : F.Edge) (i : Fin (k - 1)),
      (F.mkGraph k).Adj (F.mkOld k v) (F.mkInternal k e i) →
      ∃ f : F.MkEdge k, F.mkEdge f = s(F.mkOld k v, F.mkInternal k e i) := by
    intro v e i h
    rcases h with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
    · let j : Fin k := ⟨0, hk⟩
      exact ⟨.inr (e, j), by
        change s(F.pathLeft e j, F.pathRight e j) = _
        rw [F.pathLeft_zero e j rfl, F.pathRight_internal e j i hi.symm]⟩
    · let j : Fin k := ⟨i.val + 1, by omega⟩
      exact ⟨.inr (e, j), by
        change s(F.pathLeft e j, F.pathRight e j) = _
        rw [F.pathLeft_internal e j i rfl, F.pathRight_last e j (by dsimp [j]; omega)]
        exact Sym2.eq_swap⟩
  rcases x with b | (v | ⟨e, i⟩) <;> rcases y with b' | (v' | ⟨e', i'⟩)
  · exact False.elim hxy
  · refine ⟨.inl ⟨v', hxy.1⟩, ?_⟩
    have hc : (⟨F.color v', ⟨v', hxy.1⟩, rfl⟩ : F.UsedColor) = b := Subtype.ext hxy.2
    simp only [mkEdge, mkApex, mkOld, hc]
  · exact False.elim hxy
  · obtain ⟨f, hf⟩ := (show ∃ f : F.MkEdge k, F.mkEdge f = s(Sum.inl b', F.mkOld k v) from
      ⟨.inl ⟨v, hxy.1⟩, by
        have hc : (⟨F.color v, ⟨v, hxy.1⟩, rfl⟩ : F.UsedColor) = b' := Subtype.ext hxy.2
        simp only [mkEdge, mkApex, mkOld, hc]⟩)
    exact ⟨f, hf.trans Sym2.eq_swap⟩
  · have hk1 : k = 1 := hxy.1
    have h : F.graph.Adj v v' := hxy.2
    let j : Fin k := ⟨0, hk⟩
    have hj : j.val + 1 = k := by dsimp [j]; omega
    have hne := F.proper h
    cases hv : F.color v <;> cases hv' : F.color v'
    · exact False.elim (hne (hv.trans hv'.symm))
    · refine ⟨.inr (⟨(v, v'), h, hv, hv'⟩, j), ?_⟩
      simp only [mkEdge, F.pathLeft_zero _ j rfl, F.pathRight_last _ j hj, mkOld]
    · refine ⟨.inr (⟨(v', v), h.symm, hv', hv⟩, j), ?_⟩
      simp only [mkEdge, F.pathLeft_zero _ j rfl, F.pathRight_last _ j hj, mkOld]
      exact Sym2.eq_swap
    · exact False.elim (hne (hv.trans hv'.symm))
  · exact oldint v e' i' hxy
  · exact False.elim hxy
  · obtain ⟨f, hf⟩ := oldint v' e i hxy.symm
    exact ⟨f, hf.trans Sym2.eq_swap⟩
  · obtain ⟨rfl, hi | hi⟩ := hxy
    · let j : Fin k := ⟨i.val + 1, by omega⟩
      refine ⟨.inr (e, j), ?_⟩
      change s(F.pathLeft e j, F.pathRight e j) = _
      rw [F.pathLeft_internal e j i rfl, F.pathRight_internal e j i' hi]
      rfl
    · let j : Fin k := ⟨i'.val + 1, by omega⟩
      refine ⟨.inr (e, j), ?_⟩
      change s(F.pathLeft e j, F.pathRight e j) = _
      rw [F.pathLeft_internal e j i' rfl, F.pathRight_internal e j i hi]
      exact Sym2.eq_swap

noncomputable def mkEdgeEquiv {k : ℕ} (hk : 0 < k) : F.MkEdge k ≃ (F.mkGraph k).edgeSet :=
  Equiv.ofBijective (fun e => ⟨F.mkEdge e, F.mkEdge_mem e⟩) ⟨
    fun _ _ h => F.mkEdge_injective k (congrArg Subtype.val h), by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨f, hf⟩ := F.mkEdge_covers_adj hk he
        exact ⟨f, Subtype.ext hf⟩⟩

/-- Exact number of edges of the rooted construction. -/
@[simp] theorem Mk_b {k : ℕ} (hk : 0 < k) : (F.Mk k).b = F.a + k * F.b := by
  have h : Nat.card (F.mkGraph k).edgeSet = Nat.card (F.MkEdge k) :=
    (Nat.card_congr (F.mkEdgeEquiv hk)).symm
  have hc : (F.Mk k).b = Nat.card (F.mkGraph k).edgeSet := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_bijective (orientedEdge_to_edgeSet_bijective _ _ (F.Mk k).proper)
  rw [hc, h, Nat.card_sum, Nat.card_prod, natCard_nonroots, Nat.card_fin,
    Nat.card_eq_fintype_card]
  unfold b
  rw [Nat.mul_comm]


/-- Original vertices selected by a set in the construction. -/
noncomputable def oldSelection {k : ℕ} (S : Finset (F.MkVertex k)) : Finset F.Vertex :=
  Finset.univ.filter fun v => F.mkOld k v ∈ S

noncomputable def internalSelection {k : ℕ} (S : Finset (F.MkVertex k)) (e : F.Edge) :
    Finset (Fin (k - 1)) := Finset.univ.filter fun i => F.mkInternal k e i ∈ S

noncomputable def pathSelection {k : ℕ} (S : Finset (F.MkVertex k)) (e : F.Edge) :
    Finset (Fin k) := Finset.univ.filter fun j => F.pathLeft e j ∈ S ∨ F.pathRight e j ∈ S

theorem oldSelection_subset {k : ℕ} (S : Finset (F.MkVertex k))
    (hS : S ⊆ (F.Mk k).nonroots) : F.oldSelection S ⊆ F.nonroots := by
  intro v hv
  have h := (mem_nonroots _ _).mp (hS (Finset.mem_filter.mp hv).2)
  simpa [mkRoot, mkOld] using h

theorem apex_not_selected {k : ℕ} (S : Finset (F.MkVertex k))
    (hS : S ⊆ (F.Mk k).nonroots) (c : F.UsedColor) : Sum.inl c ∉ S := by
  intro h
  have h' := (mem_nonroots _ _).mp (hS h)
  exact h' (by simp [mkRoot])

theorem card_selection {k : ℕ} (S : Finset (F.MkVertex k))
    (hS : S ⊆ (F.Mk k).nonroots) :
    S.card = (F.oldSelection S).card + ∑ e : F.Edge, (F.internalSelection S e).card := by
  have hcard : S.card = ∑ v : F.MkVertex k, if v ∈ S then 1 else 0 := by simp
  rw [hcard, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hzero : (∑ c : F.UsedColor, if Sum.inl c ∈ S then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    rw [if_neg (F.apex_not_selected S hS c)]
  rw [hzero, zero_add]
  simp only [oldSelection, internalSelection, Finset.card_filter, mkOld, mkInternal]

theorem sum_old_nonroots {k : ℕ} (S : Finset (F.MkVertex k))
    (hS : S ⊆ (F.Mk k).nonroots) :
    (∑ v : F.Nonroots, if F.mkOld k v.val ∈ S then 1 else 0) = (F.oldSelection S).card := by
  rw [← Finset.sum_subtype F.nonroots F.mem_nonroots
    (fun v => if F.mkOld k v ∈ S then (1 : ℕ) else 0)]
  rw [oldSelection, Finset.card_filter]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  have hnot : F.mkOld k v ∉ S := by
    intro h
    exact hv (F.oldSelection_subset S hS (by simp [oldSelection, h]))
  exact if_neg hnot

theorem card_incident_selection {k : ℕ} (hk : 0 < k) (S : Finset (F.MkVertex k))
    (hS : S ⊆ (F.Mk k).nonroots) :
    ((F.Mk k).incidentEdges S).card =
      (F.oldSelection S).card + ∑ e : F.Edge, (F.pathSelection S e).card := by
  rw [(F.Mk k).card_incidentEdges_via_equiv (F.mkEdgeEquiv hk) S,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hval : ∀ e : F.MkEdge k, (F.mkEdgeEquiv hk e).val = F.mkEdge e := fun _ => rfl
  simp only [hval, mkEdge, exists_mem_sym2_iff]
  have hroot : ∀ v : F.Nonroots, F.mkApex k v ∉ S :=
    fun v => F.apex_not_selected S hS _
  simp only [hroot, false_or]
  rw [F.sum_old_nonroots S hS]
  simp only [pathSelection, Finset.card_filter]

/-- A path meeting the selected vertices has at least one more incident edge
than selected internal vertices. The endpoint case also covers `k = 1`. -/
theorem pathSelection_card {k : ℕ} (hk : 0 < k) (S : Finset (F.MkVertex k)) (e : F.Edge)
    (hactive : F.mkOld k e.val.1 ∈ S ∨ F.mkOld k e.val.2 ∈ S ∨
      (F.internalSelection S e).Nonempty) :
    (F.internalSelection S e).card + 1 ≤ (F.pathSelection S e).card := by
  let T := F.internalSelection S e
  let P := F.pathSelection S e
  let left : Fin (k - 1) ↪ Fin k := ⟨fun i => ⟨i.val, by omega⟩,
    fun i j h => Fin.ext (congrArg (fun z : Fin k => z.val) h)⟩
  let right : Fin (k - 1) ↪ Fin k := ⟨fun i => ⟨i.val + 1, by omega⟩,
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  have left_mem : ∀ i ∈ T, left i ∈ P := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Or.inr ?_⟩
    rw [F.pathRight_internal e (left i) i rfl]
    exact (Finset.mem_filter.mp hi).2
  have right_mem : ∀ i ∈ T, right i ∈ P := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Or.inl ?_⟩
    rw [F.pathLeft_internal e (right i) i rfl]
    exact (Finset.mem_filter.mp hi).2
  have count (f : Fin (k - 1) ↪ Fin k) (q : Fin k) (hq : q ∈ P)
      (hf : ∀ i ∈ T, f i ∈ P) (hnot : q ∉ T.map f) : T.card + 1 ≤ P.card := by
    have hsub : insert q (T.map f) ⊆ P := by
      apply Finset.insert_subset hq
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact hf j hj
    simpa [Finset.card_insert_of_notMem hnot] using Finset.card_le_card hsub
  rcases hactive with hl | hr | hint
  · let q : Fin k := ⟨0, hk⟩
    apply count right q
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, Or.inl ?_⟩
      rwa [F.pathLeft_zero e q rfl]
    · exact right_mem
    · rintro h
      obtain ⟨i, hi, h⟩ := Finset.mem_map.mp h
      have := congrArg Fin.val h
      dsimp [right, q] at this
      omega
  · let q : Fin k := ⟨k - 1, by omega⟩
    apply count left q
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, Or.inr ?_⟩
      rwa [F.pathRight_last e q (by dsimp [q]; omega)]
    · exact left_mem
    · rintro h
      obtain ⟨i, hi, h⟩ := Finset.mem_map.mp h
      have := congrArg Fin.val h
      dsimp [left, q] at this
      omega
  · let i := T.min' hint
    let q : Fin k := left i
    apply count right q
    · exact left_mem i (T.min'_mem hint)
    · exact right_mem
    · rintro h
      obtain ⟨j, hj, h⟩ := Finset.mem_map.mp h
      have hmin : i ≤ j := T.min'_le j hj
      have heq := congrArg Fin.val h
      dsimp [right, q, left] at heq
      change i.val ≤ j.val at hmin
      omega

/-- The elementary per-path inequality underlying preservation of balance. -/
theorem path_density_arithmetic (a b k n m : ℕ) (hk : 0 < k)
    (hn : n ≤ k - 1) (hm : n + 1 ≤ m) :
    (a + k * b) * n + a ≤ (a + (k - 1) * b) * m := by
  have hk' : k - 1 + 1 = k := by omega
  have hb : a + k * b = (a + (k - 1) * b) + b := by
    rw [← hk', Nat.add_mul]
    simp
    omega
  calc
    (a + k * b) * n + a = (a + (k - 1) * b) * n + (b * n + a) := by rw [hb]; ring
    _ ≤ (a + (k - 1) * b) * n + (a + (k - 1) * b) := by
      apply Nat.add_le_add_left
      simpa [Nat.mul_comm, Nat.add_comm] using Nat.add_le_add_right (Nat.mul_le_mul_left b hn) a
    _ = (a + (k - 1) * b) * (n + 1) := by ring
    _ ≤ (a + (k - 1) * b) * m := Nat.mul_le_mul_left _ hm

/-- The operation preserves integral rooted balance, for every positive length. -/
theorem Mk_balanced {k : ℕ} (hk : 0 < k) (hF : F.Balanced) : (F.Mk k).Balanced := by
  intro S hS
  let U := F.oldSelection S
  have hU : U ⊆ F.nonroots := F.oldSelection_subset S hS
  have local_bound : ∀ e : F.Edge,
      (F.a + k * F.b) * (F.internalSelection S e).card +
        F.a * (if e ∈ F.incidentEdges U then 1 else 0) ≤
      (F.a + (k - 1) * F.b) * (F.pathSelection S e).card := by
    intro e
    have hn : (F.internalSelection S e).card ≤ k - 1 := by
      simpa using Finset.card_le_univ (F.internalSelection S e)
    by_cases he : e ∈ F.incidentEdges U
    · have hactive : F.mkOld k e.val.1 ∈ S ∨ F.mkOld k e.val.2 ∈ S := by
        simpa [U, oldSelection] using he
      have hc := F.pathSelection_card hk S e (hactive.imp_right Or.inl)
      simpa [he] using path_density_arithmetic F.a F.b k _ _ hk hn hc
    · simp only [he, if_false, Nat.mul_zero, Nat.add_zero]
      by_cases hn0 : (F.internalSelection S e).Nonempty
      · have hc := F.pathSelection_card hk S e (Or.inr (Or.inr hn0))
        have h := path_density_arithmetic F.a F.b k _ _ hk hn hc
        omega
      · have hzero : (F.internalSelection S e).card = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hn0, Finset.card_empty]
        simp [hzero]
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset F.Edge)) => local_bound e)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcount : (∑ e : F.Edge, if e ∈ F.incidentEdges U then 1 else 0) = (F.incidentEdges U).card := by
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  rw [hcount] at hsum
  have hbal := hF U hU
  rw [F.Mk_b hk, F.Mk_a k, F.card_selection S hS, F.card_incident_selection hk S hS]
  have hk' : k - 1 + 1 = k := by omega
  have hb : F.a + k * F.b = (F.a + (k - 1) * F.b) + F.b := by
    rw [← hk', Nat.add_mul]
    simp
    omega
  change (F.a + k * F.b) * (U.card + _) ≤ (F.a + (k - 1) * F.b) * (U.card + _)
  rw [hb] at hsum ⊢
  nlinarith


/-- Lift a single petal into the shared upper-bound vertex model. -/
noncomputable def mkPetalLift {k t : ℕ} (i : Fin t) : F.MkVertex k →
    ApexVertex (F.power t) (F.powerColor t) k
  | .inl c => .inl c.val
  | .inr (.inl v) => .inr (.inl (F.petal i v))
  | .inr (.inr (e, j)) => .inr (.inr (F.powerEdge (i, e), j))

/-- Canonical vertex map from the power of the rooted construction. -/
noncomputable def mkPowerMap (k t : ℕ) : (F.Mk k).PowerVertex t →
    ApexVertex (F.power t) (F.powerColor t) k
  | .inl ⟨.inl c, _⟩ => .inl c.val
  | .inl ⟨.inr (.inl v), hv⟩ => .inr (.inl (.inl ⟨v, by simpa [mkRoot] using hv⟩))
  | .inl ⟨.inr (.inr _), hv⟩ => False.elim (by simp [mkRoot] at hv)
  | .inr (_, ⟨.inl _, hv⟩) => False.elim (hv (by simp [mkRoot]))
  | .inr (i, ⟨.inr (.inl v), hv⟩) => .inr (.inl (.inr (i, ⟨v, by simpa [mkRoot] using hv⟩)))
  | .inr (i, ⟨.inr (.inr (e, j)), _⟩) => .inr (.inr (F.powerEdge (i, e), j))

theorem mkPowerMap_injective (k t : ℕ) : Function.Injective (F.mkPowerMap k t) := by
  intro x y h
  rcases x with ⟨x, hx⟩ | ⟨i, ⟨x, hx⟩⟩ <;>
    rcases y with ⟨y, hy⟩ | ⟨l, ⟨y, hy⟩⟩ <;>
    rcases x with c | (v | ⟨e, j⟩) <;>
    rcases y with c' | (v' | ⟨e', j'⟩) <;>
    simp only [mem_mkRoots, mkRoot, not_true_eq_false] at hx hy <;>
    simp only [mkPowerMap, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl, Prod.mk.injEq, Subtype.mk.injEq] at h
  · have hc : c = c' := Subtype.ext h
    subst c'
    rfl
  · subst v'
    rfl
  · obtain ⟨rfl, rfl⟩ := h
    rfl
  · have he := (F.powerEdge_bijective t).1 h.1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain rfl := h.2
    rfl

@[simp] theorem mkPowerMap_petal {k t : ℕ} (i : Fin t) (x : F.MkVertex k) :
    F.mkPowerMap k t ((F.Mk k).petal i x) = F.mkPetalLift i x := by
  rcases x with c | (v | ⟨e, j⟩)
  · simp [petal, mkRoot, mkPowerMap, mkPetalLift]
  · by_cases hv : v ∈ F.roots <;> simp [petal, mkRoot, mkPowerMap, mkPetalLift, hv]
  · simp [petal, mkRoot, mkPowerMap, mkPetalLift]

theorem mkPetalLift_adj {k t : ℕ} (i : Fin t) {x y : F.MkVertex k}
    (h : (F.mkGraph k).Adj x y) :
    (UniversalApexSubdivision (F.power t) (F.powerColor t) k).Adj
      (F.mkPetalLift i x) (F.mkPetalLift i y) := by
  rcases x with c | (v | ⟨e, j⟩) <;> rcases y with c' | (v' | ⟨e', j'⟩) <;>
    dsimp [mkGraph, mkInclusion, Function.Embedding.sumMap, ApexSubdivision, ApexAdj] at h <;>
    simp only [mkPetalLift, UniversalApexSubdivision, ApexSubdivision, ApexAdj,
      powerEdge, powerColor, Function.comp_def, projection_petal, Set.mem_univ, true_and] <;>
    try contradiction
  · exact h.2
  · exact h.2
  · exact ⟨h.1, (F.petal_adj i v v').2 h.2⟩
  · rcases h with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr ⟨rfl, hj⟩
  · rcases h with ⟨rfl, hj⟩ | ⟨rfl, hj⟩
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr ⟨rfl, hj⟩
  · rcases h with ⟨rfl, hj⟩
    exact ⟨rfl, hj⟩

/-- **Power/subdivision compatibility.** The rooted power embeds into the
universal apex subdivision of the old power. This is the exact containment
needed to transfer an upper bound; only extra apex-to-old-root edges are added
in the universal graph. Independence of old roots is used by `powerEdge`.
The statement remains valid for `t = 0` and `k = 0`. -/
noncomputable def mkPowerCopy (k t : ℕ) :
    ((F.Mk k).power t).Copy (UniversalApexSubdivision (F.power t) (F.powerColor t) k) where
  toHom := {
    toFun := F.mkPowerMap k t
    map_rel' := by
      intro x y h
      obtain ⟨i, hx, hy⟩ := (F.Mk k).power_adj_exists_petal h
      rw [← hx, ← hy, F.mkPowerMap_petal, F.mkPowerMap_petal]
      exact F.mkPetalLift_adj i h.1 }
  injective' := F.mkPowerMap_injective k t

theorem Mk_power_isContained (k t : ℕ) :
    (F.Mk k).power t ⊑ UniversalApexSubdivision (F.power t) (F.powerColor t) k :=
  ⟨F.mkPowerCopy k t⟩

/-- The constructor/power interface for any global upper transfer theorem. -/
theorem Mk_power_upperBound (k t : ℕ) (α : ℝ)
    (h : UpperBound (UniversalApexSubdivision (F.power t) (F.powerColor t) k) α) :
    UpperBound ((F.Mk k).power t) α := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun n => le_trans ?_ (h n)⟩
  exact_mod_cast (F.Mk_power_isContained k t).extremalNumber_le (n := n)


/-- The parameter increment useful in the rational recursion. -/
theorem Mk_b_eq_a_add_b {k : ℕ} (hk : 0 < k) : (F.Mk k).b = (F.Mk k).a + F.b := by
  rw [F.Mk_b hk, F.Mk_a k]
  have hk' : k - 1 + 1 = k := by omega
  rw [← hk', Nat.add_mul]
  simp
  omega

@[simp] theorem Mk_b_sub_a {k : ℕ} (hk : 0 < k) : (F.Mk k).b - (F.Mk k).a = F.b := by
  rw [F.Mk_b_eq_a_add_b hk, Nat.add_sub_cancel_left]

theorem Mk_a_le_b {k : ℕ} (hk : 0 < k) : (F.Mk k).a ≤ (F.Mk k).b := by
  rw [F.Mk_b_eq_a_add_b hk]
  omega

theorem Mk_a_lt_b {k : ℕ} (hk : 0 < k) (hb : 0 < F.b) : (F.Mk k).a < (F.Mk k).b := by
  rw [F.Mk_b_eq_a_add_b hk]
  omega

end Turan.RootedGraph
