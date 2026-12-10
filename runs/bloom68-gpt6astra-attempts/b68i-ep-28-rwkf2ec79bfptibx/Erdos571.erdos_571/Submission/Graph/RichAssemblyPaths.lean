import Submission.Graph.UpperInterface
import Submission.Graph.TreeExtraction

/-! Private-path realization for the rich-pair assembly.  The entire finite
set of endpoints is protected before any path interiors are chosen. -/
namespace Erdos571Proof
namespace RichAssembly

open Finset Function SimpleGraph

variable {V S E : Type*} {G : SimpleGraph V}

lemma interior_subset_support {j : ℕ} (p : Path G j) : p.interior ⊆ p.support :=
  by classical exact Finset.sdiff_subset

lemma interior_vertex {m : ℕ} (p : Path G (m + 1)) (i : Fin m) :
    p i.succ.castSucc ∈ p.interior := by
  classical
  apply mem_sdiff.mpr
  refine ⟨(p.mem_support _).2 ⟨_, rfl⟩, ?_⟩
  simp only [mem_insert, mem_singleton, Path.start, Path.finish]
  rintro (h | h)
  · have := congrArg Fin.val (p.injective h)
    simp at this
  · have := congrArg Fin.val (p.injective h)
    have := i.isLt
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at *
    omega

lemma rich_paths_card [Fintype V] {j M : ℕ} {x y : V}
    (h : Rich G j M x y) : M ≤ (paths G j x {y} ∅).card := by
  classical
  obtain ⟨P, hP, he, _⟩ := h
  apply hP.trans (card_le_card ?_)
  intro p hp
  simpa only [mem_paths, mem_singleton, Path.avoids_empty, and_true] using he p hp

lemma rich_avoid {j M : ℕ} {x y : V} (h : Rich G j M x y)
    (Z : Finset V) (hZ : Z.card < M) :
    ∃ p : Path G j, p.start = x ∧ p.finish = y ∧ Disjoint p.interior Z := by
  classical
  obtain ⟨P, hP, he, hd⟩ := h
  by_contra! hn
  have hit : ∀ p : P, ∃ z : Z, z.val ∈ p.val.interior := by
    intro p
    have hh := hn p.val (he p.val p.property).1 (he p.val p.property).2
    rw [Finset.not_disjoint_iff] at hh
    obtain ⟨z, hz, hzZ⟩ := hh
    exact ⟨⟨z, hzZ⟩, hz⟩
  choose w hw using hit
  have hinj : Injective w := by
    intro p q hpq
    apply Subtype.ext
    by_contra hne
    have hh := hd p.property q.property hne
    exact Finset.disjoint_left.mp hh (hw p) (by simpa [hpq] using hw q)
  have hc := Fintype.card_le_of_injective w hinj
  simp only [Fintype.card_coe] at hc
  omega

/-- Choose all links simultaneously, protecting the full preassigned vertex
set.  The budget deliberately counts whole earlier paths, not just interiors. -/
lemma choose_links [Fintype E] {j M : ℕ} (a b : E → V) (Z : Finset V)
    (hM : Z.card + Fintype.card E * (j + 1) < M)
    (hr : ∀ e, Rich G j M (a e) (b e)) :
    ∃ p : E → Path G j,
      (∀ e, (p e).start = a e ∧ (p e).finish = b e) ∧
      (∀ e, Disjoint (p e).interior Z) ∧
      ∀ e f, e ≠ f → Disjoint (p e).interior (p f).interior := by
  classical
  have hpos : 0 < M := by omega
  have hex : ∀ e, ∃ p : Path G j, p.start = a e ∧ p.finish = b e := by
    intro e
    obtain ⟨p, hp, hq, _⟩ := rich_avoid (hr e) ∅ (by simpa using hpos)
    exact ⟨p, hp, hq⟩
  choose p₀ hp₀ using hex
  have aux : ∀ T : Finset E, ∃ p : E → Path G j,
      (∀ e, (p e).start = a e ∧ (p e).finish = b e) ∧
      (∀ e ∈ T, Disjoint (p e).interior Z) ∧
      ∀ e ∈ T, ∀ f ∈ T, e ≠ f → Disjoint (p e).interior (p f).interior := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨p₀, hp₀, by simp, by simp⟩
    | @insert e T he ih =>
      obtain ⟨p, hp, hpZ, hpp⟩ := ih
      let W := Z ∪ T.biUnion (fun f => (p f).support)
      have hW : W.card < M := by
        have hb : (T.biUnion (fun f => (p f).support)).card ≤ T.card * (j + 1) := by
          calc
            _ ≤ ∑ f ∈ T, (p f).support.card := card_biUnion_le
            _ = _ := by simp
        have ht : T.card ≤ Fintype.card E := card_le_univ _
        have hu := card_union_le Z (T.biUnion (fun f => (p f).support))
        dsimp [W]
        exact lt_of_le_of_lt (hu.trans (Nat.add_le_add_left
          (hb.trans (Nat.mul_le_mul_right (j + 1) ht)) _)) hM
      obtain ⟨q, hqa, hqb, hqW⟩ := rich_avoid (hr e) W hW
      have hqZ : Disjoint q.interior Z := hqW.mono_right subset_union_left
      have hqf : ∀ f ∈ T, Disjoint q.interior (p f).interior := by
        intro f hf
        apply hqW.mono_right
        intro z hz
        exact mem_union_right _ (mem_biUnion.mpr ⟨f, hf, interior_subset_support _ hz⟩)
      refine ⟨Function.update p e q, ?_, ?_, ?_⟩
      · intro f
        by_cases hfe : f = e
        · subst f; simpa using And.intro hqa hqb
        · simpa [Function.update_of_ne hfe] using hp f
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · simpa using hqZ
        · have hfe : f ≠ e := fun h => he (h ▸ hf)
          simpa [Function.update_of_ne hfe] using hpZ f hf
      · intro f hf g hg hfg
        by_cases hfe : f = e
        · subst f
          have hge : g ≠ e := Ne.symm hfg
          have hgT : g ∈ T := (mem_insert.mp hg).resolve_left hge
          simpa [Function.update_of_ne hge] using hqf g hgT
        · have hfT : f ∈ T := (mem_insert.mp hf).resolve_left hfe
          by_cases hge : g = e
          · subst g
            simpa [Function.update_of_ne hfe] using (hqf f hfT).symm
          · have hgT : g ∈ T := (mem_insert.mp hg).resolve_left hge
            simpa [Function.update_of_ne hfe, Function.update_of_ne hge] using hpp f hfT g hgT hfg
  obtain ⟨p, hp, hpZ, hpp⟩ := aux univ
  exact ⟨p, hp, fun e => hpZ e (mem_univ _), fun e f => hpp e (mem_univ _) f (mem_univ _)⟩

/-- A private subdivision vertex type, without imposing any graph or requiring
that the pairs of old endpoints be distinct. -/
abbrev LinkVertex (S E : Type*) (m : ℕ) := S ⊕ (E × Fin m)

def linkPoint {m : ℕ} (a b : E → S) (e : E) : Fin (m + 2) → LinkVertex S E m :=
  Fin.cases (.inl (a e)) (Fin.lastCases (.inl (b e)) (fun i => .inr (e, i)))

@[simp] lemma linkPoint_zero {m : ℕ} (a b : E → S) (e : E) :
    linkPoint (m := m) a b e 0 = .inl (a e) := rfl

@[simp] lemma linkPoint_last {m : ℕ} (a b : E → S) (e : E) :
    linkPoint (m := m) a b e (Fin.last (m + 1)) = .inl (b e) := by
  change linkPoint a b e (Fin.last m).succ = _
  simp only [linkPoint, Fin.cases_succ, Fin.lastCases_last]

@[simp] lemma linkPoint_internal {m : ℕ} (a b : E → S) (e : E) (i : Fin m) :
    linkPoint a b e i.succ.castSucc = .inr (e, i) := by
  rw [← Fin.succ_castSucc]
  simp [linkPoint]

/-- Realize a finite collection of private length-`m+1` links while fixing all
preassigned vertices. Endpoints may be shared, but every new vertex is private. -/
lemma realize_links [Fintype S] [Fintype E] {m M : ℕ}
    (base : S ↪ V) (a b : E → S)
    (hM : Fintype.card S + Fintype.card E * (m + 2) < M)
    (hr : ∀ e, Rich G (m + 1) M (base (a e)) (base (b e))) :
    ∃ F : LinkVertex S E m ↪ V,
      (∀ s, F (.inl s) = base s) ∧
      ∀ e, ∀ r : Fin (m + 1),
        G.Adj (F (linkPoint a b e r.castSucc)) (F (linkPoint a b e r.succ)) := by
  classical
  let Z : Finset V := univ.image base
  have hZ : Z.card = Fintype.card S := by
    simp [Z, card_image_of_injective _ base.injective]
  obtain ⟨p, hp, hpZ, hpp⟩ := choose_links (fun e => base (a e)) (fun e => base (b e)) Z
    (by simpa [hZ, Nat.add_assoc] using hM) hr
  let F : LinkVertex S E m → V := Sum.elim base (fun z => p z.1 z.2.succ.castSucc)
  have hF : Injective F := by
    intro u v huv
    cases u with
    | inl u =>
      cases v with
      | inl v => exact congrArg Sum.inl (base.injective huv)
      | inr v =>
        change base u = p v.1 v.2.succ.castSucc at huv
        have hv := interior_vertex (p v.1) v.2
        have hu : base u ∈ Z := mem_image.mpr ⟨u, mem_univ _, rfl⟩
        exact (Finset.disjoint_left.mp (hpZ v.1) hv (huv ▸ hu)).elim
    | inr u =>
      cases v with
      | inl v =>
        change p u.1 u.2.succ.castSucc = base v at huv
        have hu := interior_vertex (p u.1) u.2
        have hv : base v ∈ Z := mem_image.mpr ⟨v, mem_univ _, rfl⟩
        exact (Finset.disjoint_left.mp (hpZ u.1) hu (huv.symm ▸ hv)).elim
      | inr v =>
        change p u.1 u.2.succ.castSucc = p v.1 v.2.succ.castSucc at huv
        have he : u.1 = v.1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hpp u.1 v.1 hne) (interior_vertex (p u.1) u.2)
            (huv.symm ▸ interior_vertex (p v.1) v.2)
        have hi : u.2 = v.2 := by
          have hh : p u.1 u.2.succ.castSucc = p u.1 v.2.succ.castSucc := by
            simpa only [F, Sum.elim_inr, he] using huv
          exact Fin.ext (by simpa using congrArg Fin.val ((p u.1).injective hh))
        exact congrArg Sum.inr (Prod.ext he hi)
  refine ⟨⟨F, hF⟩, fun _ => rfl, ?_⟩
  have hpoint : ∀ e r, F (linkPoint a b e r) = p e r := by
    intro e r
    induction r using Fin.cases with
    | zero => exact (hp e).1.symm
    | succ r =>
      induction r using Fin.lastCases with
      | last =>
        simp only [linkPoint, Fin.cases_succ, Fin.lastCases_last, F, Sum.elim_inl]
        simpa only [Path.finish, Fin.succ_last] using (hp e).2.symm
      | cast r =>
        simp only [linkPoint, Fin.cases_succ, Fin.lastCases_castSucc, F, Sum.elim_inr]
        rfl
  intro e r
  change G.Adj (F _) (F _)
  rw [hpoint, hpoint]
  exact (p e).adjacent r

end RichAssembly
end Erdos571Proof

namespace Erdos571Proof.RichAssembly

lemma reverse_interior {V : Type*} {G : SimpleGraph V} {j : ℕ} (p : Path G j) :
    p.reverse.interior = p.interior := by
  classical
  have hs : p.reverse.support = p.support := by
    ext v
    simp only [Path.mem_support, Path.Contains, Path.reverse_apply]
    constructor
    · rintro ⟨r, hr⟩; exact ⟨r.rev, hr⟩
    · rintro ⟨r, hr⟩; exact ⟨r.rev, by simpa using hr⟩
  simp only [Path.interior, hs, Path.reverse_start, Path.reverse_finish,
    Finset.pair_comm]

lemma rich_symm {V : Type*} {G : SimpleGraph V} {j M : ℕ} {x y : V}
    (h : Rich G j M x y) : Rich G j M y x := by
  classical
  obtain ⟨P, hP, he, hd⟩ := h
  refine ⟨P.image Path.reverse, ?_, ?_, ?_⟩
  · have hi : Function.Injective (@Path.reverse V G j) := by
      intro a b hab
      simpa using congrArg Path.reverse hab
    rw [Finset.card_image_of_injective _ hi]
    exact hP
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    simpa using And.intro (he q hq).2 (he q hq).1
  · intro p hp q hq hpq
    obtain ⟨pa, hpa, hpaeq⟩ := Finset.mem_image.mp hp
    obtain ⟨qb, hqb, hqbeq⟩ := Finset.mem_image.mp hq
    subst p; subst q
    simp only [reverse_interior]
    exact hd hpa hqb (fun h => hpq (congrArg Path.reverse h))

end Erdos571Proof.RichAssembly
