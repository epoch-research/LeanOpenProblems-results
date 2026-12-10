import Submission.EG.Interface

/-! One shadow crossing per client path and unordered cell that it uses. -/

open SimpleGraph Finset
open scoped Classical
namespace Research184.Route

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B T : Finset V} {q k t : ℕ}
    {C U : Fin q → Finset V} {F : Fin q → Fin q → Finset (V × V)}
    {P : Fin k → ClientPath (inside G B)}

theorem cluster_unique (hc : Clusters G T t q C) {v : V} {i j : Fin q}
    (hi : v ∈ C i) (hj : v ∈ C j) : i = j := by
  by_contra h
  exact Finset.disjoint_left.mp (hc.2.1 _ _ h) hi hj

omit [Fintype V] in
theorem covered (hB : B ⊆ univ.biUnion (fun i => C i \ U i)) {v} (hv : v ∈ B) :
    ∃ i, v ∈ C i \ U i := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp (hB hv)
  exact ⟨i, hi⟩

theorem bank_clean (hc : Clusters G T t q C) (hu : ∀ i, U i ⊆ C i)
    (hB : B ⊆ univ.biUnion (fun i => C i \ U i)) {i v} (hv : v ∈ U i) : v ∉ B := by
  intro h
  obtain ⟨j, hj⟩ := covered hB h
  obtain rfl := cluster_unique hc (hu _ hv) (mem_sdiff.mp hj).1
  exact (mem_sdiff.mp hj).2 hv

omit [Fintype V] in
theorem ends_mem (p : ClientPath (inside G B)) : p.s ∈ B ∧ p.t ∈ B := by
  have hn : ¬p.walk.Nil := Walk.not_nil_of_ne p.diff
  exact ⟨(p.walk.adj_snd hn).2.1, (p.walk.adj_penultimate hn).2.2⟩

/-- Undirected cell use, written with the two clusters in either order. -/
def Cross (C : Fin q → Finset V) (P : Fin k → ClientPath (inside G B)) (i j : Fin q)
    (p : Fin k) : Prop :=
  i ≠ j ∧ ∃ a ∈ C i, ∃ b ∈ C j, (P p).graph.Adj a b

omit [Fintype V] in
protected theorem Cross.symm {i j p} (h : Cross C P i j p) : Cross C P j i p := by
  obtain ⟨hne, a, ha, b, hb, hab⟩ := h
  exact ⟨hne.symm, b, hb, a, ha, hab.symm⟩

/-- The two directed ports recover the ordered edge of the increasing cell.
Outside used cells their values are irrelevant. -/
structure Macros (C : Fin q → Finset V) (P : Fin k → ClientPath (inside G B))
    (F : Fin q → Fin q → Finset (V × V)) where
  port : Fin q → Fin q → Fin k → V
  mem : ∀ {i j p}, i < j → Cross C P i j p → (port i j p, port j i p) ∈ F i j
  unique : ∀ {i j p r}, Cross C P i j p → Cross C P i j r →
    port i j p = port i j r → port j i p = port j i r → p = r

private theorem select_cell (hP : ClientSystem (inside G B) P) (hF : Shadow G C U B F t)
    (i j : Fin q) : ∃ e : Fin k → V × V,
      (∀ p, i < j → Cross C P i j p → e p ∈ F i j) ∧
      (∀ p r, i < j → Cross C P i j p → Cross C P i j r → e p = e r → p = r) := by
  classical
  by_cases hij : i < j
  swap
  · exact ⟨fun p => ((P p).s, (P p).s), fun _ h => (hij h).elim, fun _ _ h => (hij h).elim⟩
  let S := univ.filter (Cross C P i j)
  let D := links G (C i ∩ B) (C j ∩ B)
  have witness (p : S) : ∃ z : D, (P p.val).graph.Adj z.val.1 z.val.2 := by
    obtain ⟨_, a, ha, b, hb, hab⟩ := (mem_filter.mp p.property).2
    have hg : (inside G B).Adj a b := (P p.val).walk.toSubgraph.spanningCoe_le hab
    exact ⟨⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_inter.mpr ⟨ha, hg.2.1⟩,
      mem_inter.mpr ⟨hb, hg.2.2⟩⟩, hg.1⟩⟩, hab⟩
  choose w hw using witness
  have hD : S.card ≤ D.card := by
    apply card_le_card_of_injective (f := w)
    intro a b heq
    apply Subtype.ext
    by_contra hne
    exact SimpleGraph.disjoint_left.mp (hP.2.2.1 a b hne) _ _ (hw a) (heq ▸ hw b)
  have hk : S.card ≤ 20 * Fintype.card V :=
    ((card_le_univ S).trans_eq (Fintype.card_fin k)).trans hP.1
  have hsize := (le_min hk hD).trans (hF.2.1 i j hij)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := ↥(F i j))
    (by simpa only [Fintype.card_coe] using hsize)
  let e (p : Fin k) := if hp : p ∈ S then (f ⟨p,hp⟩).val else ((P p).s, (P p).s)
  have memS {p} (h : Cross C P i j p) : p ∈ S := mem_filter.mpr ⟨mem_univ _, h⟩
  refine ⟨e, fun p _ h => ?_, fun p r _ hp hr he => ?_⟩
  · simpa only [e, dif_pos (memS h)] using (f ⟨p,memS h⟩).property
  · simp only [e, dif_pos (memS hp), dif_pos (memS hr)] at he
    exact congrArg Subtype.val (f.injective (Subtype.ext he))

theorem exists_macros (hP : ClientSystem (inside G B) P) (hF : Shadow G C U B F t) :
    Nonempty (Macros C P F) := by
  classical
  choose e hm hi using select_cell hP hF
  let port (i j : Fin q) (p : Fin k) := if i < j then (e i j p).1 else (e j i p).2
  have pair (i j p) (h : i < j) : (port i j p, port j i p) = e i j p := by
    simp only [port, if_pos h, if_neg h.not_gt]
  have uniq {i j p r} (h : i < j) (hp : Cross C P i j p) (hr : Cross C P i j r)
      (h₁ : port i j p = port i j r) (h₂ : port j i p = port j i r) : p = r := by
    apply hi i j p r h hp hr
    rw [← pair _ _ _ h, ← pair _ _ _ h, h₁, h₂]
  refine ⟨⟨port, fun {i j p} h hp => (pair i j p h) ▸ hm i j p h hp, ?_⟩⟩
  intro i j p r hp hr h₁ h₂
  rcases lt_or_gt_of_ne hp.1 with h | h
  · exact uniq h hp hr h₁ h₂
  · exact uniq h hp.symm hr.symm h₂ h₁

namespace Macros
variable (M : Macros C P F) (hF : Shadow G C U B F t)
include hF

private theorem increasing {i j p} (h : i < j) (hp : Cross C P i j p) :
    M.port i j p ∈ C i \ (U i ∪ B) ∧ M.port j i p ∈ C j \ (U j ∪ B) ∧
    G.Adj (M.port i j p) (M.port j i p) := by
  have hm := mem_filter.mp (hF.1 i j h (M.mem h hp))
  exact ⟨(mem_product.mp hm.1).1, (mem_product.mp hm.1).2, hm.2⟩

theorem ports {i j p} (hp : Cross C P i j p) :
    M.port i j p ∈ C i \ (U i ∪ B) ∧ G.Adj (M.port i j p) (M.port j i p) := by
  rcases lt_or_gt_of_ne hp.1 with h | h
  · have hh := M.increasing hF h hp
    exact ⟨hh.1, hh.2.2⟩
  · have hh := M.increasing hF h hp.symm
    exact ⟨hh.2.1, hh.2.2.symm⟩

/-- A fixed port can be selected by no more paths than the cell degree cap. -/
theorem port_load (i j : Fin q) (v : V) :
    (univ.filter (fun p => Cross C P i j p ∧ M.port i j p = v)).card ≤ t^250 := by
  classical
  let S := univ.filter (fun p => Cross C P i j p ∧ M.port i j p = v)
  change S.card ≤ _
  have count (a b : Fin q) (h : a < b) (hc : ∀ p ∈ S, Cross C P a b p)
      (hv : ∀ p ∈ S, M.port a b p = v ∨ M.port b a p = v) : S.card ≤ t^250 := by
    refine le_trans ?_ (hF.2.2 a b h v)
    apply card_le_card_of_injOn (fun p => (M.port a b p, M.port b a p))
    · exact fun p hp => mem_filter.mpr ⟨M.mem h (hc p hp), hv p hp⟩
    · intro p hp r hr he
      exact M.unique (hc _ hp) (hc _ hr) (congrArg Prod.fst he) (congrArg Prod.snd he)
  rcases lt_trichotomy i j with h | rfl | h
  · exact count i j h (fun _ hp => (mem_filter.mp hp).2.1)
      (fun _ hp => Or.inl (mem_filter.mp hp).2.2)
  · have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hp => (mem_filter.mp hp).2.1.1 rfl
    simp [hS]
  · exact count j i h (fun _ hp => (Cross.symm (mem_filter.mp hp).2.1))
      (fun _ hp => Or.inr (mem_filter.mp hp).2.2)

end Macros
end Research184.Route
