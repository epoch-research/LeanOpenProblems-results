import Mathlib

/-! Finite bad-anchor witness extraction used in `Erdos571SatelliteInduction.md`.
Edges are ordered (source side first), so the mask controls **all** witness
edges out of each surviving source. No extremal-number theorem is assumed.
-/

namespace Erdos571Satellite
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One global vertex mask retains a fixed fraction of the witness edges, even
though the forbidden list at each source can be different. The input list
has already dropped the at most `b` individually forbidden destinations. -/
theorem witness_mask (E : Finset (V × V)) (X : V → Finset V) (b : ℕ)
    (hs : ∀ e ∈ E, e.1 ∉ X e.1 ∧ e.2 ∉ X e.1) (hb : ∀ x, (X x).card ≤ b) :
    ∃ S : Finset V, ∃ D ⊆ E, E.card ≤ 2^(b+2)*D.card ∧
      ∀ e ∈ D, e.1 ∈ S ∧ e.2 ∈ S ∧ Disjoint S (X e.1) := by
  classical
  let M := univ (α := Finset V)
  let r (e : V × V) (S : Finset V) := S ∈ Icc ({e.1,e.2} : Finset V) (univ \ X e.1)
  let C := min (Fintype.card V) (b+2)
  obtain ⟨S, _, hmax⟩ := M.exists_max_image (fun S => (E.bipartiteBelow r S).card)
    (show M.Nonempty from ⟨∅, mem_univ _⟩)
  let D := E.bipartiteBelow r S
  have hdeg (e : V × V) (he : e ∈ E) : 2^(Fintype.card V-C) ≤ (M.bipartiteAbove r e).card := by
    have hsub : ({e.1,e.2} : Finset V) ⊆ univ \ X e.1 := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      exact mem_sdiff.mpr ⟨mem_univ _, hv.elim (fun h => h ▸ (hs e he).1) (fun h => h ▸ (hs e he).2)⟩
    have heq : M.bipartiteAbove r e = Icc ({e.1,e.2} : Finset V) (univ \ X e.1) := by ext T; simp [M,r]
    rw [heq,card_Icc_finset hsub,card_sdiff_of_subset (subset_univ _),card_univ]
    apply Nat.pow_le_pow_right (by decide)
    have hpair : ({e.1,e.2} : Finset V).card ≤ 2 := by
      simpa using (card_insert_le e.1 ({e.2} : Finset V))
    have hx := hb e.1
    dsimp only [C]; omega
  have hc := card_nsmul_le_card_nsmul r (m := (2:ℕ)^(Fintype.card V-C)) (n := D.card) hdeg hmax
  have hc' : E.card * 2^(Fintype.card V-C) ≤ 2^(Fintype.card V) * D.card := by
    simpa only [M,card_univ,Fintype.card_finset,smul_eq_mul] using hc
  have hN : C+(Fintype.card V-C) = Fintype.card V := by dsimp only [C]; omega
  have hpow : (2:ℕ)^(Fintype.card V) = 2^C*2^(Fintype.card V-C) := by rw [← pow_add,hN]
  rw [hpow,mul_right_comm _ _ D.card] at hc'
  have hsmall := Nat.le_of_mul_le_mul_right hc' (by positivity)
  refine ⟨S,D,filter_subset _ _,hsmall.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (min_le_right _ _))),?_⟩
  intro e he
  have hh := mem_Icc.mp (show r e S from (mem_bipartiteBelow r).mp he |>.2)
  refine ⟨hh.1 (by simp),hh.1 (by simp), disjoint_left.mpr ?_⟩
  intro z hz
  exact (mem_sdiff.mp (hh.2 hz)).2

/-- `P i` is the entire edge image of a candidate, `g i` the source of its
fixed guard. In the witness edges each occurring image hits the forbidden
list at its own guard *somewhere* (possibly at another shared root). There
is a dense subgraph containing none of the images. No bound on the number
of candidates or common global forbidden list is needed. -/
theorem avoids_root_witnesses {ι : Type*} (E : Finset (V × V)) (X : V → Finset V) (b : ℕ)
    (hs : ∀ e ∈ E, e.1 ∉ X e.1 ∧ e.2 ∉ X e.1) (hb : ∀ x, (X x).card ≤ b)
    (P : ι → Finset (V × V)) (g : ι → V) (hg : ∀ i, ∃ w, (g i,w) ∈ P i)
    (hhit : ∀ i, P i ⊆ E → ∃ e ∈ P i, e.1 ∈ X (g i) ∨ e.2 ∈ X (g i)) :
    ∃ D ⊆ E, E.card ≤ 2^(b+2)*D.card ∧ ∀ i, ¬ P i ⊆ D := by
  obtain ⟨S,D,hD,hsize,h⟩ := witness_mask E X b hs hb
  refine ⟨D,hD,hsize,?_⟩
  intro i hi
  obtain ⟨w,hw⟩ := hg i
  have hdis := (h _ (hi hw)).2.2
  obtain ⟨e,he,hx⟩ := hhit i (hi.trans hD)
  have hp := h _ (hi he)
  rcases hx with h₁ | h₂
  · exact disjoint_left.mp hdis hp.1 h₁
  · exact disjoint_left.mp hdis hp.2.1 h₂

end Erdos571Satellite
