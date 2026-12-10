import Submission.CFSSample

/-! # Packaging the sampled CFS layer families -/

open SimpleGraph
namespace Erdos184.CFSPrep
open CFSNum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure SampledLevels (A : ℕ) where
  U : Finset V
  size_le : U.card ≤ Fintype.card V / A
  lev : V → V → ℕ
  zero : ∀ x, lev x x = 0
  maxLevel : ∀ x v, lev x v ≤ Fintype.card V / candidate (Fintype.card V) A + 2
  onlyRoot : ∀ x v, lev x v = 0 → v = x
  one : ∀ x v, lev x v = 1 → G.Adj x v
  many : ∀ x v : V, sampleHits (Fintype.card V) A ≤ (((G.neighborFinset v).filter
    (fun z => lev x v ≤ 1 ∨ lev x z < lev x v)) ∩ U).card

theorem prepare_levels {s A : ℕ} (h : Setup (Fintype.card V) A s)
    (hcut : ∀ S : Finset V, s * min S.card (Finset.univ\S).card ≤
      (G.interedges S (Finset.univ\S)).card)
    (get : ∀ x : V, ∃ lev : V → ℕ, lev x = 0 ∧
        (∀ v, lev v ≤ Fintype.card V / candidate (Fintype.card V) A + 2) ∧
        (∀ v, lev v = 0 → v = x) ∧ (∀ v, lev v = 1 → G.Adj x v) ∧
        ∀ v, 2 ≤ lev v → candidate (Fintype.card V) A ≤
          ((G.neighborFinset v).filter (fun z => lev z < lev v)).card) :
    Nonempty (SampledLevels G A) := by
  classical
  choose l h0 hm hr h1 hl using get
  have H : 1 < Fintype.card V := by
    have hp := cap h (d:=1) (by decide)
    rw [pow_one] at hp
    have := h.largeA
    omega
  obtain ⟨U, hu, hd, hp⟩ := sample_levels G h l (degree_ge_of_cuts G H hcut) hl
  refine ⟨U,hu,l,h0,hm,hr,h1,?_⟩
  intro x v
  by_cases hh : 2 ≤ l x v
  · simpa [show ¬ l x v ≤ 1 by omega] using hp x v hh
  · simpa [show l x v ≤ 1 by omega] using hd v

theorem clipped_oracle_bounds {s A : ℕ} (h : Setup (Fintype.card V) A s) :
    routeLimit A + 2 + 3 * Fintype.card V * routeLimit A / loadCap (Fintype.card V) A ≤
        forbCap (Fintype.card V) A ∧
    forbCap (Fintype.card V) A + 2 * (2*(loadCap (Fintype.card V) A+6)) <
        sampleHits (Fintype.card V) A := by
  have hh := saturation_ok h
  have h' := oracle_room h
  have hle := Nat.div_le_div_right (c:=loadCap (Fintype.card V) A) (Nat.mul_le_mul_right (routeLimit A)
    (Nat.mul_le_mul_right (Fintype.card V) (show 3 ≤ 6 by decide)))
  constructor
  · have htt : 3 * Fintype.card V * routeLimit A / loadCap (Fintype.card V) A ≤
          6 * Fintype.card V * routeLimit A / loadCap (Fintype.card V) A := hle
    omega
  · omega

end Erdos184.CFSPrep
