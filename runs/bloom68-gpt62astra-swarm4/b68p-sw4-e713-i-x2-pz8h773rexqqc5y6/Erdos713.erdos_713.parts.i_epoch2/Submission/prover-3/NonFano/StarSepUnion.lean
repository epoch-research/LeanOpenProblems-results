import Submission.NonFano.StarSepPair
import Submission.NonFano.StarSepTriple

/-! # A fixed finite union of local obstructions

The number of tests depends only on `r,b`, not the vertex type. Incidence
violations need no test: they never occur on a positive atom.
-/
namespace NonFano.StarTest
open Finset

/-- Index set for the union bound; retaining redundant tests avoids
subtractions in small or zero arities. -/
inductive SepTest (r b : ℕ)
  | collision (p q : Slot r b)
  | leafEdge (p q : Branch r b)
  | otherEdge (i : Fin r) (p : Branch r b)
  | triple (p q s : Branch r b)
  deriving Fintype, DecidableEq

variable {r b : ℕ} {V : Type*}

def mixedIndices (p q s : Branch r b) : Prop :=
  p ≠ q ∧ p ≠ s ∧ q ≠ s ∧ ¬(p.1 = q.1 ∧ p.1 = s.1)

def SepTest.fails (w : SepTest r b) (G : SimpleGraph V) (a : Sample r b V) : Prop :=
  match w with
  | .collision p q => p ≠ q ∧ slot a p = slot a q
  | .leafEdge p q => G.Adj (branch a p) (branch a q)
  | .otherEdge i p => i ≠ p.1 ∧ G.Adj (a i).center (branch a p)
  | .triple p q s => mixedIndices p q s ∧
      ∃ z, G.Adj z (branch a p) ∧ G.Adj z (branch a q) ∧ G.Adj z (branch a s)

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Coverage of exactly the bad event on the support of the sampling law. -/
theorem not_separated_iff_test {a : Sample r b V} (ha : 0 < sampleWt G a) :
    ¬Separated G a ↔ ∃ w : SepTest r b, w.fails G a := by
  classical
  constructor
  · intro h; by_contra! hw; apply h
    refine ⟨?_, sampleWt_pos_incident G ha, ?_, ?_, ?_⟩
    · intro p q he; by_contra hn; exact hw (.collision p q) ⟨hn, he⟩
    · intro p q; exact hw (.leafEdge p q)
    · intro i p hn he; exact hw (.otherEdge i p) ⟨hn, he⟩
    · intro p q s hpq hps hqs hmix hex
      exact hw (.triple p q s) ⟨⟨hpq,hps,hqs,hmix⟩,hex⟩
  · rintro ⟨w,h⟩ hs; cases w with
    | collision p q => exact h.1 (hs.injective h.2)
    | leafEdge p q => exact hs.noBranchAdj p q h
    | otherEdge i p => exact hs.noOtherCenter i p h.1 h.2
    | triple p q s => exact hs.noMixedTriple p q s h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2

/-- Six scalar inequalities suffice to bound *every* local separation test by
`η`. `B` is the strict cutoff, so the off-diagonal tail is `richMass G (B+1)`. -/
structure SepRatesLE (B : ℕ) (η : ℝ) : Prop where
  crossEq : (Fintype.card V : ℝ) * atomCap G ^ 2 ≤ η
  crossAdj : (Fintype.card V : ℝ) * G.maxDegree * atomCap G ^ 2 ≤ η
  sameEq : (Fintype.card V : ℝ) * G.maxDegree / Z G ≤ η
  sameAdj : ((B : ℝ) * Fintype.card V * G.maxDegree + richMass G (B+1)) / Z G ≤ η
  three : (∑ v : V, (G.degree v : ℝ)^3) * atomCap G ^ 3 ≤ η
  twoOne : atomCap G * G.maxDegree / Z G * sqCodegMass G ≤ η

private theorem prob_mixed_triple_le (hZ : 0 < Z G) (p q s : Branch r b)
    (hm : mixedIndices p q s) {B : ℕ} {η : ℝ} (H : SepRatesLE G B η) :
    prob G (fun a => ∃ z, G.Adj z (branch a p) ∧ G.Adj z (branch a q) ∧ G.Adj z (branch a s)) ≤ η := by
  obtain ⟨i,u⟩ := p; obtain ⟨j,v⟩ := q; obtain ⟨k,w⟩ := s
  obtain ⟨hpq,hps,hqs,hm⟩ := hm
  by_cases hij : i = j
  · subst j
    exact (prob_triple_two_one_le G hZ (fun e => hm ⟨rfl,e⟩) (fun e => hpq (congrArg (Prod.mk i) e)) w).trans H.twoOne
  by_cases hik : i = k
  · subst k
    refine (prob_mono G ?_).trans ((prob_triple_two_one_le G hZ hij (fun e => hps (congrArg (Prod.mk i) e)) v).trans H.twoOne)
    rintro a ⟨z,hu,hv,hw⟩; exact ⟨z,hu,hw,hv⟩
  by_cases hjk : j = k
  · subst k
    refine (prob_mono G ?_).trans ((prob_triple_two_one_le G hZ (Ne.symm hij) (fun e => hqs (congrArg (Prod.mk j) e)) u).trans H.twoOne)
    rintro a ⟨z,hu,hv,hw⟩; exact ⟨z,hv,hw,hu⟩
  exact (prob_triple_three_le G hZ (i,u) (j,v) (k,w) hij hik hjk).trans H.three

/-- Uniform one-test bound, including all orderings of a two-group triple. -/
theorem prob_sepTest_le (hZ : 0 < Z G) {B : ℕ} {η : ℝ} (H : SepRatesLE G B η)
    (w : SepTest r b) : prob G (w.fails G) ≤ η := by
  have hη : 0 ≤ η := (show 0 ≤ (Fintype.card V : ℝ) * atomCap G ^ 2 by positivity).trans H.crossEq
  cases w with
  | collision p q =>
    by_cases hpq : p = q
    · exact (prob_le_zero_of_impossible G (fun _ _ h => h.1 hpq)).trans hη
    obtain ⟨i,u⟩ := p; obtain ⟨j,v⟩ := q
    by_cases hij : i = j
    · subst j; refine (prob_mono G (fun _ h => h.2)).trans ?_
      exact (prob_same_slots_eq_le G hZ i (fun e => hpq (congrArg (Prod.mk i) e))).trans H.sameEq
    · exact (prob_mono G (fun _ h => h.2)).trans ((prob_cross_slots_eq_le G hZ (i,u) (j,v) hij).trans H.crossEq)
  | leafEdge p q =>
    by_cases hpq : p = q
    · subst q; exact (prob_le_zero_of_impossible G (fun _ _ h => h.ne rfl)).trans hη
    obtain ⟨i,u⟩ := p; obtain ⟨j,v⟩ := q
    by_cases hij : i = j
    · subst j; exact (prob_same_leaves_adj_le G hZ i (fun e => hpq (congrArg (Prod.mk i) e)) B).trans H.sameAdj
    · exact (prob_cross_slots_adj_le G hZ (i,some u) (j,some v) hij).trans H.crossAdj
  | otherEdge i p =>
    by_cases hi : i = p.1
    · exact (prob_le_zero_of_impossible G (fun _ _ h => h.1 hi)).trans hη
    · exact (prob_mono G (fun _ h => h.2)).trans ((prob_cross_slots_adj_le G hZ (i,none) (p.1,some p.2) hi).trans H.crossAdj)
  | triple p q s =>
    by_cases hm : mixedIndices p q s
    · exact (prob_mono G (fun _ h => h.2)).trans (prob_mixed_triple_le G hZ p q s hm H)
    · exact (prob_le_zero_of_impossible G (fun _ _ h => hm h.1)).trans hη

/-- Deterministic finite union bound. The multiplier is a fixed arity
constant even if the host graphs and their orders vary. -/
theorem prob_not_separated_le_of_rates (r b : ℕ) (hZ : 0 < Z G) {B : ℕ} {η : ℝ}
    (H : SepRatesLE G B η) : prob G (fun a : Sample r b V => ¬Separated G a) ≤
      (Fintype.card (SepTest r b) : ℝ) * η := by
  calc
    _ ≤ prob G (fun a => ∃ w : SepTest r b, w.fails G a) :=
      prob_mono_support G (fun _ ha => (not_separated_iff_test G ha).mp)
    _ ≤ ∑ w : SepTest r b, prob G (w.fails G) := prob_exists_le G _
    _ ≤ ∑ _ : SepTest r b, η := sum_le_sum fun w _ => prob_sepTest_le G hZ H w
    _ = _ := by simp

end NonFano.StarTest
