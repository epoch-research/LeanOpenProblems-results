import Submission.ProtectedRotationCycle
import Submission.ProtectedRotationWeights

/-!
# Adaptive quarter-density extraction from a light protected cycle

The pool is selected at the support's own threshold
`M / (24 (log M)^2)`. Its scale is the attained minimum **original ambient**
degree on the selected pool, not an input degree scale. The support is
recomputed as the exact original closed neighborhood, never degree-truncated.

`adaptive_quantile_of_light_protected_cycle` is the consumer of the structural
API; `heavy_cycle_or_adaptive_polylog` combines it with the unconditional
rotation construction. Neither theorem uses evenness, connectivity, LSMW,
or a cycle-decomposition target.
-/

set_option autoImplicit false

namespace ProtectedRotation

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj]

/-- Total exact original-degree price, counting each cycle vertex once. -/
noncomputable def cycleWeight {u : V} (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Walk u u) : ℝ := ∑ v ∈ C.support.toFinset, degreeWeight (G.degree v)

/-- The minimum is attained at an actual selected original label. -/
def IsDegreeMinimum (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (h : ℕ) : Prop :=
  (∃ v ∈ P, G.degree v = h) ∧ ∀ v ∈ P, h ≤ G.degree v

omit [DecidableEq V] in
theorem exists_degreeMinimum (P : Finset V) (hP : P.Nonempty) :
    ∃ h, IsDegreeMinimum G P h := by
  obtain ⟨v, hv, hmin⟩ := P.exists_min_image (fun v => G.degree v) hP
  exact ⟨G.degree v, ⟨v, hv, rfl⟩, hmin⟩

omit [DecidableEq V] in
theorem IsDegreeMinimum.minDegree_le {P : Finset V} {h : ℕ}
    (hm : IsDegreeMinimum G P h) : G.minDegree ≤ h := by
  obtain ⟨v, _, rfl⟩ := hm.1
  exact G.minDegree_le_degree v

/-- Every selected original degree lies between the attained minimum and
one less than the exact closed-support order. This includes all original
neighbors, not only edges used on the protecting cycle. -/
theorem IsDegreeMinimum.degree_window {P : Finset V} {h : ℕ}
    (hm : IsDegreeMinimum G P h) {v : V} (hv : v ∈ P) :
    h ≤ G.degree v ∧ G.degree v < (closedNeighborhood G P).card :=
  ⟨hm.2 v hv, degree_lt_card_closedNeighborhood hv⟩

omit [DecidableEq V] in
/-- Price/quantile counting on an arbitrary finite label set. All other
vertices may have arbitrarily high original degree. -/
theorem card_low_degree_lt (S : Finset V) (hdeg : ∀ v, 2 ≤ G.degree v)
    (hlight : ∑ v ∈ S, degreeWeight (G.degree v) < 2) {H : ℝ} (hH : 2 ≤ H) :
    ((S.filter (fun v => (G.degree v : ℝ) < H)).card : ℝ) < priceScale H := by
  classical
  let B := S.filter (fun v => (G.degree v : ℝ) < H)
  have hbound : (B.card : ℝ) * (2 / priceScale H) ≤ ∑ v ∈ B, degreeWeight (G.degree v) := by
    calc
      (B.card : ℝ) * (2 / priceScale H) = ∑ _v ∈ B, (2 / priceScale H) := by simp
      _ ≤ ∑ v ∈ B, degreeWeight (G.degree v) := by
        apply Finset.sum_le_sum
        intro v hv
        apply degreePrice_lower_at
        · exact_mod_cast hdeg v
        · exact (Finset.mem_filter.mp hv).2.le
  have hsub : ∑ v ∈ B, degreeWeight (G.degree v) ≤ ∑ v ∈ S, degreeWeight (G.degree v) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v _ _ => (degreeWeight_pos (hdeg v)).le)
  have hlt : (B.card : ℝ) * 2 / priceScale H < 2 := by
    simpa only [mul_div_assoc] using hbound.trans_lt (hsub.trans_lt hlight)
  have hmul := (div_lt_iff₀ (priceScale_pos (by linarith : 0 ≤ H))).mp hlt
  change (B.card : ℝ) < priceScale H
  linarith

/-- Lightness of the *protected actual cycle* yields a dense selected pool at
its own attained degree minimum. `P` is a subset of the full endpoint pool;
its support is exactly `Γ_G(P)`, retaining every original neighbor and chord. -/
theorem adaptive_quantile_of_light_protected_cycle {u : V} {C : G.Walk u u}
    {R : Finset V} (_hC : C.IsCycle) (hR : R.Nonempty)
    (hsub : closedNeighborhood G R ⊆ C.support.toFinset)
    (hcard : (closedNeighborhood G R).card ≤ 3 * R.card)
    (hδ : ∀ v, ⌈Real.exp 32⌉₊ ≤ G.degree v) (hlight : cycleWeight G C < 2) :
    ∃ (P : Finset V) (h : ℕ),
      P.Nonempty ∧ P ⊆ R ∧ IsDegreeMinimum G P h ∧ ⌈Real.exp 32⌉₊ ≤ h ∧
      (closedNeighborhood G P).card ≤ 4 * P.card ∧
      ((closedNeighborhood G P).card : ℝ) ≤ 96 * (h : ℝ) * (Real.log h) ^ 2 := by
  classical
  let M : ℕ := (closedNeighborhood G R).card
  have hdeg : ∀ v, 2 ≤ G.degree v := fun v => two_le_degree_cutoff.trans (hδ v)
  have hM : Real.exp 32 ≤ (M : ℝ) := by
    obtain ⟨v, hv⟩ := hR
    have hvM : (G.degree v : ℝ) < (M : ℝ) := by
      exact_mod_cast degree_lt_card_closedNeighborhood hv
    have hvd : (⌈Real.exp 32⌉₊ : ℝ) ≤ G.degree v := by exact_mod_cast hδ v
    exact (Nat.le_ceil _).trans (hvd.trans hvM.le)
  let a := quantileThreshold (M : ℝ)
  obtain ⟨ha, hscale, hMbound⟩ := quantileThreshold_estimates hM
  have ha' : 2 ≤ a := ha
  let P := R.filter (fun v => a ≤ (G.degree v : ℝ))
  let B := R.filter (fun v => (G.degree v : ℝ) < a)
  have hPsub : P ⊆ R := Finset.filter_subset _ _
  have hRlight : ∑ v ∈ R, degreeWeight (G.degree v) < 2 := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      ((subset_closedNeighborhood G R).trans hsub)
      (fun v _ _ => (degreeWeight_pos (hdeg v)).le)
    exact hs.trans_lt hlight
  have hB : (B.card : ℝ) < (M : ℝ) / 12 :=
    (card_low_degree_lt R hdeg hRlight ha').trans_le hscale
  have hparts : P.card + B.card = R.card := by
    simpa only [P, B, not_le] using
      (Finset.card_filter_add_card_filter_not (s := R) (fun v => a ≤ (G.degree v : ℝ)))
  have hpartsR : (P.card : ℝ) + (B.card : ℝ) = (R.card : ℝ) := by exact_mod_cast hparts
  have hcardR : (M : ℝ) ≤ 3 * (R.card : ℝ) := by exact_mod_cast hcard
  have hdensity : (M : ℝ) < 4 * (P.card : ℝ) := by linarith
  have hMpos : 0 < (M : ℝ) := (Real.exp_pos 32).trans_le hM
  have hP : P.Nonempty := Finset.card_pos.mp (by
    have : (0 : ℝ) < P.card := by linarith
    exact_mod_cast this)
  obtain ⟨h, hmin⟩ := exists_degreeMinimum (G := G) P hP
  obtain ⟨v, hv, hvh⟩ := hmin.1
  have hah : a ≤ (h : ℝ) := by
    have := (Finset.mem_filter.mp hv).2
    simpa only [hvh] using this
  have hcutoff : ⌈Real.exp 32⌉₊ ≤ h := by rw [← hvh]; exact hδ v
  have hOmega := Finset.card_le_card (closedNeighborhood_mono G hPsub)
  have hN : ((closedNeighborhood G P).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hOmega
  have hfour : (closedNeighborhood G P).card ≤ 4 * P.card := by
    exact_mod_cast (hN.trans hdensity.le)
  have hmono : 96 * a * (Real.log a) ^ 2 ≤ 96 * (h : ℝ) * (Real.log h) ^ 2 := by
    have hm := mul_log_sq_mono (by linarith : 1 ≤ a) hah
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 96)
  exact ⟨P, h, hP, hPsub, hmin, hcutoff, hfour, hN.trans (hMbound.trans hmono)⟩

/-- Unconditional adaptive polylogarithmic dichotomy. The same actual cycle
constructed by full reversible rotations is either heavy or supplies the
quantile pool. All numerical constants are fixed before choosing `G`. -/
theorem heavy_cycle_or_adaptive_polylog [Nonempty V]
    (hδ : ⌈Real.exp 32⌉₊ ≤ G.minDegree) :
    (∃ (u : V) (C : G.Walk u u), C.IsCycle ∧ 2 ≤ cycleWeight G C) ∨
    ∃ (P : Finset V) (h : ℕ),
      P.Nonempty ∧ IsDegreeMinimum G P h ∧ ⌈Real.exp 32⌉₊ ≤ h ∧
      (closedNeighborhood G P).card ≤ 4 * P.card ∧
      ((closedNeighborhood G P).card : ℝ) ≤ 96 * (h : ℝ) * (Real.log h) ^ 2 := by
  obtain ⟨u, C, R, hC, hR, hsub, hcard⟩ :=
    exists_protected_cycle (two_le_degree_cutoff.trans hδ)
  by_cases hw : 2 ≤ cycleWeight G C
  · exact Or.inl ⟨u, C, hC, hw⟩
  · obtain ⟨P, h, hP, _, hm, hh, hfour, hpoly⟩ :=
      adaptive_quantile_of_light_protected_cycle hC hR hsub hcard
        (fun v => hδ.trans (G.minDegree_le_degree v)) (lt_of_not_ge hw)
    exact Or.inr ⟨P, h, hP, hm, hh, hfour, hpoly⟩

/-- Heavy-free form for downstream original-star consumers. -/
theorem adaptive_polylog_of_all_cycles_light [Nonempty V]
    (hδ : ⌈Real.exp 32⌉₊ ≤ G.minDegree)
    (hlight : ∀ (u : V) (C : G.Walk u u), C.IsCycle → cycleWeight G C < 2) :
    ∃ (P : Finset V) (h : ℕ),
      P.Nonempty ∧ IsDegreeMinimum G P h ∧ ⌈Real.exp 32⌉₊ ≤ h ∧
      (closedNeighborhood G P).card ≤ 4 * P.card ∧
      ((closedNeighborhood G P).card : ℝ) ≤ 96 * (h : ℝ) * (Real.log h) ^ 2 := by
  rcases heavy_cycle_or_adaptive_polylog hδ with ⟨u, C, hC, hw⟩ | hp
  · exact (not_lt_of_ge hw (hlight u C hC)).elim
  · exact hp

end ProtectedRotation
