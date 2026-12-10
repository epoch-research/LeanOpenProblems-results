import Submission.CoefficientSystem
import Submission.FourSquaresAP

/-!
# Uniform boundary-cover obstructions

The all-one coefficient system is impossible for positive APs of length at
least four with even exponent.  A single-anchor boundary system is impossible
at every length at least twenty-four.  These results do not assert that all
possible coefficient systems are boundary systems.
-/

namespace Erdos672Boundary

/-- Reciprocal offsets `3,4,6,12` turn four weighted squares into an AP. -/
theorem weighted_four_square_zero {T d a b c e : ℚ}
    (h3 : T + 3 * d = 3 * a ^ 2) (h4 : T + 4 * d = 4 * b ^ 2)
    (h6 : T + 6 * d = 6 * c ^ 2) (h12 : T + 12 * d = 12 * e ^ 2) : T = 0 := by
  have h₁ : a ^ 2 + c ^ 2 = 2 * b ^ 2 := by linarith
  have h₂ : b ^ 2 + e ^ 2 = 2 * c ^ 2 := by linarith
  have hab := FourSquaresAP.four_squares_ap_rat h₁ h₂
  linarith

/-- The all-one system, with no coprimality assumptions on the roots or AP. -/
theorem no_all_one_even {n d : ℚ} {k ell : ℕ}
    (hd : 0 < d) (hk : 4 ≤ k) (hell : Even ell) (Z : Fin k → ℚ)
    (heq : ∀ i, n + (i.val : ℚ) * d = Z i ^ ell) : False := by
  obtain ⟨r, hr⟩ := hell
  have hpow (i : Fin k) : Z i ^ ell = (Z i ^ r) ^ 2 := by
    rw [hr, pow_add, pow_two]
  have h0 := heq ⟨0, by omega⟩
  have h1 := heq ⟨1, by omega⟩
  have h2 := heq ⟨2, by omega⟩
  have h3 := heq ⟨3, by omega⟩
  rw [hpow] at h0 h1 h2 h3
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, add_zero] at h0 h1 h2 h3
  have hab := FourSquaresAP.four_squares_ap_rat
    (a := Z ⟨0, by omega⟩ ^ r) (b := Z ⟨1, by omega⟩ ^ r)
    (c := Z ⟨2, by omega⟩ ^ r) (d := Z ⟨3, by omega⟩ ^ r)
    (by linarith) (by linarith)
  linarith

/-- A boundary system cannot occur once one side of the anchor has twelve offsets. -/
theorem no_single_anchor_even {n d : ℚ} {k ell : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hk : 24 ≤ k) (hell : Even ell)
    (m : Fin k) (Z : Fin k → ℚ)
    (heq : ∀ i, i ≠ m →
      n + (i.val : ℚ) * d = (Nat.dist i.val m.val : ℚ) * Z i ^ ell) : False := by
  obtain ⟨a, ha⟩ := hell
  have hpow (i : Fin k) : Z i ^ ell = (Z i ^ a) ^ 2 := by
    rw [ha, pow_add, pow_two]
  let T : ℚ := n + (m.val : ℚ) * d
  have hT : 0 < T := by dsimp [T]; positivity
  by_cases hm : 12 ≤ m.val
  · have hleft (r : ℕ) (hr : 0 < r) (hr12 : r ≤ 12) :
        T + (r : ℚ) * (-d) =
          (r : ℚ) * (Z ⟨m.val - r, by omega⟩ ^ a) ^ 2 := by
      have hrm : r ≤ m.val := by omega
      have hne : (⟨m.val - r, by omega⟩ : Fin k) ≠ m := by
        intro h
        have := congrArg Fin.val h
        dsimp only at this
        omega
      have h := heq ⟨m.val - r, by omega⟩ hne
      have hdist : Nat.dist (m.val - r) m.val = r := by
        unfold Nat.dist
        omega
      rw [hdist, hpow] at h
      simp only [Nat.cast_sub hrm] at h
      dsimp [T]
      linear_combination h
    have hz := weighted_four_square_zero (hleft 3 (by omega) (by omega))
      (hleft 4 (by omega) (by omega)) (hleft 6 (by omega) (by omega))
      (hleft 12 (by omega) (by omega))
    exact (ne_of_gt hT) hz
  · have hright (r : ℕ) (hr : 0 < r) (hr12 : r ≤ 12) :
        T + (r : ℚ) * d =
          (r : ℚ) * (Z ⟨m.val + r, by omega⟩ ^ a) ^ 2 := by
      have hne : (⟨m.val + r, by omega⟩ : Fin k) ≠ m := by
        intro h
        have := congrArg Fin.val h
        dsimp only at this
        omega
      have h := heq ⟨m.val + r, by omega⟩ hne
      have hdist : Nat.dist (m.val + r) m.val = r := by
        unfold Nat.dist
        omega
      rw [hdist, hpow] at h
      simp only [Nat.cast_add] at h
      dsimp [T]
      linear_combination h
    have hz := weighted_four_square_zero (hright 3 (by omega) (by omega))
      (hright 4 (by omega) (by omega)) (hright 6 (by omega) (by omega))
      (hright 12 (by omega) (by omega))
    exact (ne_of_gt hT) hz

/-- Natural-number coefficient equations in the all-one case. -/
theorem no_all_one_coefficients {n d k ell : ℕ} (hd : 0 < d)
    (hk : 4 ≤ k) (hell : Even ell) (U V Z : Fin k → ℕ)
    (hU : ∀ i, U i = 1) (hV : ∀ i, V i = 1)
    (heq : ∀ i, (n + i.val * d) * V i = U i * Z i ^ ell) : False := by
  apply no_all_one_even (n := (n : ℚ)) (d := (d : ℚ))
    (by exact_mod_cast hd) hk hell (fun i => (Z i : ℚ))
  intro i
  have h := heq i
  rw [hU, hV, mul_one, one_mul] at h
  exact_mod_cast h

/-- Natural-number coefficient equations for any single-anchor boundary. -/
theorem no_single_anchor_coefficients {n d k ell : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hk : 24 ≤ k) (hell : Even ell) (m : Fin k) (U V Z : Fin k → ℕ)
    (hU : ∀ i, i ≠ m → U i = Nat.dist i.val m.val)
    (hV : ∀ i, i ≠ m → V i = 1)
    (heq : ∀ i, (n + i.val * d) * V i = U i * Z i ^ ell) : False := by
  apply no_single_anchor_even (n := (n : ℚ)) (d := (d : ℚ))
    (by exact_mod_cast hn) (by exact_mod_cast hd) hk hell m (fun i => (Z i : ℚ))
  intro i him
  have h := heq i
  rw [hU i him, hV i him, mul_one] at h
  exact_mod_cast h

/-- The all-one squareclass cover, allowing arbitrary rational square roots. -/
theorem no_all_one_squareclasses {n d : ℚ} {k : ℕ} (hd : 0 < d) (hk : 4 ≤ k)
    (hsq : ∀ i : Fin k, IsSquare (n + (i.val : ℚ) * d)) : False := by
  classical
  choose Z hZ using hsq
  apply no_all_one_even hd hk (by decide : Even 2) Z
  intro i
  simpa only [pow_two] using hZ i

/-- The single-anchor squareclass cover, not just exact integer coefficients. -/
theorem no_single_anchor_squareclasses {n d : ℚ} {k : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hk : 24 ≤ k) (m : Fin k)
    (hsq : ∀ i : Fin k, i ≠ m →
      IsSquare ((n + (i.val : ℚ) * d) / (Nat.dist i.val m.val : ℚ))) : False := by
  classical
  have hex (i : Fin k) : ∃ z : ℚ, i ≠ m →
      n + (i.val : ℚ) * d = (Nat.dist i.val m.val : ℚ) * z ^ 2 := by
    by_cases him : i = m
    · exact ⟨0, fun h => False.elim (h him)⟩
    · obtain ⟨z, hz⟩ := hsq i him
      have hne : (Nat.dist i.val m.val : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.dist_pos_of_ne (fun h => him (Fin.ext h))).ne'
      have h := (div_eq_iff hne).mp hz
      exact ⟨z, fun _ => by nlinarith only [h]⟩
  choose Z hZ using hex
  exact no_single_anchor_even hn hd hk (by decide : Even 2) m Z hZ

/-- The all-one or single-anchor pattern, up to rational square factors. -/
def IsBoundarySquareClass {k : ℕ} (U V : Fin k → ℕ) : Prop :=
  (∀ i, IsSquare ((U i : ℚ) / (V i : ℚ))) ∨
    ∃ m : Fin k, ∀ i, i ≠ m →
      IsSquare ((U i : ℚ) / ((V i : ℚ) * (Nat.dist i.val m.val : ℚ)))

lemma square_of_even_power_equation {a b u z : ℚ} {ell : ℕ}
    (hb : b ≠ 0) (hell : Even ell) (hu : IsSquare (u / b))
    (heq : a * b = u * z ^ ell) : IsSquare a := by
  have ha : a = (u * z ^ ell) / b := (eq_div_iff hb).mpr heq
  rw [ha]
  rw [mul_div_right_comm]
  exact hu.mul (hell.isSquare_pow z)

/-- Every boundary squareclass pattern is globally excluded, uniformly in the length. -/
theorem no_boundary_squareclass_coefficients {n d k ell : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hk : 24 ≤ k) (hell : Even ell)
    (U V Z : Fin k → ℕ) (hV : ∀ i, 0 < V i)
    (hB : IsBoundarySquareClass U V)
    (heq : ∀ i, (n + i.val * d) * V i = U i * Z i ^ ell) : False := by
  have hv (i : Fin k) : (V i : ℚ) ≠ 0 := by exact_mod_cast (hV i).ne'
  have ht (i : Fin k) :
      ((n : ℚ) + (i.val : ℚ) * (d : ℚ)) * (V i : ℚ) =
        (U i : ℚ) * (Z i : ℚ) ^ ell := by exact_mod_cast heq i
  rcases hB with hOne | ⟨m, hAnchor⟩
  · apply no_all_one_squareclasses (n := (n : ℚ)) (d := (d : ℚ))
      (by exact_mod_cast hd) (by omega : 4 ≤ k)
    intro i
    exact square_of_even_power_equation (hv i) hell (hOne i) (ht i)
  · apply no_single_anchor_squareclasses (n := (n : ℚ)) (d := (d : ℚ))
      (by exact_mod_cast hn) (by exact_mod_cast hd) hk m
    intro i him
    have hdist : (Nat.dist i.val m.val : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.dist_pos_of_ne (fun h => him (Fin.ext h))).ne'
    apply square_of_even_power_equation (mul_ne_zero (hv i) hdist) hell (hAnchor i him)
    calc
      (((n : ℚ) + (i.val : ℚ) * (d : ℚ)) / (Nat.dist i.val m.val : ℚ)) *
          ((V i : ℚ) * (Nat.dist i.val m.val : ℚ)) =
          ((n : ℚ) + (i.val : ℚ) * (d : ℚ)) * (V i : ℚ) := by field_simp
      _ = (U i : ℚ) * (Z i : ℚ) ^ ell := ht i

/-- A hypothetical even-power product must yield a nonboundary coefficient pair. -/
theorem power_has_nonboundary_coefficients {n d k q ell : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hnd : Nat.Coprime n d) (hk : 24 ≤ k)
    (hell : 0 < ell) (heven : Even ell)
    (hp : Erdos672Valuation.apProd n d k = q ^ ell) :
    ∃ U V Z : Fin k → ℕ,
      (U, V) ∈ Erdos672Valuation.PowerCoefficients.coefficientCandidates k ∧
      ¬ IsBoundarySquareClass U V ∧
      (∀ i, 0 < Z i) ∧ Pairwise (fun i j => Nat.Coprime (Z i) (Z j)) ∧
      (∏ i, Z i) = q ∧ ∀ i, (n + i.val * d) * V i = U i * Z i ^ ell := by
  obtain ⟨U, V, hUV, Z, hZ, hpair, hroot, hterms⟩ :=
    (Erdos672Valuation.PowerCoefficients.power_iff_coefficient_system
      hn hnd (by omega : 1 ≤ k) hell).mp hp
  refine ⟨U, V, Z, hUV, ?_, hZ, hpair, hroot, hterms⟩
  intro hB
  exact no_boundary_squareclass_coefficients hn hd hk heven U V Z
    (fun i => (Erdos672Valuation.PowerCoefficients.candidate_pos hUV i).2) hB hterms

end Erdos672Boundary
