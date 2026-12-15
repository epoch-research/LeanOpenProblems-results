import Submission.Decomposition713

/-!
# Analytic dominance behind asymmetric gluing

This module is independent of `Submission.Spec`.  It verifies the real-analysis
step used in the gluing research note: if a nonnegative error scale is
little-o of a dominant scale, then their mixed geometric-mean term is also
little-o, and a nonnegative gap of that size preserves a sharp equivalent.
The graph-theoretic edge-gluing inequality itself is not formalized here.
-/

open SimpleGraph Filter Asymptotics Topology

namespace Gluing713

universe u v w

/-- A mixed geometric mean is negligible relative to its dominant factor.
The exponent is allowed to be any `θ ∈ (0,1]`; functions may vanish. -/
theorem mixed_rpow_isLittleO (x y : ℕ → ℝ) (θ : ℝ)
    (hθ : 0 < θ) (hθone : θ ≤ 1)
    (hx : ∀ᶠ n in atTop, 0 ≤ x n)
    (hy : y =o[atTop] x) :
    (fun n => x n ^ (1 - θ) * y n ^ θ) =o[atTop] x := by
  have hp : (fun n => y n ^ θ) =o[atTop] (fun n => x n ^ θ) :=
    hy.rpow hθ hx
  have hm := (isBigO_refl (fun n : ℕ => x n ^ (1 - θ)) atTop).mul_isLittleO hp
  apply hm.congr' (EventuallyEq.rfl)
  filter_upwards [hx] with n hn
  rw [← Real.rpow_add_of_nonneg hn (by linarith : 0 ≤ 1 - θ) hθ.le]
  simp

/-- A two-sided nonnegative gap bounded by a little-o error gives exact
asymptotic equivalence; no monotonicity is required. -/
theorem equivalent_of_littleO_gap (x z e : ℕ → ℝ)
    (hgap : ∀ᶠ n in atTop, x n ≤ z n ∧ z n ≤ x n + e n)
    (he : e =o[atTop] x) : IsEquivalent atTop z x := by
  change (fun n => z n - x n) =o[atTop] x
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [hgap, he.bound hε] with n hn hne
  have h0 : 0 ≤ z n - x n := sub_nonneg.mpr hn.1
  have he0 : 0 ≤ e n := by linarith [hn.1, hn.2]
  have hd : ‖z n - x n‖ ≤ ‖e n‖ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg he0]
    linarith [hn.2]
  exact hd.trans hne

/-- The mixed-error inequality appearing in the one-cut-vertex gluing bound
implies `z ~ x` whenever the subordinate scale `y` is `o(x)`. -/
theorem equivalent_of_mixed_gap (x y z : ℕ → ℝ) (θ C : ℝ)
    (hθ : 0 < θ) (hθone : θ ≤ 1)
    (hx : ∀ᶠ n in atTop, 0 ≤ x n)
    (hy : y =o[atTop] x)
    (hgap : ∀ᶠ n in atTop,
      x n ≤ z n ∧
      z n ≤ x n + C * (x n ^ (1 - θ) * y n ^ θ + y n)) :
    IsEquivalent atTop z x := by
  have hm := mixed_rpow_isLittleO x y θ hθ hθone hx hy
  have he := (hm.add hy).const_mul_left C
  exact equivalent_of_littleO_gap x z _ hgap he

/-- A convenient explicit estimate for the one-sided edge-gluing coefficient. -/
theorem one_div_sub_cube_le (δ : ℝ) (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2) :
    1 / (1 - δ) ^ 3 ≤ 1 + 24 * δ := by
  have hb : (1 : ℝ) / 2 ≤ 1 - δ := by linarith
  have hc := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hb 3
  norm_num at hc
  have hp : 0 < (1 - δ) ^ 3 := pow_pos (by linarith) 3
  have hprod1 := mul_nonneg (sq_nonneg δ) (show 0 ≤ 3 - δ by linarith)
  have hprod2 := mul_nonneg hδ (show 0 ≤ (1 - δ) ^ 3 - 1 / 8 by linarith)
  apply (div_le_iff₀ hp).2
  nlinarith

/-- If the asymmetric edge-gluing estimate holds for every small retention
parameter, and the second scale is negligible, the upper and lower bounds
already force sharp equivalence.  This does not assume a power law. -/
theorem equivalent_of_asymmetric_bounds (x y z : ℕ → ℝ)
    (hx : ∀ᶠ n in atTop, 0 ≤ x n)
    (hy : y =o[atTop] x)
    (hlo : ∀ᶠ n in atTop, x n ≤ z n)
    (hup : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∀ᶠ n in atTop, z n ≤ x n / (1 - δ) ^ 3 + y n / δ ^ 3) :
    IsEquivalent atTop z x := by
  change (fun n => z n - x n) =o[atTop] x
  apply IsLittleO.of_bound
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / 48)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : 24 * δ ≤ ε / 2 := by
    have h := min_le_right ((1 : ℝ) / 2) (ε / 48)
    dsimp [δ]
    linarith
  have hδcube : 0 < δ ^ 3 := pow_pos hδ 3
  have hη : 0 < ε * δ ^ 3 / 2 := by positivity
  filter_upwards [hx, hlo, hup δ hδ hδhalf, hy.bound hη] with n hxn hln hun hsmall
  have hsmall' : |y n| ≤ (ε * δ ^ 3 / 2) * x n := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hxn] using hsmall
  have hysmall : y n / δ ^ 3 ≤ (ε / 2) * x n := by
    apply (div_le_iff₀ hδcube).2
    have h := (le_abs_self (y n)).trans hsmall'
    nlinarith
  have hquot : x n / (1 - δ) ^ 3 ≤ (1 + 24 * δ) * x n := by
    calc
      _ = (1 / (1 - δ) ^ 3) * x n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (one_div_sub_cube_le δ hδ.le hδhalf) hxn
  have hδx : (24 * δ) * x n ≤ (ε / 2) * x n :=
    mul_le_mul_of_nonneg_right hδε hxn
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hln), abs_of_nonneg hxn]
  nlinarith

/-- A graph consequence of a mixed gluing bound.  This theorem assumes the
bound, rather than asserting the unformalized graph-combinatorial argument
that produces it under suitable rooted symmetries. -/
theorem graph_equivalent_of_mixed_bound {U : Type u} {V : Type v} {W : Type w}
    [Fintype U] [Fintype V] [Fintype W]
    (J : SimpleGraph U) (F : SimpleGraph V) (H : SimpleGraph W) (C : ℝ)
    (hlin : (fun n : ℕ => (n : ℝ)) =o[atTop]
      (fun n => (extremalNumber n J : ℝ)))
    (hsub : (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop]
      (fun n => (extremalNumber n J : ℝ)))
    (hgap : ∀ᶠ n : ℕ in atTop,
      (extremalNumber n J : ℝ) ≤ (extremalNumber n H : ℝ) ∧
      (extremalNumber n H : ℝ) ≤ (extremalNumber n J : ℝ) + C *
        ((extremalNumber n J : ℝ) ^ ((3 : ℝ) / 4) *
          ((extremalNumber n F : ℝ) + n) ^ ((1 : ℝ) / 4) +
          ((extremalNumber n F : ℝ) + n))) :
    IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n => (extremalNumber n J : ℝ)) := by
  apply equivalent_of_mixed_gap
    (fun n => (extremalNumber n J : ℝ))
    (fun n => (extremalNumber n F : ℝ) + n)
    (fun n => (extremalNumber n H : ℝ)) ((1 : ℝ) / 4) C
    (by norm_num) (by norm_num)
  · filter_upwards [] with n
    exact Nat.cast_nonneg _
  · exact hsub.add hlin
  · convert hgap using 1
    norm_num

/-- Under the same hypotheses, every sharp power law transfers in both
 directions with exactly the same coefficient and exponent. -/
theorem graph_sharp_power_iff_of_mixed_bound
    {U : Type u} {V : Type v} {W : Type w}
    [Fintype U] [Fintype V] [Fintype W]
    (J : SimpleGraph U) (F : SimpleGraph V) (H : SimpleGraph W) (C : ℝ)
    (hlin : (fun n : ℕ => (n : ℝ)) =o[atTop]
      (fun n => (extremalNumber n J : ℝ)))
    (hsub : (fun n : ℕ => (extremalNumber n F : ℝ)) =o[atTop]
      (fun n => (extremalNumber n J : ℝ)))
    (hgap : ∀ᶠ n : ℕ in atTop,
      (extremalNumber n J : ℝ) ≤ (extremalNumber n H : ℝ) ∧
      (extremalNumber n H : ℝ) ≤ (extremalNumber n J : ℝ) + C *
        ((extremalNumber n J : ℝ) ^ ((3 : ℝ) / 4) *
          ((extremalNumber n F : ℝ) + n) ^ ((1 : ℝ) / 4) +
          ((extremalNumber n F : ℝ) + n)))
    (a c : ℝ) :
    IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n => c * (n : ℝ) ^ a) ↔
    IsEquivalent atTop (fun n : ℕ => (extremalNumber n J : ℝ))
      (fun n => c * (n : ℝ) ^ a) := by
  have heq := graph_equivalent_of_mixed_bound J F H C hlin hsub hgap
  exact ⟨fun hh => heq.symm.trans hh, fun hj => heq.trans hj⟩

end Gluing713

#print axioms Gluing713.mixed_rpow_isLittleO
#print axioms Gluing713.equivalent_of_littleO_gap
#print axioms Gluing713.equivalent_of_mixed_gap
#print axioms Gluing713.one_div_sub_cube_le
#print axioms Gluing713.equivalent_of_asymmetric_bounds
#print axioms Gluing713.graph_equivalent_of_mixed_bound
#print axioms Gluing713.graph_sharp_power_iff_of_mixed_bound
