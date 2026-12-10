import Submission.TriCRTPeaks

/-! Cyclic contraction, deterministic bin selection and tail replacement. The
bin test below avoids counting the three exceptional sets of small amplitudes. -/
namespace Erdos773.TriCRT
open Finset Complex
open scoped BigOperators ComplexConjugate
noncomputable section
variable {s : ℕ} [NeZero s]

lemma conj_wave (e : ℤˣ) (k r : ZMod s) : conj (wave e k r) = wave e (-k) r := by
  have h := wave_int (s := s) e (k.val:ℤ) (r.val:ℤ)
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at h
  rw [h,conj_turn,← k.natCast_zmod_val, wave_neg_val]; simp [neg_div]

lemma inner_synth (e : ℤˣ) (A b : ZMod s → ℂ) :
    (𝔼 r, A r * conj (synth e b r)) = ∑ k, coeff e A k * conj (b k) := by
  simp only [Fintype.expect_eq_sum_div_card, ZMod.card,synth, map_sum, map_mul,conj_wave, mul_sum]
  rw [sum_comm]; unfold coeff
  have h (k r : ZMod s) : A r * (conj (b k) * wave e (-k) r) =
      (A r * wave e (-k) r) * conj (b k) := by ring
  simp_rw [h, ← sum_mul]; rw [sum_div]; apply sum_congr rfl; intros; ring

theorem cyclic_parseval (e : ℤˣ) (A : ZMod s → ℂ) : (l2 A)^2 = ∑ k, ‖coeff e A k‖^2 := by
  apply Complex.ofReal_inj.mp; rw [cast_sq_l2]
  have h := inner_synth e A (coeff e A)
  simp only [synth_coeff, Fintype.expect_eq_sum_div_card, ZMod.card] at h
  rw [h]; simp only [Complex.mul_conj, Complex.sq_norm, Complex.ofReal_sum]

theorem l2_top_le (e : ℤˣ) (A : ZMod s → ℂ) (τ : ℝ) : l2 (top e A τ) ≤ l2 A := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  change l2 (top e A τ)^2 ≤ l2 A^2
  rw [cyclic_parseval e, cyclic_parseval e A]; apply sum_le_sum; intro k _
  rw [coeff_top]; split_ifs <;> simp

/-- The sum of the moduli of the head coefficients costs energy/threshold. -/
theorem top_l1_le (e : ℤˣ) (A : ZMod s → ℂ) {τ : ℝ} (hτ : 0 < τ) :
    ∑ k, ‖coeff e (top e A τ) k‖ ≤ l2 A^2 / τ := by
  rw [le_div_iff₀ hτ, sum_mul, cyclic_parseval e]
  apply sum_le_sum; intro k _; rw [coeff_top]; split_ifs with h
  · simpa [sq] using mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · simp

/-- If Σ|C| is large compared with the total squared norms, then one common bin
has |C| > η³. No bound on the number of bins occurs anywhere. -/
theorem exists_bin {T : Type*} [Fintype T] (C : T → ℂ) (a b c : T → ℝ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) (hc : ∀ t, 0 ≤ c t)
    (h : ∀ t, ‖C t‖ ≤ a t*b t*c t) (η : ℝ) (hη : 0 ≤ η)
    (H : η*(∑ t : T, ((a t)^2+(b t)^2+(c t)^2)) < ∑ t, ‖C t‖) : ∃ t, η^3 < ‖C t‖ := by
  by_contra! hf; apply H.not_ge; rw [mul_sum]; apply sum_le_sum; intro t _
  let m := max (a t) (max (b t) (c t))
  have hm : 0 ≤ m := (ha _).trans (le_max_left ..)
  have hu : ‖C t‖ ≤ m*m*m := (h t).trans (by
    gcongr <;> first | exact ha t | exact hb t | exact hc t | exact hm | simp [m])
  have hs : m^2 ≤ (a t)^2+(b t)^2+(c t)^2 := by
    have hm' : m = a t ∨ m = b t ∨ m = c t := by
      rcases max_choice (a t) (max (b t) (c t)) with h|h
      · exact Or.inl h
      · rw [show m = max (b t) (c t) from h]; exact Or.inr (max_choice ..)
    rcases hm' with h|h|h <;> rw [h] <;> nlinarith [sq_nonneg (a t),sq_nonneg (b t),sq_nonneg (c t)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hs hη)
  rcases le_total m η with hl|hl
  · exact hu.trans (by rw [mul_comm η, sq]; gcongr)
  · exact (hf t).trans (by rw [pow_succ, mul_comm η]; gcongr)

namespace Row
variable (R : Row)

theorem select_grid (S : Finset ℤ) (N B : ℕ) [NeZero B] (f g h : ℤ → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (H : η*(∑ t : ZMod B, (l2 (table S N R.s₁ R.e₁ f (grid t))^2 +
      l2 (table S N R.s₂ R.e₂ g (grid t))^2 + l2 (table S N R.s₃ R.e₃ h (grid t))^2)) <
      ∑ t : ZMod B, ‖R.triTable S N f g h (grid t)‖) :
    ∃ t : ZMod B, η^3 < ‖R.triTable S N f g h (grid t)‖ :=
  exists_bin _ _ _ _ (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (fun _ => Real.sqrt_nonneg _) (fun _ => R.norm_triangle_le ..) η hη H

/-- Successive replacements use (4); no independence of slot residues is asserted. -/
theorem replace_bound (A A' : ZMod R.s₁ → ℂ) (B B' : ZMod R.s₂ → ℂ) (C C' : ZMod R.s₃ → ℂ) :
    ‖R.triangle A B C - R.triangle A' B' C'‖ ≤
      l2 (A-A')*l2 B*l2 C + l2 A'*l2 (B-B')*l2 C + l2 A'*l2 B'*l2 (C-C') := by
  have eq : R.triangle A B C - R.triangle A' B' C' =
      R.triangle (A-A') B C + R.triangle A' (B-B') C + R.triangle A' B' (C-C') := by
    unfold triangle; simp_rw [← expect_sub_distrib, ← expect_add_distrib]; apply expect_congr rfl
    intro i _; simp only [Pi.sub_apply]; ring
  rw [eq]
  grw [norm_add_le, norm_add_le, R.norm_triangle_le, R.norm_triangle_le, R.norm_triangle_le]

theorem top_ne_of_tails (A : ZMod R.s₁ → ℂ) (B : ZMod R.s₂ → ℂ) (C : ZMod R.s₃ → ℂ) (τ : ℝ)
    (hn : l2 (A-top R.e₁ A τ)*l2 B*l2 C + l2 A*l2 (B-top R.e₂ B τ)*l2 C +
      l2 A*l2 B*l2 (C-top R.e₃ C τ) < ‖R.triangle A B C‖) :
    R.triangle (top R.e₁ A τ) (top R.e₂ B τ) (top R.e₃ C τ) ≠ 0 := by
  intro hz; have hh := R.replace_bound A (top R.e₁ A τ) B (top R.e₂ B τ) C (top R.e₃ C τ)
  rw [hz,sub_zero] at hh; apply hn.not_ge; apply hh.trans
  gcongr <;> first | exact l2_top_le .. | exact Real.sqrt_nonneg _

end Row
end
end Erdos773.TriCRT
