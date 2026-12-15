import Submission.PSData

/-! # Aggregating the projected representatives of a packet family -/
noncomputable section
namespace E773.GM
open Filter Finset

/-- The normalized lattice box has mass at most `41²`. -/
theorem lattice_cs {n : ℕ} (hn : 0 < n) (V : Field2) :
    ‖lattice n V‖^2 ≤ 1681 * (inn n V V).re := by
  have hc : ((n:ℝ)^2)⁻¹ * (box (20*n)).card ≤ 1681 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    have hb : (box (20*n)).card ≤ n^2 * 1681 := by
      rw [card_box, show n^2 * 1681 = (41*n)^2 by ring]
      exact Nat.pow_le_pow_left (by omega) 2
    exact_mod_cast hb
  have hi : inn n V V = ((((n:ℝ)^2)⁻¹ * ∑ a ∈ box (20*n), ‖V a‖^2 : ℝ) : ℂ) := by
    simp only [inn, lattice, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
      Complex.ofReal_sum]
  have hs : ‖∑ a ∈ box (20*n), V a‖^2 ≤
      ((box (20*n)).card:ℝ) * ∑ a ∈ box (20*n), ‖V a‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  rw [hi, Complex.ofReal_re, lattice, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
  rw [sq ((n:ℝ)^2)⁻¹, mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

section
variable (n : ℕ) (s : Finset Index) (b : Index → ℂ) (F : Index → Field2)

private theorem lattice_expand :
    lattice n (∑ j ∈ s, b j • F j) = ∑ j ∈ s, b j * lattice n (F j) := by
  simp only [lattice, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun j _ => by rw [← mul_sum, mul_left_comm]

/-- Expand a pairing on the lattice; its second argument is conjugate linear. -/
private theorem cross_expand (L T : ZZ → ZZ) :
    lattice n (fun a => (∑ j ∈ s, b j • F j) (L a) * star ((∑ k ∈ s, b k • F k) (T a))) =
      ∑ j ∈ s, b j * ∑ k ∈ s, star (b k) *
        lattice n (fun a => F j (L a) * star (F k (T a))) := by
  simp_rw [← lattice_expand]
  refine congrArg (lattice n) ?_
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul, sum_mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ac_rfl

private theorem inn_expand :
    inn n (∑ j ∈ s, b j • F j) (∑ k ∈ s, b k • F k) =
      ∑ j ∈ s, b j * ∑ k ∈ s, star (b k) * inn n (F j) (F k) :=
  cross_expand n s b F id id

private theorem bil_expand (r : ℕ) (W : ZZ → ℝ) :
    bil r n W (∑ j ∈ s, b j • F j) (∑ k ∈ s, b k • F k) =
      ∑ j ∈ s, b j * ∑ k ∈ s, star (b k) * bil r n W (F j) (F k) := by
  simp only [bil, cross_expand, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun p _ => by ac_rfl

end

/-- Sum the representatives with the original coefficients. The two errors
are controlled by the mild total variation, applied twice for the form. -/
theorem gramApprox [Scale] {W : Weights} (hg : GramFamily W) : GramApprox W := by
  intro P hP
  obtain ⟨S,X,b,hX,hb,hP⟩ := hP
  obtain ⟨V,hm,hgV⟩ := hg S X hX
  refine ⟨fun i => ∑ j ∈ S i, b i j • V i j, ?_, ?_⟩
  · refine (Close.of_ev (hP.mono fun i hi => congrArg (lattice (N i)) hi)).trans ?_
    simp only [lattice_expand]
    exact Close.weighted S b hb hm
  · refine (Close.of_ev (hP.mono fun i hi =>
      congrArg (fun u => bil (R i) (N i) (W i) u u) hi)).trans ?_
    simp only [bil_expand, inn_expand]
    apply Close.weighted S b hb
    intro j hj
    refine Close.weighted S (fun i k => star (b i k)) ?_ (fun k hk => hgV j k hj hk)
    simpa only [norm_star] using hb

end E773.GM
