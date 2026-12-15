import Submission.RouteDef

/-! # From dyadic estimates to logarithmic bands -/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

private lemma block_mass_le {P H : ℝ} (hP : 0 < P) (hH : 0 ≤ H) :
    (∑ p ∈ block P, H / (p:ℝ)) ≤ H * (block P).card / P := by
  calc
    _ ≤ ∑ _p ∈ block P, H / P := by
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_left hH hP (mem_pr.mp hp).2.1.le
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

private lemma pr_mono_right {A B C : ℝ} (h : B ≤ C) : pr A B ⊆ pr A C := by
  intro p hp
  obtain ⟨hp, hA, hB⟩ := mem_pr.mp hp
  exact mem_pr.mpr ⟨hp, hA, hB.trans h⟩

/-- Append the next dyadic block, counting a prime at the cut only on the left. -/
private lemma sum_append_block {A P : ℝ} (hA : 0 < A) (hP : A ≤ P) (w : ℕ → ℝ) :
    (∑ p ∈ pr A (2*P), w p) = (∑ p ∈ pr A P, w p) + ∑ p ∈ block P, w p := by
  have hs : pr A P ⊆ pr A (2*P) := pr_mono_right (by linarith)
  have hd : block P = pr A (2*P) \ pr A P := by
    ext p
    simp only [block, Finset.mem_sdiff, mem_pr]
    constructor
    · rintro ⟨hp, hlt, hle⟩
      exact ⟨⟨hp, hP.trans_lt hlt, hle⟩, fun h ↦ hlt.not_ge h.2.2⟩
    · rintro ⟨⟨hp, hlo, hle⟩, hn⟩
      exact ⟨hp, lt_of_not_ge (fun h ↦ hn ⟨hp, hlo, h⟩), hle⟩
  rw [hd, add_comm, sum_sdiff hs]

/-- Sum the comparisons on the blocks with left endpoints `A, 2*A, ..., 2^n*A`. -/
private lemma dyadic_sum_le {A B : ℝ} {w f : ℕ → ℝ} (hA : 0 < A)
    (hs : ∀ P : ℝ, A ≤ P → P ≤ B → (∑ p ∈ block P, w p) ≤ ∑ p ∈ block P, f p)
    (n : ℕ) (hn : 2^n * A ≤ B) :
    (∑ p ∈ pr A (2^(n+1)*A), w p) ≤ ∑ p ∈ pr A (2^(n+1)*A), f p := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul] at hn
    simpa only [Nat.zero_add, pow_one, block] using hs A le_rfl hn
  | succ n ih =>
    have hstep : 2^n * A ≤ 2^(n+1) * A :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) n.le_succ) hA.le
    have hlow : A ≤ 2^(n+1) * A := le_mul_of_one_le_left hA.le (one_le_pow₀ (by norm_num))
    rw [pow_succ' (2:ℝ) (n+1), mul_assoc, sum_append_block hA hlow w,
      sum_append_block hA hlow f]
    exact add_le_add (ih (hstep.trans hn)) (hs _ hlow hn)

/-- Choose the last block so that its right endpoint lies between `B` and `2*B`. -/
private lemma dyadic_cover {A B C H : ℝ} {f : ℕ → ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (hBC : 2*B ≤ C) (hH : 0 ≤ H) (hf : ∀ p, 0 ≤ f p)
    (hs : ∀ P : ℝ, A ≤ P → P ≤ B → H * (block P).card / P ≤ ∑ p ∈ block P, f p) :
    (∑ p ∈ pr A B, H / (p:ℝ)) ≤ ∑ p ∈ pr A C, f p := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((one_le_div hA).mpr hAB) (by norm_num : (1:ℝ) < 2)
  have hlow := (le_div_iff₀ hA).mp hn
  have hup := (div_lt_iff₀ hA).mp hn'
  have htop : 2^(n+1) * A ≤ C := by
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlow (by norm_num : (0:ℝ) ≤ 2)).trans hBC
  calc
    _ ≤ ∑ p ∈ pr A (2^(n+1)*A), H / (p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (pr_mono_right hup.le) (fun _ _ _ ↦ by positivity)
    _ ≤ ∑ p ∈ pr A (2^(n+1)*A), f p := by
      apply dyadic_sum_le hA _ n hlow
      intro P hP hPB
      exact (block_mass_le (hA.trans_le hP) hH).trans (hs P hP hPB)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (pr_mono_right htop) (fun p _ _ ↦ hf p)

/-- The mass in `(exp (a*t), exp (b*t)]` suffices: for large `t`, even the
last complete dyadic block fits under `exp (c*t)`. -/
theorem bands (hm : PrimeMass) : Bands := by
  intro a b c ha hab hbc
  obtain ⟨δ, hδ, hmass⟩ := hm a b ha hab
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hmass, eventually_ge_atTop (0:ℝ),
    eventually_ge_atTop (log 2 / (c-b))] with t hsum ht hgap
  have hAB : exp (a*t) ≤ exp (b*t) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab.le ht)
  have hBC : 2 * exp (b*t) ≤ exp (c*t) := by
    rw [← log_le_iff_le_exp (by positivity), log_mul (by norm_num) (exp_pos _).ne', log_exp]
    linarith [(div_le_iff₀ (sub_pos.mpr hbc)).mp hgap]
  intro f H hf hH hblock
  calc
    δ * H ≤ (∑ p ∈ pr (exp (a*t)) (exp (b*t)), 1 / (p:ℝ)) * H :=
      mul_le_mul_of_nonneg_right hsum hH
    _ = ∑ p ∈ pr (exp (a*t)) (exp (b*t)), H / (p:ℝ) := by
      simp only [sum_mul, div_mul_eq_mul_div, one_mul]
    _ ≤ _ := by
      apply dyadic_cover (exp_pos _) hAB hBC hH hf
      intro P hlo hhi
      have hP := (exp_pos _).trans_le hlo
      exact hblock P hP ((le_log_iff_exp_le hP).mpr hlo) ((log_le_iff_le_exp hP).mpr hhi)

end E970.Tree
