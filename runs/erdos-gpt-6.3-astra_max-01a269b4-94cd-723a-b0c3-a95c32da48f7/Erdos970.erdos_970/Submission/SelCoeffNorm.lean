import Submission.SelCoeffLin

/-!
# Size control and choice of normalization

For a divisor-closed family the Selberg coefficients at the linear stage are
bounded by the mass. This need not hold on a general family `T`. We will work on
its divisor closure `S` instead: the support condition survives this enlargement.
We normalize the linear weights to take value `M = mass T` at `1`, then interpolate
with the trivial weights to prescribe the formal mean of their square exactly.
-/

set_option autoImplicit false
noncomputable section
namespace E970.SelCoeff
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {S : Finset ℕ}

/-- Bound the unsigned coefficient at `i` by distributing `i = ∑ k | i, φ(k)`.
For `k ∣ i ∣ r`, the contribution is `φ(k) / φ(r) = 1 / φ(r/k)` and the
index `r/k` recovers `r` as `lcm i (r/k)`, so there is no double counting. -/
private lemma unsigned_le (hS : Family S) (i : ℕ) :
    (i : ℝ) * (∑ r ∈ S with i ∣ r, 1 / (r.totient : ℝ)) ≤ mass S := by
  let A := i.divisors ×ˢ S.filter (i ∣ ·)
  let f : ℕ × ℕ → ℕ := fun a ↦ a.2 / a.1
  have hf (a : ℕ × ℕ) (ha : a ∈ A) :
      f a ∈ S ∧ a.1 * f a = a.2 ∧ Nat.lcm i (f a) = a.2 ∧
      a.2.totient = a.1.totient * (f a).totient := by
    obtain ⟨hk, hr⟩ := mem_product.mp ha
    obtain ⟨hr, hir⟩ := mem_filter.mp hr
    have hki := Nat.dvd_of_mem_divisors hk
    have hkr := hki.trans hir
    have he : a.1 * f a = a.2 := Nat.mul_div_cancel' hkr
    have hd : f a ∣ a.2 := Nat.div_dvd_of_dvd hkr
    have hc : a.1.Coprime (f a) := Nat.coprime_of_squarefree_mul (by rw [he]; exact hS.sf _ hr)
    refine ⟨hS.down hr hd, he, Nat.dvd_antisymm (Nat.lcm_dvd hir hd) ?_,
      (congrArg Nat.totient he.symm).trans (Nat.totient_mul hc)⟩
    have h := hc.mul_dvd_of_dvd_of_dvd (hki.trans (Nat.dvd_lcm_left i (f a)))
      (Nat.dvd_lcm_right i (f a))
    rwa [he] at h
  have inj : Set.InjOn f (A : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    obtain ⟨_, hea, hla, _⟩ := hf a ha
    obtain ⟨hfb, heb, hlb, _⟩ := hf b hb
    have hr : a.2 = b.2 := by rw [← hla, hab, hlb]
    refine Prod.ext (Nat.eq_of_mul_eq_mul_right
      (Nat.pos_of_ne_zero (hS.sf _ hfb).ne_zero) ?_) hr
    rw [← hab, hea, hab, heb, hr]
  have hsub : A.image f ⊆ S := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hr
    exact (hf a ha).1
  calc
    _ = ∑ a ∈ A, (a.1.totient : ℝ) * (1 / a.2.totient) := by
      have hphi : (∑ k ∈ i.divisors, (k.totient : ℝ)) = i := by
        exact_mod_cast Nat.sum_totient i
      rw [← hphi, sum_mul_sum, sum_product]
    _ = ∑ r ∈ A.image f, 1 / (r.totient : ℝ) := by
      rw [sum_image inj]
      refine sum_congr rfl fun a ha ↦ ?_
      have hk : (a.1.totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors (mem_product.mp ha).1)).ne'
      rw [(hf a ha).2.2.2, Nat.cast_mul]
      field_simp
    _ ≤ mass S := sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

theorem abs_lin_le (hS : Family S) {i : ℕ} (hi : i ∈ S) : |lin S i| ≤ mass S := by
  rw [lin, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← Int.cast_abs,
    abs_moebius_eq_one_of_squarefree (hS.sf i hi), Int.cast_one, one_mul,
    abs_of_nonneg (sum_nonneg (fun _ _ ↦ by positivity))]
  exact unsigned_le hS i

private lemma quad_scale (S : Finset ℕ) (c : ℝ) (u : ℕ → ℝ) :
    quad S (fun i ↦ c * u i) = c ^ 2 * quad S u := by
  simp only [quad, mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  ring

private def trivialWeight (M : ℝ) (i : ℕ) : ℝ := if i = 1 then M else 0

private lemma quad_trivial (h1 : 1 ∈ S) (M : ℝ) : quad S (trivialWeight M) = M ^ 2 := by
  rw [quad, sum_eq_single_of_mem 1 h1, sum_eq_single_of_mem 1 h1]
  · simp [trivialWeight, sq]
  · intro j _ hj
    simp [trivialWeight, hj]
  · intro i _ hi
    simp [trivialWeight, hi]

/-- Interpolation preserves the linear coefficient at one and the uniform bound.
The two endpoint means are `M² / mass S` and `M²`, on either side of `M`. -/
theorem exists_normalized (hS : Family S) {M : ℝ} (hM : 1 ≤ M) (hMS : M ≤ mass S) :
    ∃ u : ℕ → ℝ, u 1 = M ∧ (∀ i ∈ S, |u i| ≤ M) ∧ quad S u = M := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hS0 : 0 < mass S := zero_lt_one.trans_le (hM.trans hMS)
  let c := M / mass S
  have hc : 0 ≤ c := div_nonneg hM0 hS0.le
  have hcM : c * mass S = M := div_mul_cancel₀ _ hS0.ne'
  let u : ℝ → ℕ → ℝ := fun t i ↦ (1 - t) * (c * lin S i) + t * trivialWeight M i
  have hcont : Continuous (fun t ↦ quad S (u t)) := by
    unfold quad
    dsimp only [u]
    fun_prop
  have h0 : quad S (u 0) ≤ M := by
    have hu : u 0 = fun i ↦ c * lin S i := by ext; simp [u]
    rw [hu, quad_scale, quad_lin hS, sq, mul_assoc, hcM]
    exact mul_le_of_le_one_left hM0 ((div_le_one hS0).mpr hMS)
  have h1 : M ≤ quad S (u 1) := by
    have hu : u 1 = trivialWeight M := by ext; simp [u]
    rw [hu, quad_trivial hS.one, sq]
    exact le_mul_of_one_le_left hM0 hM
  obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hcont.continuousOn (show M ∈ Set.Icc (quad S (u 0)) (quad S (u 1)) from ⟨h0, h1⟩)
  refine ⟨u t, ?_, ?_, ht⟩
  · simp only [u, lin_one, hcM, trivialWeight, if_true]
    ring
  intro i hi
  have htr : |trivialWeight M i| ≤ M := by
    by_cases h : i = 1 <;> simp [trivialWeight, h, hM0, abs_of_nonneg hM0]
  have hlin : |c * lin S i| ≤ M := by
    rw [abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (abs_lin_le hS hi) hc).trans_eq hcM
  calc
    |u t i| ≤ |(1 - t) * (c * lin S i)| + |t * trivialWeight M i| := abs_add_le _ _
    _ ≤ (1 - t) * M + t * M := by
      rw [abs_mul, abs_mul t, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      exact add_le_add (mul_le_mul_of_nonneg_left hlin (sub_nonneg.mpr ht1))
        (mul_le_mul_of_nonneg_left htr ht0)
    _ = M := by ring

end E970.SelCoeff
