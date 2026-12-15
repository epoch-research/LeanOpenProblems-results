import Submission.Packets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sampling a trigonometric polynomial at separated points of a finite grid

All samples are taken on an integral grid. A bound on the squared first
differences follows from finite Fourier orthogonality, and a local comparison
with the mean square on a short interval then gives the sampling inequality.
-/

namespace Erdos431
open Finset Real
open scoped ComplexConjugate
noncomputable section

def root (m : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / m)

def trig (U : Finset ℕ) (f : ℕ → ℂ) (m a : ℕ) : ℂ :=
  ∑ u ∈ U, f u * (root m ^ u) ^ a

variable {m k X : ℕ}

private theorem root_form (m u : ℕ) :
    root m ^ u = Complex.exp (Complex.I * ((2 * π * u / m : ℝ) : ℂ)) := by
  unfold root
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem root_eq (hm : 0 < m) (u v : ℕ) :
    root m ^ u * conj (root m ^ v) = 1 ↔ (u : ZMod m) = v := by
  have hn : ‖root m ^ v‖ = 1 := by rw [root_form, Complex.norm_exp_I_mul_ofReal]
  have hc : root m ^ v * conj (root m ^ v) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have hprim : IsPrimitiveRoot (root m) m := Complex.isPrimitiveRoot_exp _ hm.ne'
  conv_lhs => rhs; rw [← hc]
  have hne : conj (root m ^ v) ≠ 0 := right_ne_zero_of_mul (hc ▸ one_ne_zero)
  have hmod (i : ℕ) : root m ^ i = root m ^ (i % m) := by
    conv_lhs => rw [← Nat.mod_add_div i m]
    rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
  rw [mul_left_inj' hne, ZMod.natCast_eq_natCast_iff, hmod u, hmod v]
  exact ⟨hprim.pow_inj (Nat.mod_lt u hm) (Nat.mod_lt v hm), congrArg (root m ^ ·)⟩

private theorem root_ortho (hm : 0 < m) (u v : ℕ) :
    ∑ a ∈ range m, (root m ^ u * conj (root m ^ v)) ^ a = (m : ℂ) * hit u v m := by
  by_cases he : (u : ZMod m) = v
  · rw [(root_eq hm u v).mpr he, hit, if_pos he]; simp
  rw [hit, if_neg he, Complex.ofReal_zero, mul_zero]
  have hn := mt (root_eq hm u v).mp he
  refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hn)
  have hprim : IsPrimitiveRoot (root m) m := Complex.isPrimitiveRoot_exp _ hm.ne'
  rw [mul_geom_sum, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm u m, mul_comm v m,
    pow_mul, pow_mul, hprim.pow_eq_one, one_pow, one_pow, map_one, one_mul, sub_self]

/-- Orthogonality, allowing repeated residues of `U`. -/
theorem trig_sum (hm : 0 < m) (U : Finset ℕ) (f : ℕ → ℂ) :
    ((∑ a ∈ range m, ‖trig U f m a‖^2 : ℝ) : ℂ) =
    (m : ℂ) * ∑ u ∈ U, ∑ v ∈ U, f u * conj (f v) * hit u v m := by
  rw [Complex.ofReal_sum]
  simp only [Complex.sq_norm, ← Complex.mul_conj, trig, map_sum, map_mul, map_pow, mul_sum, sum_mul]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  calc
    _ = f u * conj (f v) * ∑ a ∈ range m, (root m ^ u * conj (root m ^ v)) ^ a := by
      rw [mul_sum]
      exact sum_congr rfl fun a _ ↦ by rw [mul_pow, map_pow]; ring
    _ = _ := by rw [root_ortho hm]; ring

theorem trig_parseval (hm : 0 < m) (U : Finset ℕ) (f : ℕ → ℂ)
    (hU : ∀ u ∈ U, u < m) :
    ∑ a ∈ range m, ‖trig U f m a‖^2 = m * ∑ u ∈ U, ‖f u‖^2 := by
  apply Complex.ofReal_injective
  rw [trig_sum hm, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun u hu ↦ ?_
  have h (v : ℕ) (hv : v ∈ U) : hit u v m = if v = u then 1 else 0 := by
    unfold hit
    have he : (u : ZMod m) = v ↔ v = u := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (hU u hu),
        Nat.mod_eq_of_lt (hU v hv), eq_comm]
    simp only [he]
  rw [sum_congr rfl (fun v hv ↦ congrArg (fun z : ℝ ↦ f u * conj (f v) * z) (h v hv))]
  simp [apply_ite Complex.ofReal, hu, Complex.sq_norm, Complex.mul_conj]

private theorem trig_diff (U : Finset ℕ) (f : ℕ → ℂ) (m a : ℕ) :
    trig U f m (a+1) - trig U f m a =
      trig U (fun u ↦ f u * (root m ^ u - 1)) m a := by
  unfold trig
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun u _ ↦ by rw [pow_succ]; ring

theorem trig_diff_sum (hm : 0 < m) (hXm : X < m) (U : Finset ℕ) (f : ℕ → ℂ)
    (hU : ∀ u ∈ U, u ≤ X) :
    ∑ a ∈ range m, ‖trig U f m (a+1) - trig U f m a‖^2 ≤
      m * ((2 * π * X / m)^2 * ∑ u ∈ U, ‖f u‖^2) := by
  simp_rw [trig_diff]
  rw [trig_parseval hm _ _ fun u hu ↦ (hU u hu).trans_lt hXm]
  conv_rhs => rhs; rw [mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine sum_le_sum fun u hu ↦ ?_
  have h : ‖root m ^ u - 1‖ ≤ 2 * π * X / m := by
    rw [root_form]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hU u hu
  rw [norm_mul, mul_pow, mul_comm]
  gcongr

private theorem block_point (F : ℕ → ℂ) (j t K : ℕ) (ht : t < K) :
    ‖F j‖^2 ≤ 2 * ‖F (j+t)‖^2 + 2 * K * ∑ a ∈ range K, ‖F (j+a+1) - F (j+a)‖^2 := by
  let G (a : ℕ) := F (j+a+1) - F (j+a)
  have he : F (j+t) - F j = ∑ a ∈ range t, G a := by
    simpa [G, Nat.add_assoc] using (sum_range_sub (fun a ↦ F (j+a)) t).symm
  have h₁ : ‖F j‖ ≤ ‖F (j+t)‖ + ∑ a ∈ range t, ‖G a‖ := by
    refine (norm_le_norm_add_norm_sub (F (j+t)) (F j)).trans ?_
    rw [he]
    exact add_le_add le_rfl (norm_sum_le _ _)
  have h₂ : (∑ a ∈ range t, ‖G a‖)^2 ≤ t * ∑ a ∈ range t, ‖G a‖^2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_range] using
      sum_mul_sq_le_sq_mul_sq (range t) (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖G a‖)
  have h₃ : (t : ℝ) * ∑ a ∈ range t, ‖G a‖^2 ≤ K * ∑ a ∈ range K, ‖G a‖^2 := by
    have h : (t : ℝ) ≤ K := Nat.cast_le.mpr ht.le
    exact mul_le_mul h (sum_le_sum_of_subset_of_nonneg (range_mono ht.le) (fun _ _ _ ↦ sq_nonneg _))
      (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  change _ ≤ _ + 2 * K * ∑ a ∈ range K, ‖G a‖^2
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2, h₂, h₃,
    sq_nonneg (‖F (j+t)‖ - ∑ a ∈ range t, ‖G a‖)]

private theorem block_sum (F : ℕ → ℂ) (j K : ℕ) :
    (K : ℝ) * ‖F j‖^2 ≤ ∑ a ∈ range K,
      (2 * ‖F (j+a)‖^2 + 2 * (K:ℝ)^2 * ‖F (j+a+1) - F (j+a)‖^2) := by
  have h := sum_le_sum (s := range K) fun t ht ↦ block_point F j t K (mem_range.mp ht)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h ⊢
  linarith only [h]

/-- The right endpoints are excluded, so blocks at the exact spacing `K` are allowed. -/
structure Spaced (S : Finset ℕ) (M K : ℕ) : Prop where
  ends : ∀ j ∈ S, j + K ≤ M
  sep : ∀ i ∈ S, ∀ j ∈ S, i < j → i + K ≤ j

private theorem blocks_le {S : Finset ℕ} (h : Spaced S m k) (g : ℕ → ℝ)
    (hg : ∀ j, 0 ≤ g j) : ∑ j ∈ S, ∑ a ∈ range k, g (j+a) ≤ ∑ x ∈ range m, g x := by
  let t := S ×ˢ range k
  let add (v : ℕ × ℕ) := v.1 + v.2
  have hinj : Set.InjOn add (t : Set (ℕ × ℕ)) := by
    rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
    obtain ⟨hi,ha⟩ := mem_product.mp hi
    obtain ⟨hj,hb⟩ := mem_product.mp hj
    simp only [add] at he
    simp only [mem_range] at ha hb
    rcases lt_trichotomy i j with h'|h'|h'
    · have := h.sep i hi j hj h'; omega
    · have : a = b := by omega
      rw [h', this]
    · have := h.sep j hj i hi h'; omega
  have hsub : t.image add ⊆ range m := by
    intro x hx
    obtain ⟨⟨i,a⟩,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,ha⟩ := mem_product.mp hv
    exact mem_range.mpr ((Nat.add_lt_add_left (mem_range.mp ha) i).trans_le (h.ends _ hi))
  have hh := sum_le_sum_of_subset_of_nonneg (f := g) hsub (fun x _ _ ↦ hg x)
  rw [sum_image hinj, sum_product] at hh
  exact hh

/-- The finite grid sampling inequality. -/
theorem trig_sampling {S : Finset ℕ} (hm : 0 < m) (hk : 0 < k) (hX : X < m)
    (hsize : k * X ≤ m) (hS : Spaced S m k) (U : Finset ℕ) (f : ℕ → ℂ)
    (hU : ∀ u ∈ U, u ≤ X) :
    (k : ℝ) * ∑ j ∈ S, ‖trig U f m j‖^2 ≤
      (2 + 8 * π^2) * m * ∑ u ∈ U, ‖f u‖^2 := by
  let F := trig U f m
  let g (j : ℕ) := 2 * ‖F j‖^2 + 2 * (k : ℝ)^2 * ‖F (j+1) - F j‖^2
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ S, ∑ a ∈ range k, g (j+a) := sum_le_sum fun j _ ↦ block_sum F j k
    _ ≤ ∑ j ∈ range m, g j := blocks_le hS g (fun _ ↦ by unfold g; positivity)
    _ = 2 * ∑ j ∈ range m, ‖F j‖^2 +
        2 * (k : ℝ)^2 * ∑ j ∈ range m, ‖F (j+1)-F j‖^2 := by
      simp [g, sum_add_distrib, mul_sum]
    _ ≤ _ := by
      unfold F
      rw [trig_parseval hm U f (fun u hu ↦ (hU u hu).trans_lt hX)]
      have hl : (k : ℝ) * (2 * π * X / m) ≤ 2 * π := by
        calc
          _ = 2 * π * ((k : ℝ) * X / m) := by ring
          _ ≤ _ := mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).mpr (by exact_mod_cast hsize))
      have hl' : ((k : ℝ) * (2 * π * X / m))^2 ≤ (2 * π)^2 :=
        pow_le_pow_left₀ (by positivity) hl 2
      have hf : 0 ≤ (m : ℝ) * ∑ u ∈ U, ‖f u‖^2 := by positivity
      linarith only [mul_le_mul_of_nonneg_right hl' hf,
        mul_le_mul_of_nonneg_left (trig_diff_sum hm hX U f hU) (sq_nonneg (k : ℝ))]

end
end Erdos431
