import Mathlib

/-! # Shift averaging on the full lattice

A finite Fourier expansion of a long window is taken **before** translating in a kernel
of the fourth linear form.  All correlations below are on the original additive group,
not a cyclic enlargement. The partner in the kernel may vary freely between its cosets.
-/

noncomputable section
namespace Erdos773.FrameWindow
open Finset ComplexConjugate
variable {G : Type*} [AddCommGroup G]

/-- Unnormalized twisted four-test, with the three moving factors grouped into `F`. -/
def twisted (χ : AddChar G ℂ) (g F : G → ℂ) : ℂ := ∑' v, χ v * g v * F v

/-- Full unwrapped correlation of the moving factors. -/
def corr (F : G → ℂ) (s : G) (h : ℤ) : ℂ := ∑' v, F (v + h • s) * conj (F v)

private def packet (A : Finset ℤ) (χ : AddChar G ℂ) (F : G → ℂ) (s : G) (v : G) :=
  ∑ a ∈ A, χ (a • s) * F (v + a • s)

private lemma shift_test (A : Finset ℤ) (V : Finset G) (s : G) (χ : AddChar G ℂ) (g F : G → ℂ)
    (hg : ∀ a ∈ A, ∀ v, g (v + a • s) = g v)
    (hs : ∀ a ∈ A, ∀ v ∉ V, F (v + a • s) = 0) :
    (A.card : ℂ) * twisted χ g F = ∑ v ∈ V, (χ v * g v) * packet A χ F s v := by
  classical
  have h (a) (ha : a ∈ A) : twisted χ g F =
      ∑ v ∈ V, χ v * g v * (χ (a • s) * F (v + a • s)) := by
    unfold twisted
    rw [← (Equiv.addRight (a • s)).tsum_eq (fun v ↦ χ v * g v * F v)]
    change (∑' v : G, χ (v+a•s) * g (v+a•s) * F (v+a•s)) = _
    rw [tsum_eq_sum (s := V) (fun x hx ↦ by simp [hs a ha x hx])]
    exact sum_congr rfl fun v _ ↦ by rw [χ.map_add_eq_mul, hg a ha]; ring
  calc
    _ = ∑ _a ∈ A, twisted χ g F := by simp
    _ = ∑ a ∈ A, ∑ v ∈ V, χ v * g v * (χ (a • s) * F (v + a • s)) := sum_congr rfl h
    _ = _ := by rw [sum_comm]; simp only [packet,mul_sum]

private lemma packet_energy (A : Finset ℤ) (V : Finset G) (s : G) (χ : AddChar G ℂ) (F : G → ℂ)
    (hs : ∀ a ∈ A, ∀ v ∉ V, F (v + a • s) = 0) :
    ((∑ v ∈ V, ‖packet A χ F s v‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A, ∑ b ∈ A, (χ (a • s) * conj (χ (b • s))) * corr F s (a-b) := by
  classical
  have pair (a b : ℤ) (ha : a ∈ A) : (∑ v ∈ V, F (v+a•s) * conj (F (v+b•s))) = corr F s (a-b) := by
    unfold corr
    rw [← (Equiv.addRight (b • s)).tsum_eq (fun v ↦ F (v+(a-b)•s) * conj (F v))]
    change _ = ∑' v : G, F (v + b • s + (a-b) • s) * conj (F (v+b•s))
    have eqv (v : G) : v+b•s+(a-b)•s=v+a•s := by rw [sub_zsmul]; abel
    simp_rw [eqv]
    exact (tsum_eq_sum fun v hv ↦ by rw [hs a ha v hv,zero_mul]).symm
  simp only [Complex.ofReal_sum,Complex.sq_norm, ← Complex.mul_conj,packet,map_sum,sum_mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro a ha
  rw [sum_comm]; apply sum_congr rfl; intro b _
  rw [← pair a b ha, mul_sum]
  exact sum_congr rfl fun v _ ↦ by simp only [map_mul]; ring

/-- Finite-shift Cauchy: the factor `#V` is a *single* bounding volume for all shifted
supports. There are no losses depending on the direction `s`, or on the selected twist. -/
theorem shift_bound (A : Finset ℤ) (V : Finset G) (s : G) (χ : AddChar G ℂ) (g F : G → ℂ)
    (hχ : ∀ v, ‖χ v‖ = 1) (hbound : ∀ v ∈ V, ‖g v‖ ≤ 1)
    (hg : ∀ a ∈ A, ∀ v, g (v + a • s) = g v)
    (hs : ∀ a ∈ A, ∀ v ∉ V, F (v + a • s) = 0) :
    (A.card : ℝ)^2 * ‖twisted χ g F‖^2 ≤
      (V.card : ℝ) * ∑ a ∈ A, ∑ b ∈ A, ‖corr F s (a-b)‖ := by
  classical
  have hk : (A.card:ℝ) * ‖twisted χ g F‖ ≤ ∑ v ∈ V, ‖packet A χ F s v‖ := by
    calc
      _ = ‖(A.card : ℂ) * twisted χ g F‖ := by simp
      _ ≤ _ := by
        rw [shift_test A V s χ g F hg hs]
        refine (norm_sum_le ..).trans (sum_le_sum fun v hv ↦ ?_)
        simp only [norm_mul, hχ,one_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hbound v hv)
  have he : (∑ v ∈ V, ‖packet A χ F s v‖^2) ≤ ∑ a ∈ A, ∑ b ∈ A, ‖corr F s (a-b)‖ := by
    calc
      _ = ‖((∑ v ∈ V, ‖packet A χ F s v‖^2 : ℝ) : ℂ)‖ := by rw [Complex.norm_real,Real.norm_of_nonneg]; positivity
      _ ≤ _ := by
        rw [packet_energy A V s χ F hs]
        refine (norm_sum_le ..).trans (sum_le_sum fun a _ ↦ (norm_sum_le ..).trans ?_)
        simp [hχ]
  calc
    _ = ((A.card:ℝ) * ‖twisted χ g F‖)^2 := (mul_pow ..).symm
    _ ≤ (∑ v ∈ V, ‖packet A χ F s v‖)^2 := by gcongr
    _ ≤ _ := sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

/-- The consecutive shift set and a symmetric range for all its differences. -/
def shifts (H : ℕ) : Finset ℤ := Ico 0 (H:ℤ)
def lags (H : ℕ) : Finset ℤ := Icc (-(H:ℤ)) H
@[simp] theorem card_shifts (H : ℕ) : (shifts H).card = H := by simp [shifts,Int.card_Ico]
@[simp] theorem zero_mem_lags (H : ℕ) : (0:ℤ) ∈ lags H := by simp [lags]

def reps (H : ℕ) (h : ℤ) := ((shifts H) ×ˢ (shifts H)).filter (fun x ↦ x.1 - x.2 = h)
/-- The (uncentered, then differenced) triangular lag law. `H=0` gives the zero measure. -/
def lagWeight (H : ℕ) (h : ℤ) : ℝ := (reps H h).card / (H:ℝ)^2

theorem lagWeight_nonneg (H h) : 0 ≤ lagWeight H h := by unfold lagWeight; positivity

theorem card_reps_le (H h) : (reps H h).card ≤ H := by
  apply (show (reps H h).card ≤ (shifts H).card → _ from fun h ↦ h.trans_eq (card_shifts H))
  apply card_le_card_of_injOn Prod.fst
  · intro x hx; exact (mem_product.mp (mem_filter.mp hx).1).1
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' hfst; change a=c at hfst
    have h₁ : a-b=_ := (mem_filter.mp h).2
    have h₂ : c-d=_ := (mem_filter.mp h').2
    exact Prod.ext hfst (by omega)

theorem lagWeight_le {H : ℕ} (hH : 0 < H) (h : ℤ) : lagWeight H h ≤ 1/(H:ℝ) := by
  have ht : (0:ℝ)<H := Nat.cast_pos.mpr hH
  have hu : ((reps H h).card:ℝ) ≤ H := by exact_mod_cast card_reps_le H h
  unfold lagWeight; field_simp; nlinarith

/-- Regrouping the two shifts; `f` is arbitrary, including complex-absolute inputs. -/
theorem lagWeight_push (H : ℕ) (f : ℤ → ℝ) :
    ∑ h ∈ lags H, lagWeight H h * f h =
      (∑ a ∈ shifts H, ∑ b ∈ shifts H, f (a-b)) / (H:ℝ)^2 := by
  classical
  have hmap : ∀ x ∈ (shifts H ×ˢ shifts H), x.1 - x.2 ∈ lags H := by
    rintro ⟨a,b⟩ h; simp only [shifts,mem_product,mem_Ico,lags,mem_Icc] at *; omega
  have hr (k : ℤ) : (reps H k).card * f k = ∑ x ∈ reps H k, f (x.1-x.2) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx ↦ congrArg f (mem_filter.mp hx).2.symm
  unfold lagWeight
  calc
    _ = (∑ h ∈ lags H, (reps H h).card * f h) / (H:ℝ)^2 := by rw [sum_div]; apply sum_congr rfl; intros; ring
    _ = _ := by simp_rw [hr]; unfold reps; rw [sum_fiberwise_of_maps_to hmap, sum_product]

theorem lagWeight_total {H : ℕ} (hH : 0 < H) : (∑ h ∈ lags H, lagWeight H h) = 1 := by
  simpa [sq, hH.ne'] using lagWeight_push H (fun _ ↦ 1)

/-- A finite Fourier mixture costs its actual coefficient variation, **not** its number
of frequencies. No sign restriction and no cyclic evaluation of the correlations. -/
theorem mixture_bound {ι : Type*} (I : Finset ι) (V : Finset G) {H : ℕ} (hH : 0 < H)
    (s : G) (c : ι → ℂ) (χ : ι → AddChar G ℂ) (g F : G → ℂ) {k J : ℝ} (hk : 0 ≤ k)
    (hc : ∑ j ∈ I, ‖c j‖ ≤ J) (hχ : ∀ j ∈ I, ∀ v, ‖χ j v‖ = 1)
    (hbound : ∀ v ∈ V, ‖g v‖ ≤ 1) (hg : ∀ a ∈ shifts H, ∀ v, g (v + a • s) = g v)
    (hs : ∀ a ∈ shifts H, ∀ v ∉ V, F (v + a • s) = 0) :
    ‖∑ j ∈ I, c j * ((k:ℂ) * twisted (χ j) g F)‖^2 ≤
      J^2 * (k * V.card) * ∑ h ∈ lags H, lagWeight H h * ‖(k:ℂ) * corr F s h‖ := by
  classical
  have hh : (0:ℝ)<H := Nat.cast_pos.mpr hH
  let Z := ∑ h ∈ lags H, lagWeight H h * ‖(k:ℂ) * corr F s h‖
  have hZ : 0 ≤ Z := sum_nonneg fun h _ ↦ mul_nonneg (lagWeight_nonneg _ _) (norm_nonneg _)
  let U := k * V.card * Z
  have hU : 0 ≤ U := by unfold U; positivity
  have hJ : 0 ≤ J := (sum_nonneg fun j _ ↦ norm_nonneg _).trans hc
  have hsin (j) (hj : j ∈ I) : ‖(k:ℂ) * twisted (χ j) g F‖ ≤ Real.sqrt U := by
    apply Real.le_sqrt_of_sq_le
    unfold U Z
    rw [lagWeight_push]; simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hk]
    simp_rw [← mul_sum]; rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hh)]
    have h := shift_bound (shifts H) V s (χ j) g F (hχ j hj) hbound hg hs
    rw [card_shifts] at h
    simpa only [mul_pow] using (show (k * ‖twisted (χ j) g F‖)^2 * (H:ℝ)^2 ≤ k * V.card *
      (k * ∑ a ∈ shifts H, ∑ b ∈ shifts H, ‖corr F s (a-b)‖) from by
        linear_combination (norm := ring_nf) k^2 * h
        norm_num)
  calc
    _ ≤ (J*Real.sqrt U)^2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hJ (Real.sqrt_nonneg _))).mpr
      refine (norm_sum_le ..).trans ?_
      calc
        _ ≤ ∑ j ∈ I, ‖c j‖ * Real.sqrt U := sum_le_sum fun j hj ↦ by rw [norm_mul]; gcongr; exact hsin j hj
        _ ≤ _ := by rw [← sum_mul]; gcongr
    _ = _ := by rw [mul_pow,Real.sq_sqrt hU]; change J^2 * (k * V.card * Z) = _; ring

end Erdos773.FrameWindow
