import Submission.HNWork.GaussianDual

/-! # Exact fine-chart tracking

`Kills m` means vanishing on the Gaussian lattice with denominator `den^m`. A small
physical displacement can align two initial charts exactly on this lattice. The same
displacement is rotated (not amplified) over time. To propagate lattice agreement we
only need to rule out a nonzero *coarse* fifth-torsion difference at the next step.
-/
noncomputable section
open Set Filter Function
namespace HNWork.GD.PathCover
open HNWork.Dual HNWork.GaussianTower
local notation "G" => GaussianInt
local notation "E" => GaussianInt.toComplex

def gauss : G →+* B := GaussianInt.toComplex.codRestrict B (embed_mem_away _)
def gi : G := ⟨0,1⟩
@[simp] lemma coe_gauss (a : G) : (gauss a : ℂ) = E a := rfl
@[simp] lemma gauss_gi : gauss gi = unitI := by
  apply Subtype.ext; simp [gi, GaussianInt.toComplex_def, unitI]

def fineUnit (m : ℕ) : B := ⟨(E den ^ m)⁻¹, by
  rw [← inv_pow]; exact B.pow_mem (B0_le_B (inv_mem_away_of_dvd den_ne_zero dvd_rfl)) _⟩
@[simp] lemma coe_fineUnit (m : ℕ) : (fineUnit m : ℂ) = (E den ^ m)⁻¹ := rfl

def Kills (m : ℕ) (z : Y) := ∀ a : G, hom z (gauss a * fineUnit m) = 0

theorem common_denominator (F : Finset B0) : ∃ m : ℕ, ∀ b ∈ F, ∃ a : G,
    incl b = gauss a * fineUnit m := by
  apply Eventually.exists (f := atTop)
  apply (eventually_all_finset F).mpr
  intro b _
  obtain ⟨k,a,ha⟩ := b.property
  filter_upwards [eventually_ge_atTop k] with m hm
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨a*den^t, Subtype.ext ?_⟩
  change (b : ℂ) = E (a*den^t) * (E den ^ (k+t))⁻¹
  rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ den_ne_zero), pow_add, ← mul_assoc, ha, map_mul, map_pow]

private lemma gauss_mul (a : G) (b : B) : gauss a * b = a.re • b + a.im • (unitI * b) := by
  apply Subtype.ext
  simp [zsmul_eq_mul, unitI, GaussianInt.toComplex_def]; ring

lemma eval_gauss_of_pair {z : Y} {b : B} (h : z.val b = 0) (hi : z.val (unitI*b) = 0)
    (a : G) : hom z (gauss a * b) = 0 := by
  rw [gauss_mul, map_add, map_zsmul, map_zsmul, hom_apply, hom_apply, h, hi]; simp

theorem Kills.gaussian {m : ℕ} {z : Y} (h : Kills m z) (a : G) : hom z (gauss a) = 0 := by
  convert h (a*den^m) using 2
  apply Subtype.ext
  simp [mul_assoc, pow_ne_zero m den_ne_zero]

lemma chart_sub (j : ℕ) (x y : Y) : chart j (x-y) = chart j x - chart j y := rfl
@[simp] lemma chart_zero_char (j : ℕ) : chart j 0 = 0 := rfl

theorem Kills.chart_zero {m : ℕ} {z : Y} (h : Kills m z) : chart 0 z = 0 := by
  have h1 := h.gaussian 1
  have hI := h.gaussian gi
  simpa [chart, Prod.ext_iff] using And.intro h1 hI

private lemma fifth_small {u : T} (h5 : (5 : ℕ) • u = 0) (hu : ‖u‖ < 1/5) : u = 0 := by
  by_contra hn
  have hd := Nat.le_of_dvd (by decide : 0 < 5) (addOrderOf_dvd_of_nsmul_eq_zero h5)
  have h := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder
    (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨5,by decide,h5⟩) hn
  rw [nsmul_eq_mul] at h
  have hd' : (addOrderOf u : ℝ) ≤ 5 := by exact_mod_cast hd
  linarith [mul_le_mul_of_nonneg_right hd' (norm_nonneg u)]

private lemma five_v : (5 : B) * unitV = gauss (piG^2) := by
  apply Subtype.ext
  change (5 : ℂ)*v = E (piG^2)
  have h : π₅ * κ = 5 := by rw [← map_mul, pi_mul_kappa, map_ofNat]
  rw [← h, v, map_pow, mul_assoc, mul_comm κ, div_mul_cancel₀ _ kappa_ne_zero, pow_two]

/-- Bézout for `κ,den^m` lets the *coarse* test resolve the fine branch. -/
theorem Kills.step {m : ℕ} {z : Y} (h : Kills m z) (small : ‖chart 1 z‖ < 1/5) : Kills m (V z) := by
  have fifth (a : G) : (5 : ℕ) • (hom z (gauss a * unitV)) = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_left_comm, five_v, ← map_mul]; exact h.gaussian _
  have h1 := fifth (1 : G)
  have hI := fifth gi
  simp only [map_one,one_mul,gauss_gi,hom_apply] at h1 hI
  have sm := (max_lt_iff.mp (show max ‖z.val unitV‖ ‖z.val (unitI*unitV)‖ < 1/5 by
    simpa [Prod.norm_def,chart] using small))
  have hz := eval_gauss_of_pair (fifth_small h1 sm.1) (fifth_small hI sm.2)
  obtain ⟨u,t,ht⟩ := (coprime_kappa_den.pow_right (n := m)).symm
  intro a
  change hom z (unitV * (gauss a * fineUnit m)) = 0
  have e : unitV * (gauss a * fineUnit m) = gauss (a*u) * unitV + gauss (a*t*piG) * fineUnit m := by
    apply Subtype.ext
    have H := congrArg E ht
    simp only [map_add,map_mul,map_pow,map_one] at H
    change v*(E a*(E den^m)⁻¹) = E (a*u)*v + E (a*t*piG)*(E den^m)⁻¹
    simp only [map_mul]
    calc
      _ = v*(E a*(E den^m)⁻¹)*(E u*E den^m + E t*κ) := by rw [H,mul_one]
      _ = E a*E u*v*((E den^m)⁻¹*E den^m) + E a*E t*(v*κ)*(E den^m)⁻¹ := by ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ den_ne_zero), mul_one, show v*κ = π₅ from div_mul_cancel₀ _ kappa_ne_zero]
  rw [e, map_add, hz, h, zero_add]

/-- A physical character; the displacement parameter lives in a single complex plane. -/
def physical (c : ℂ) : Y := ofHom <| (QuotientAddGroup.mk' _).comp <|
  Complex.reAddGroupHom.comp <| (AddMonoidHom.mulLeft c).comp B.subtype.toAddMonoidHom
@[simp] lemma physical_apply (c : ℂ) (b : B) : (physical c).val b = (((c*b).re : ℝ) : T) := rfl
lemma physical_sub (c d : ℂ) : physical (c-d) = physical c - physical d := by
  apply Subtype.ext; funext b
  change (((((c-d)*(b:ℂ)).re : ℝ) : T)) = (((c*b).re : ℝ) : T) - (((d*b).re : ℝ) : T)
  rw [sub_mul, Complex.sub_re]; rfl

lemma norm_physical_eval (c : ℂ) (b : B) : ‖(physical c).val b‖ ≤ ‖c‖ * ‖(b:ℂ)‖ :=
  (QuotientAddGroup.norm_mk_le_norm.trans (Complex.abs_re_le_norm _)).trans_eq (norm_mul _ _)

lemma norm_chart_physical (j : ℕ) (c : ℂ) : ‖chart j (physical c)‖ ≤ ‖c‖ := by
  apply max_le
  · simpa [chart,unitV,norm_pow,norm_v] using norm_physical_eval c (unitV^j)
  · simpa [chart,unitI,unitV,norm_pow,norm_mul,norm_v] using norm_physical_eval c (unitI * unitV^j)

/-- The additive homomorphism version of the `j`-fold iterate. -/
def shift (j : ℕ) : Y →+ Y := precomp (AddMonoidHom.mulLeft (unitV^j))
lemma shift_zero (x : Y) : shift 0 x = x := by
  apply Subtype.ext; funext b; change x.val (unitV^0*b) = _; simp
lemma shift_add (j t : ℕ) (x : Y) : shift (j+t) x = shift t (shift j x) := by
  apply Subtype.ext; funext b; change x.val (unitV^(j+t)*b) = x.val (unitV^j*(unitV^t*b))
  rw [pow_add,mul_assoc]
lemma shift_one (x : Y) : shift 1 x = V x := by
  apply Subtype.ext; funext b; change x.val (unitV^1 * b) = x.val (unitV*b); rw [pow_one]
lemma shift_iterate (j : ℕ) (x : Y) : shift j x = V^[j] x := by
  induction j with
  | zero => exact shift_zero _
  | succ j ih => rw [shift_add,shift_one,ih,iterate_succ_apply']
lemma shift_physical (j : ℕ) (c : ℂ) : shift j (physical c) = physical (c*v^j) := by
  apply Subtype.ext; funext b
  change (((c*(v^j*(b:ℂ))).re : ℝ) : T) = _
  rw [← mul_assoc]; rfl
lemma chart_shift (t j : ℕ) (x : Y) : chart t (shift j x) = chart (j+t) x := by
  change (x.val (unitV^j * unitV^t), x.val (unitV^j * (unitI*unitV^t))) = _
  simp [chart,pow_add,mul_left_comm]

/-- Four small coarse residuals transport exact fine agreement through the block. -/
theorem Kills.block {z : Y} {m : ℕ} (hz : Kills m z)
    (hs : ∀ i : Fin 4, ‖chart (i.val+1) z‖ < 1/5) : ∀ t ≤ 4, Kills m (shift t z) := by
  intro t ht
  induction t with
  | zero => rwa [shift_zero]
  | succ t ih =>
    rw [shift_add,shift_one]
    apply (ih (by omega)).step
    rw [chart_shift]; exact hs ⟨t,by omega⟩

end HNWork.GD.PathCover
