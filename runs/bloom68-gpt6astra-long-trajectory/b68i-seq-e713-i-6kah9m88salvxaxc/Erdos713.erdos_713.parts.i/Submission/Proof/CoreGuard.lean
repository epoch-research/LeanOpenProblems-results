import Submission.Proof.CoreSeries

/-! The explicit finite g(n,R) guard from the written proof. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace SquareCore
open Finset SimpleGraph Balance713
open scoped Classical
universe u
attribute [local instance] Classical.propDecidable
noncomputable section

theorem dyadic_negative_sum {R p : ℝ} (hR : 0 < R) (hp : 0 < p) (J : ℕ) :
    (∑ i ∈ range J, (dyadic R i)^(-p)) ≤ R^(-p)/(1-(2:ℝ)^(-p)) := by
  let r : ℝ := (2:ℝ)^(-p)
  have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hp)
  have hs : (∑ i ∈ range J, r^i) ≤ 1/(1-r) := by
    apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg hr0 J]
  have he (i : ℕ) : (dyadic R i)^(-p) = r^i*R^(-p) := by
    unfold dyadic
    rw [Real.mul_rpow (pow_nonneg (by norm_num) _) hR.le,
      ← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2)]
  simp_rw [he]
  rw [← sum_mul]
  have hm := mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hR.le (-p))
  simpa only [r,div_eq_mul_inv,mul_comm,one_mul] using hm

theorem dyadic_reciprocal_sum {R : ℝ} (hR : 0 < R) (J : ℕ) :
    (∑ i ∈ range J, (dyadic R i)⁻¹) ≤ 2/R := by
  have h := dyadic_negative_sum hR (p := 1) (by norm_num) J
  norm_num only [Real.rpow_neg_one] at h
  norm_num at h
  simpa only [div_eq_mul_inv,mul_comm,one_mul,inv_inv] using h

theorem dyadic_sum {R : ℝ} (hR : 0 < R) (J : ℕ) :
    (∑ i ∈ range J, dyadic R i) = dyadic R J - R := by
  unfold dyadic
  rw [← sum_mul]
  have h := geom_sum_mul (2:ℝ) J
  norm_num at h
  rw [h]
  ring

theorem dyadic_sum_le {R H : ℝ} (hR : 0 < R) (J : ℕ) (htop : dyadic R J ≤ 2*H) :
    (∑ i ∈ range J, dyadic R i) ≤ 2*H := by rw [dyadic_sum hR]; linarith

theorem exists_dyadic_cover (R H : ℝ) (hR : 0 < R) : ∃ J, H ≤ dyadic R J := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt (H/R) (by norm_num : (1:ℝ) < 2)
  exact ⟨J,((div_lt_iff₀ hR).mp hJ).le⟩

/-- Minimal number of original dyadic bins. -/
def dyadicCount (R H : ℝ) : ℕ :=
  if h : 0 < R then Nat.find (exists_dyadic_cover R H h) else 0

theorem dyadicCount_cover {R H : ℝ} (hR : 0 < R) : H ≤ dyadic R (dyadicCount R H) := by
  unfold dyadicCount
  rw [dif_pos hR]
  exact Nat.find_spec (exists_dyadic_cover R H hR)

theorem dyadicCount_min {R H : ℝ} (hR : 0 < R) {i : ℕ} (hi : i < dyadicCount R H) :
    dyadic R i < H := by
  unfold dyadicCount at hi
  rw [dif_pos hR] at hi
  exact lt_of_not_ge (Nat.find_min (exists_dyadic_cover R H hR) hi)

theorem dyadicCount_top {R H : ℝ} (hR : 0 < R) (hRH : R < H) :
    dyadic R (dyadicCount R H) ≤ 2*H := by
  cases hJ : dyadicCount R H with
  | zero =>
    have hh := dyadicCount_cover (H := H) hR
    rw [hJ] at hh
    simp only [dyadic,pow_zero,one_mul] at hh
    linarith
  | succ J =>
    have hh := dyadicCount_min (H := H) hR (i := J) (by rw [hJ]; omega)
    rw [dyadic,pow_succ]
    unfold dyadic at hh
    nlinarith

def coefficient6 (D k R : ℝ) : ℝ :=
  (2*k)^(1/3:ℝ)*D^(4/3:ℝ)*(delta R)^(-(2/3:ℝ))*(10:ℝ)^(1/3:ℝ)
def coefficient8 (D k R : ℝ) : ℝ :=
  (2*k)^(1/2:ℝ)*D^(5/4:ℝ)*(delta R)^(-(1/2:ℝ))*(10:ℝ)^(1/4:ℝ)

def A6 (D k R : ℝ) : ℝ := coefficient6 D k R / (1-(2:ℝ)^(-(1/3:ℝ)))
def A8 (D k R : ℝ) : ℝ := coefficient8 D k R

/-- Exact formula of proof §3, with J explicit. -/
def geometricG (n D k σ R : ℝ) (J f : ℕ) : ℝ := (256*Sampling.Q f/σ) *
  (A6 D k R * R^(-(1/3:ℝ)) + A8 D k R * (J:ℝ) * n^(-(1/8:ℝ)) +
    8*k*D*n^(-xi) + 4*D*10/(delta R*R))

/-- g(n,R) with the minimal actual dyadic-bin count. -/
def geometricGuard (n : ℕ) (D k σ R : ℝ) (f : ℕ) : ℝ :=
  geometricG (n:ℝ) D k σ R (dyadicCount R (high n)) f

theorem sum_expanded (n D k R : ℝ) (J f : ℕ) :
    (∑ i ∈ range J, (expanded6 n D k R (dyadic R i) f + expanded8 n D k R (dyadic R i) f)) =
    Sampling.Q f*256 *
      (coefficient6 D k R*n^(3/2:ℝ)*(∑ i ∈ range J, (dyadic R i)^(-(1/3:ℝ))) +
       coefficient8 D k R*n^(11/8:ℝ)*(J:ℝ) +
       4*k*D*n*(∑ i ∈ range J, dyadic R i) +
       (2*D*(delta R)⁻¹*10*n^(3/2:ℝ))*(∑ i ∈ range J, (dyadic R i)⁻¹)) := by
  have he (i : ℕ) : expanded6 n D k R (dyadic R i) f + expanded8 n D k R (dyadic R i) f =
      Sampling.Q f*256 * (coefficient6 D k R*n^(3/2:ℝ)*(dyadic R i)^(-(1/3:ℝ)) +
        coefficient8 D k R*n^(11/8:ℝ) + 4*k*D*n*dyadic R i +
        (2*D*(delta R)⁻¹*10*n^(3/2:ℝ))*(dyadic R i)⁻¹) := by
    unfold expanded6 expanded8 coefficient6 coefficient8
    ring
  simp_rw [he]
  rw [← mul_sum]
  simp only [sum_add_distrib, ← mul_sum, sum_const,card_range,nsmul_eq_mul]
  ring

variable {V : Type u} [Fintype V]
namespace Input
variable {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d : ℝ} {a0 : Sym2 V → ℝ} (I : Input G B w t D k σ θ d a0)
include I

/-- The finite bin guard is dominated by the exact stated geometric-series g. -/
theorem finiteG_le_geometricG {R : ℝ} (hR : 320 ≤ R) (J f : ℕ)
    (htop : dyadic R J ≤ 2*high (Fintype.card V)) :
    finiteG V D k σ R J f ≤ geometricG (Fintype.card V) D k σ R J f := by
  let n : ℝ := Fintype.card V
  have hn : 0 < n := by dsimp [n]; exact_mod_cast I.order_pos
  have hRp : 0 < R := by linarith
  have hδ := delta_pos hR
  have hk := I.k_pos
  have hD := I.D_pos
  have hrpow := Real.rpow_pos_of_pos hn (3/2:ℝ)
  have hgeo : 0 < 1-(2:ℝ)^(-(1/3:ℝ)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let U := Sampling.Q f*256 *
      (coefficient6 D k R*n^(3/2:ℝ)*(R^(-(1/3:ℝ))/(1-(2:ℝ)^(-(1/3:ℝ)))) +
       coefficient8 D k R*n^(11/8:ℝ)*(J:ℝ) + 8*k*D*n*high (Fintype.card V) +
       4*D*(delta R)⁻¹*10*n^(3/2:ℝ)/R)
  have hsum : (∑ i ∈ range J, (binBill V D k R (dyadic R i) f false + binBill V D k R (dyadic R i) f true)) ≤ U := by
    simp_rw [I.binBill_eq_expanded6 hR (dyadic_pos hRp _),I.binBill_eq_expanded8 hR (dyadic_pos hRp _)]
    rw [sum_expanded]
    have h1 := mul_le_mul_of_nonneg_left (dyadic_negative_sum hRp (by norm_num : (0:ℝ) < 1/3) J)
      (show 0 ≤ coefficient6 D k R*n^(3/2:ℝ) by unfold coefficient6; positivity)
    have h2 := mul_le_mul_of_nonneg_left (dyadic_sum_le hRp J htop)
      (show 0 ≤ 4*k*D*n by positivity)
    have h3 := mul_le_mul_of_nonneg_left (dyadic_reciprocal_sum hRp J)
      (show 0 ≤ 2*D*(delta R)⁻¹*10*n^(3/2:ℝ) by positivity)
    apply mul_le_mul_of_nonneg_left _ (by unfold Sampling.Q; positivity)
    have htot := add_le_add (add_le_add (add_le_add h1
      (le_refl (coefficient8 D k R*n^(11/8:ℝ)*(J:ℝ)))) h2) h3
    dsimp only [n] at htot ⊢
    exact htot.trans_eq (by ring)
  have h8 : n^(11/8:ℝ) / n^(3/2:ℝ) = n^(-(1/8:ℝ)) := by
    rw [← Real.rpow_sub hn]
    norm_num
  have hξ : n*high (Fintype.card V)/n^(3/2:ℝ) = n^(-xi) := by
    have he : n*high (Fintype.card V) = n^(3/2-xi) := by
      unfold high
      change n*n^(1/2-xi) = n^(3/2-xi)
      calc
        _ = n^(1:ℝ)*n^(1/2-xi) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hn]; congr 1; ring
    rw [he,← Real.rpow_sub hn]
    congr 1
    ring
  have heq : U/(σ*n^(3/2:ℝ)) = geometricG n D k σ R J f := by
    calc
      _ = (256*Sampling.Q f/σ) *
        (A6 D k R*R^(-(1/3:ℝ)) + A8 D k R*(J:ℝ)*(n^(11/8:ℝ)/n^(3/2:ℝ)) +
          8*k*D*(n*high (Fintype.card V)/n^(3/2:ℝ)) + 4*D*10/(delta R*R)) := by
        dsimp [U,A6,A8]
        field_simp [ne_of_gt I.sigma_pos,ne_of_gt hrpow,ne_of_gt hRp,ne_of_gt hδ,ne_of_gt hgeo]
        <;> ring
      _ = _ := by rw [h8,hξ]; rfl
  unfold finiteG
  rw [I.scale_eq_rpow]
  exact (div_le_div_of_nonneg_right hsum (mul_nonneg I.sigma_pos.le hrpow.le)).trans_eq heq
end Input

/-- Requested finite endpoint under g(n,R)≤1/8, NOT merely an asymptotic
wrapper. The geometry bill has been derived from the kernel cycle bounds. -/
theorem closed_core {G B : SimpleGraph V} {w : SquareWeight G} {t : Sym2 V → ℝ}
    {D k σ θ d R : ℝ} {a0 : Sym2 V → ℝ}
    (I : Input G B w t D k σ θ d a0) (hR : 320 ≤ R) (hRH : R < high (Fintype.card V))
    (hmid : midError w B t R (high (Fintype.card V)) ≤ w.mass/8)
    (hguard : geometricGuard (Fintype.card V) D k σ R forbiddenBudget ≤ 1/8) :
    ∃ A : Finset (SquareKey V), A ⊆ midMask G B t R (high (Fintype.card V)) ∧
      (17/32:ℝ)*w.mass ≤ (w.restrict A).mass ∧ 0 < (w.restrict A).mass ∧
      NumericalTerminal w alpha A ∧ Robust (w.restrict A) B forbiddenBudget ∧
      (∀ e, activity (w.restrict A) (w.restrict A).balanced e ≤ a0 e) := by
  have hRp : 0 < R := by linarith
  apply closed_core_finite I hR (dyadicCount R (high (Fintype.card V))) (dyadicCount_cover hRp) hmid
  exact (I.finiteG_le_geometricG hR _ _ (dyadicCount_top hRp hRH)).trans hguard

end
end SquareCore
