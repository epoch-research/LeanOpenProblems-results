import Submission.BookStabDefs

/-!
# Uniform stability of the scalar book estimates

All dart sums below are over ordered edges. They are divided by `D`, not by the
number of darts, so converting a sum of a function of the tail to a vertex
sum just inserts a factor `X = degree / D`. The proof uses the exact identity
`square_certificate` rather than two applications of Jensen/Cauchy–Schwarz.
-/

open Finset Fintype SimpleGraph
open scoped Classical
noncomputable section
namespace MarkStab

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def X (D : ℝ) (x : V) : ℝ := degR G x / D
private def Z (D : ℝ) (x : V) : ℝ := Real.sqrt (X G D x)
private def H (L : ℕ) (d : ℝ) (x y : V) : ℝ := cap G L x y / d
private def scaled (D : ℝ) (f : V → V → ℝ) : ℝ := dartsum G f / D

private theorem z_nonneg (D : ℝ) (x : V) : 0 ≤ Z G D x := Real.sqrt_nonneg _

private theorem z_sq {D : ℝ} (hD : 0 < D) (x : V) : (Z G D x)^2 = X G D x :=
  Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hD.le)

private theorem h_pos (L : ℕ) {d : ℝ} (hd : 0 < d) (x y : V) : 0 < H G L d x y := by
  apply div_pos _ hd
  simp only [cap, Book713.s, Nat.cast_add, Nat.cast_one]
  positivity

private theorem x_sum (D : ℝ) : (∑ x, X G D x) = S G / D := by
  rw [show (∑ x, X G D x) = (∑ x, degR G x) / D by simp only [X, sum_div]]
  congr 1
  unfold S degR
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private theorem scaled_add (D : ℝ) (f g : V → V → ℝ) :
    scaled G D (fun x y ↦ f x y + g x y) = scaled G D f + scaled G D g := by
  simp only [scaled, dartsum, sum_add_distrib, add_div]

private theorem scaled_sub (D : ℝ) (f g : V → V → ℝ) :
    scaled G D (fun x y ↦ f x y - g x y) = scaled G D f - scaled G D g := by
  simp only [scaled, dartsum, sum_sub_distrib, sub_div]

private theorem scaled_mul (D c : ℝ) (f : V → V → ℝ) :
    scaled G D (fun x y ↦ c * f x y) = c * scaled G D f := by
  simp only [scaled, dartsum, ← mul_sum, mul_div_assoc]

private theorem scaled_tail (D : ℝ) (f : V → ℝ) :
    scaled G D (fun x _ ↦ f x) = ∑ x, X G D x * f x := by
  simp only [scaled, dartsum, sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, sum_div]
  exact sum_congr rfl fun x _ ↦ by unfold X degR; ring

private theorem scaled_mono {D : ℝ} (hD : 0 < D) {f g : V → V → ℝ}
    (h : ∀ x y, G.Adj x y → f x y ≤ g x y) : scaled G D f ≤ scaled G D g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦
    sum_le_sum fun y hy ↦ h x y ((G.mem_neighborFinset x y).mp hy)) hD.le

private theorem scaled_nonneg {D : ℝ} (hD : 0 < D) {f : V → V → ℝ}
    (h : ∀ x y, 0 ≤ f x y) : 0 ≤ scaled G D f :=
  div_nonneg (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ h x y) hD.le

private theorem scaled_cost {L : ℕ} {d D e : ℝ} (I : Input G L d D e) :
    scaled G D (fun x y ↦ X G D x / H G L d x y) = W G L / nR V := by
  have h (x y : V) : X G D x / H G L d x y = (d/D) * (degR G x / cap G L x y) := by
    simp only [X, H, div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  simp_rw [h]
  rw [scaled_mul]
  change d / D * (W G L / D) = W G L / nR V
  field_simp [I.Dpos.ne', I.Npos.ne']
  linear_combination -(W G L) * I.eqD

private theorem scaled_cap_le {L : ℕ} {d D e : ℝ} (I : Input G L d D e) :
    scaled G D (H G L d) ≤ (1+e)*(S G / D) := by
  simp only [scaled, H, dartsum, ← sum_div]
  change dartsum G (cap G L) / d / D ≤ _
  calc
    _ ≤ ((1+e)*d*S G)/d/D := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right I.capME I.dpos.le) I.Dpos.le
    _ = _ := by field_simp [I.dpos.ne', I.Dpos.ne']

/-- The vertex and dart square remainders at scale `t`. -/
private def vp (z t : ℝ) : ℝ := (z-t)^2*(2*z+t)
private def dq (z h t : ℝ) : ℝ := (t*z-h)^2/h
private def vEnergy (D t : ℝ) : ℝ := ∑ x, vp (Z G D x) t
private def dEnergy (L : ℕ) (d D t : ℝ) : ℝ :=
  scaled G D fun x y ↦ dq (Z G D x) (H G L d x y) t

private theorem vp_nonneg {z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t) : 0 ≤ vp z t := by
  unfold vp; positivity

private theorem dq_nonneg {z h t : ℝ} (hh : 0 < h) : 0 ≤ dq z h t :=
  div_nonneg (sq_nonneg _) hh.le

private theorem vEnergy_nonneg (D : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ vEnergy G D t :=
  sum_nonneg fun x _ ↦ vp_nonneg (z_nonneg G D x) ht

private theorem dEnergy_nonneg (L : ℕ) {d D : ℝ} (hd : 0 < d) (hD : 0 < D) (t : ℝ) :
    0 ≤ dEnergy G L d D t :=
  scaled_nonneg G hD fun x y ↦ dq_nonneg (h_pos G L hd x y)

private theorem vEnergy_eq {D : ℝ} (hD : 0 < D) (t : ℝ) :
    vEnergy G D t = 2 * (∑ x, X G D x * Z G D x) - (3*t)*(S G/D) + (nR V)*t^3 := by
  have hex (x : V) : vp (Z G D x) t =
      2 * (X G D x * Z G D x) - (3*t)*X G D x + t^3 := by
    rw [← z_sq G hD]; unfold vp; ring
  simp only [vEnergy, hex, sum_add_distrib, sum_sub_distrib, ← mul_sum, x_sum,
    sum_const, card_univ, nsmul_eq_mul, nR]

private theorem dEnergy_eq {L : ℕ} {d D e : ℝ} (I : Input G L d D e) (t : ℝ) :
    dEnergy G L d D t = t^2*(W G L/nR V) + scaled G D (H G L d) -
      (2*t)*(∑ x, X G D x * Z G D x) := by
  have hex (x y : V) : dq (Z G D x) (H G L d x y) t =
      t^2 * (X G D x / H G L d x y) + H G L d x y - (2*t)*Z G D x := by
    rw [← z_sq G I.Dpos]
    unfold dq
    field_simp [(h_pos G L I.dpos x y).ne']
    ring
  simp only [dEnergy, hex, scaled_sub, scaled_add, scaled_mul, scaled_cost G I, scaled_tail]

/-- Exact simultaneous deficit identity. The two copies of `2*t*∑ X*√X`
come from sums over different spaces and cancel by tail size biasing. -/
private theorem square_certificate {L : ℕ} {d D e : ℝ} (I : Input G L d D e) (t : ℝ) :
    t * vEnergy G D t + dEnergy G L d D t =
      t^2*(W G L/nR V) + scaled G D (H G L d) - 3*t^2*(S G/D) + (t^2)^2*nR V := by
  rw [vEnergy_eq G I.Dpos, dEnergy_eq G I]
  ring

private theorem scalar_energies {L : ℕ} {d D e : ℝ} (I : Input G L d D e)
    (he : 0 < e) (he100 : e ≤ 1/100) :
    S G ≤ (1+e)*nR V*D ∧ (1-3*e)*(nR V)^2 ≤ W G L ∧
    vEnergy G D 1 + dEnergy G L d D 1 ≤ 4*e*nR V := by
  have hT : (1-e)*nR V ≤ S G/D := (le_div_iff₀ I.Dpos).mpr I.edgeLo
  have hJ : W G L / nR V ≤ (1+e)*nR V := (div_le_iff₀ I.Npos).mpr (by
    simpa only [pow_two, mul_assoc] using I.costHi)
  have hK := scaled_cap_le G I
  -- Take t²=1+e. Nonnegativity then bounds the edge count with coefficient 1.
  let t := Real.sqrt (1+e)
  have ht : t^2 = 1+e := Real.sq_sqrt (by linarith only [he])
  have hpos := add_nonneg (mul_nonneg (Real.sqrt_nonneg (1+e))
    (vEnergy_nonneg G D (t := t) (Real.sqrt_nonneg _))) (dEnergy_nonneg G L I.dpos I.Dpos t)
  change 0 ≤ t * vEnergy G D t + dEnergy G L d D t at hpos
  rw [square_certificate G I, ht] at hpos
  have hb : 0 < 1+e := by linarith only [he]
  have hkey : 0 ≤ (2*(1+e))*((1+e)*nR V - S G/D) := by
    nlinarith only [hpos, hK, mul_le_mul_of_nonneg_left hJ hb.le]
  have hThi := sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (by positivity : 0 < 2*(1+e))).mp hkey)
  refine ⟨(div_le_iff₀ I.Dpos).mp hThi, ?_⟩
  -- Take t=1. Keep both remainders; their *sum* pays for both losses below.
  have hid := square_certificate G I 1
  norm_num only [one_pow, one_mul, mul_one] at hid
  have hnon := add_nonneg (vEnergy_nonneg G D (t := 1) zero_le_one)
    (dEnergy_nonneg G L I.dpos I.Dpos 1)
  have hT' := mul_le_mul_of_nonneg_left hT (by linarith only [he100] : 0 ≤ 2-e)
  have hee := mul_nonneg (sq_nonneg e) I.Npos.le
  have hJlo : (1-3*e)*nR V ≤ W G L /nR V := by
    nlinarith only [hid, hnon, hK, hT', hee]
  constructor
  · simpa only [pow_two, mul_assoc] using (le_div_iff₀ I.Npos).mp hJlo
  · nlinarith only [hid, hK, hJ, hT', hee]

/-- Factoring the difference of squares avoids any inverse Lipschitz estimate
for `sqrt` near 0. -/
private theorem abs_sq_sub_one {z : ℝ} (hz : 0 ≤ z) : |z^2-1| = |z-1| *(z+1) := by
  rw [show z^2-1 = (z-1)*(z+1) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ z+1)]

/-- One vertex remainder controls *both* the number and the degree mass
of vertices outside the relative degree window. -/
private theorem vp_detect {a z : ℝ} (ha : 0 < a) (ha2 : a ≤ 1/2) (hz : 0 ≤ z)
    (hbad : a < |z^2-1|) : a^2*(1+z^2) ≤ 100*vp z 1 := by
  have hv : (z-1)^2 ≤ vp z 1 := by
    unfold vp
    nlinarith only [mul_nonneg (sq_nonneg (z-1)) hz]
  by_cases hz2 : z ≤ 2
  · rw [abs_sq_sub_one hz] at hbad
    have hab := hbad.le.trans (mul_le_mul_of_nonneg_left (by linarith : z+1 ≤ 3) (abs_nonneg (z-1)))
    have hs := (sq_le_sq₀ ha.le (by positivity)).mpr hab
    rw [mul_pow, sq_abs] at hs
    have hzsq := (sq_le_sq₀ hz (by norm_num : (0:ℝ) ≤ 2)).mpr hz2
    have hfac := mul_le_mul_of_nonneg_left (by linarith only [hzsq] : 1+z^2 ≤ 5) (sq_nonneg a)
    nlinarith only [hs, hfac, hv, sq_nonneg (z-1)]
  · have hfac : 1+z^2 ≤ 5*(z-1)^2 := by
      nlinarith only [mul_nonneg (by linarith : 0 ≤ z-2) (by linarith : 0 ≤ 4*z-2)]
    have ha1 := (sq_le_sq₀ ha.le zero_le_one).mpr (by linarith only [ha2] : a ≤ 1)
    nlinarith only [mul_le_mul_of_nonneg_right ha1 (by positivity : 0 ≤ 1+z^2), hfac, hv,
      sq_nonneg (z-1)]

/-- A cap outside the doubled window at a regular tail has a large dart
remainder. The estimate uses the local cap bound `h ≤ 3`. -/
private theorem dq_detect {a z h : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hh : 0 < h) (hh3 : h ≤ 3)
    (hreg : |z^2-1| ≤ a) (hbad : 2*a < |h-1|) : a^2 ≤ 3*dq z h 1 := by
  have hz1 : |z-1| ≤ a := calc
    |z-1| = |z-1| *1 := (mul_one _).symm
    _ ≤ |z-1| *(z+1) := mul_le_mul_of_nonneg_left (by linarith only [hz]) (abs_nonneg _)
    _ = |z^2-1| := (abs_sq_sub_one hz).symm
    _ ≤ a := hreg
  have htri := abs_sub_le h z 1
  rw [abs_sub_comm h z] at htri
  have haabs : a ≤ |z-h| := by linarith only [hz1, hbad, htri]
  have hs := (sq_le_sq₀ ha.le (abs_nonneg (z-h))).mpr haabs
  rw [sq_abs] at hs
  have hmul : dq z h 1 * h = (z-h)^2 := by simp [dq, hh.ne']
  linarith only [hs, hmul, mul_le_mul_of_nonneg_left hh3 (dq_nonneg (z := z) (t := 1) hh)]

private def badTail (D a : ℝ) (x : V) : ℝ := if a < |X G D x-1| then 1 else 0

private theorem degloss_eq_sum (D a : ℝ) :
    degloss G D a = ∑ x, (1+X G D x)*badTail G D a x := by
  unfold degloss mass badTail X
  rw [sum_filter]
  exact sum_congr rfl fun x _ ↦ by split_ifs <;> simp

private theorem degloss_charge {D a : ℝ} (hD : 0 < D) (ha : 0 < a) (ha2 : a ≤ 1/2) :
    a^2 * degloss G D a ≤ 100*vEnergy G D 1 := by
  rw [degloss_eq_sum]
  simp only [vEnergy, mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : a < |X G D x-1|
  · simp only [badTail, if_pos hx, mul_one]
    rw [← z_sq G hD x] at hx ⊢
    exact vp_detect ha ha2 (z_nonneg G D x) hx
  · simp only [badTail, if_neg hx, mul_zero]
    exact mul_nonneg (by norm_num) (vp_nonneg (z_nonneg G D x) zero_le_one)

private theorem flagloss_charge {L : ℕ} {d D e a : ℝ} (I : Input G L d D e) (ha : 0 < a) :
    a^2 * (flagloss G L d (2*a)/D) ≤ a^2*degloss G D a + 3*dEnergy G L d D 1 := by
  let b (x y : V) : ℝ := if 2*a < |H G L d x y-1| then 1 else 0
  have hp (x y : V) (hxy : G.Adj x y) : a^2*b x y ≤
      a^2*badTail G D a x + 3*dq (Z G D x) (H G L d x y) 1 := by
    have hh := h_pos G L I.dpos x y
    have hq := dq_nonneg (z := Z G D x) (t := 1) hh
    by_cases hx : a < |X G D x-1|
    · simp only [badTail, if_pos hx, mul_one]
      unfold b
      split_ifs <;> linarith only [hq, sq_nonneg a]
    · simp only [badTail, if_neg hx, mul_zero, zero_add]
      by_cases hy : 2*a < |H G L d x y-1|
      · simp only [b, if_pos hy, mul_one]
        apply dq_detect ha (z_nonneg G D x) hh ((div_le_iff₀ I.dpos).mpr (I.capHi x y hxy)) _ hy
        simpa only [z_sq G I.Dpos] using le_of_not_gt hx
      · simp only [b, if_neg hy, mul_zero]
        linarith only [hq]
  have hsum := scaled_mono G I.Dpos hp
  simp only [scaled_add, scaled_mul, scaled_tail] at hsum
  have ht : (∑ x, X G D x * badTail G D a x) ≤ degloss G D a := by
    rw [degloss_eq_sum]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_right (by linarith : X G D x ≤ 1+X G D x)
    unfold badTail; split_ifs <;> norm_num
  exact hsum.trans (add_le_add (mul_le_mul_of_nonneg_left ht (sq_nonneg a)) le_rfl)

/-- **Scalar stability for near-sharp square-book inputs.** The constants are
absolute. `degloss` counts bad vertices with mass `1+degree/D`; `flagloss`
counts bad *ordered* edges. No lower bound on the capacity scale `d` other
than the positivity built into `Input` is needed. -/
theorem scalar_stability {L : ℕ} {d D e a : ℝ} (I : Input G L d D e)
    (he : 0 < e) (he100 : e ≤ 1/100) (ha : 0 < a) (ha2 : a ≤ 1/2) :
    S G ≤ (1+e)*nR V*D ∧
    (1-3*e)*(nR V)^2 ≤ W G L ∧
    degloss G D a ≤ 400*e/a^2*nR V ∧
    flagloss G L d (2*a) ≤ 400*e/a^2*nR V*D := by
  obtain ⟨hS, hW, hs⟩ := scalar_energies G I he he100
  have hv := degloss_charge G I.Dpos ha ha2
  have hf := flagloss_charge G I ha
  have hq := dEnergy_nonneg G L I.dpos I.Dpos 1
  have finish (u : ℝ) (hu : a^2*u ≤ 400*e*nR V) : u ≤ 400*e/a^2*nR V := calc
    u ≤ (400*e*nR V)/a^2 := (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by rwa [mul_comm])
    _ = _ := by ring
  refine ⟨hS, hW, finish _ ?_, (div_le_iff₀ I.Dpos).mp (finish _ ?_)⟩
  · linarith only [hv, hs, hq]
  · linarith only [hf, hv, hs, hq]

/-- Common-constant spelling of `scalar_stability`, with `C = 400`. -/
theorem scalar_stability_uniform {L : ℕ} {d D e a : ℝ} (I : Input G L d D e)
    (he : 0 < e) (he100 : e ≤ 1/100) (ha : 0 < a) (ha2 : a ≤ 1/2) :
    S G ≤ (1+400*e)*nR V*D ∧
    (1-400*e)*(nR V)^2 ≤ W G L ∧
    degloss G D a ≤ 400*e/a^2*nR V ∧
    flagloss G L d (2*a) ≤ 400*e/a^2*nR V*D := by
  obtain ⟨hS, hW, losses⟩ := scalar_stability G I he he100 ha ha2
  refine ⟨hS.trans ?_, le_trans ?_ hW, losses⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [he]) I.Npos.le) I.Dpos.le
  · exact mul_le_mul_of_nonneg_right (by linarith only [he]) (sq_nonneg _)

end MarkStab
