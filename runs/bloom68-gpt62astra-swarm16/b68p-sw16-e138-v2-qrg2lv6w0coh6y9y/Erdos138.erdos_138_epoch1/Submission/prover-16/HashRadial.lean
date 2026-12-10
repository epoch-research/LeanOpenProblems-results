import Mathlib

namespace Erdos138.Radial
open Finset

def dig (b i n : ℕ) : ℕ := n / b ^ i % b

def carry (b a d i t : ℕ) : ℕ := (a % b ^ i + t * (d % b ^ i)) / b ^ i

def residual (b a d : ℕ) (q : ℤ) (u : ℕ → ℤ) (i t : ℕ) : ℤ :=
  q * (carry b a d i t : ℤ) - u i * (t : ℤ)

abbrev SameResidual (b D a d : ℕ) (q : ℤ) (u : ℕ → ℤ) (s t : ℕ) : Prop :=
  ∀ i ≤ D, residual b a d q u i t = residual b a d q u i s

def stride (b d : ℕ) (q : ℤ) (u : ℕ → ℤ) (i : ℕ) : ℤ :=
  q * (dig b i d : ℤ) + u i - (b : ℤ) * u (i + 1)

private theorem div_progression {b : ℕ} (hb : 0 < b) (a d i t : ℕ) :
    (a + t * d) / b ^ i = a / b ^ i + t * (d / b ^ i) + carry b a d i t := by
  have hs : a + t * d = (a % b ^ i + t * (d % b ^ i)) +
      b ^ i * (a / b ^ i + t * (d / b ^ i)) := calc
    a + t * d = (a % b ^ i + b ^ i * (a / b ^ i)) +
        t * (d % b ^ i + b ^ i * (d / b ^ i)) := by rw [Nat.mod_add_div, Nat.mod_add_div]
    _ = _ := by ring
  rw [hs, Nat.add_mul_div_left _ _ (pow_pos hb i)]
  exact add_comm _ _

private theorem dig_eq_sub (b i n : ℕ) :
    (dig b i n : ℤ) = ((n / b ^ i : ℕ) : ℤ) - (b : ℤ) * ((n / b ^ (i + 1) : ℕ) : ℤ) := by
  have h : dig b i n + b * (n / b ^ (i + 1)) = n / b ^ i := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_add_div _ _
  exact eq_sub_of_add_eq (mod_cast h)

theorem dig_progression {b : ℕ} (hb : 0 < b) (a d i t : ℕ) :
    (dig b i (a + t * d) : ℤ) = (dig b i a : ℤ) + (t : ℤ) * (dig b i d : ℤ) +
      (carry b a d i t : ℤ) - (b : ℤ) * (carry b a d (i + 1) t : ℤ) := by
  rw [dig_eq_sub b i (a + t * d), dig_eq_sub b i a, dig_eq_sub b i d,
    div_progression hb a d i t, div_progression hb a d (i + 1) t]
  push_cast
  ring

theorem carry_sub_of_residual_eq {b a d i s t : ℕ} {q l : ℤ} {u : ℕ → ℤ}
    (hq : q ≠ 0) (ht : (t : ℤ) = (s : ℤ) + q * l)
    (he : residual b a d q u i t = residual b a d q u i s) :
    (carry b a d i t : ℤ) - (carry b a d i s : ℤ) = l * u i := by
  apply mul_left_cancel₀ hq
  unfold residual at he
  rw [ht] at he
  linear_combination he

theorem dig_sub_of_sameResidual {b D a d s t : ℕ} {q l : ℤ} {u : ℕ → ℤ}
    (hb : 0 < b) (hq : 0 < q) (ht : (t : ℤ) = (s : ℤ) + q * l)
    (he : SameResidual b D a d q u s t) {i : ℕ} (hi : i < D) :
    (dig b i (a + t * d) : ℤ) - (dig b i (a + s * d) : ℤ) = l * stride b d q u i := by
  have h₁ := carry_sub_of_residual_eq hq.ne' ht (he i hi.le)
  have h₂ := carry_sub_of_residual_eq hq.ne' ht (he (i + 1) hi)
  rw [dig_progression hb a d i t, dig_progression hb a d i s, ht, stride]
  linear_combination h₁ - (b : ℤ) * h₂

theorem dig_sub_on_class {b D a d q s l : ℕ} {u : ℕ → ℤ}
    (hb : 0 < b) (hq : 0 < q) (he : SameResidual b D a d q u s (s + q * l))
    {i : ℕ} (hi : i < D) :
    (dig b i (a + (s + q * l) * d) : ℤ) - (dig b i (a + s * d) : ℤ) =
      (l : ℤ) * stride b d q u i :=
  dig_sub_of_sameResidual hb (by exact_mod_cast hq) (by push_cast; rfl) he hi

theorem weighted_stride (b D d : ℕ) (q : ℤ) (u : ℕ → ℤ) :
    (∑ i ∈ range D, (b : ℤ) ^ i * stride b d q u i) =
      q * ((d % b ^ D : ℕ) : ℤ) + u 0 - (b : ℤ) ^ D * u D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ, ih, Nat.mod_pow_succ]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, stride, dig, pow_succ]
    ring

theorem weighted_stride_of_lt {b D d : ℕ} (q : ℤ) {u : ℕ → ℤ}
    (hdD : d < b ^ D) (hu0 : u 0 = 0) (huD : u D = 0) :
    (∑ i ∈ range D, (b : ℤ) ^ i * stride b d q u i) = q * (d : ℤ) := by
  rw [weighted_stride, Nat.mod_eq_of_lt hdD, hu0, huD, mul_zero, add_zero, sub_zero]

theorem exists_stride_ne_zero {b D d : ℕ} {q : ℤ} {u : ℕ → ℤ}
    (hq : 0 < q) (hd : 0 < d) (hdD : d < b ^ D) (hu0 : u 0 = 0) (huD : u D = 0) :
    ∃ i < D, stride b d q u i ≠ 0 := by
  by_contra! h
  have hsum := weighted_stride_of_lt q hdD hu0 huD
  have hz : (∑ i ∈ range D, (b : ℤ) ^ i * stride b d q u i) = 0 :=
    sum_eq_zero fun i hi => by rw [h i (mem_range.mp hi), mul_zero]
  exact (mul_ne_zero hq.ne' (by exact_mod_cast hd.ne')) (hsum.symm.trans hz)

theorem step_lt_of_grid {b D a d k : ℕ} (hk : 1 < k)
    (hgrid : ∀ t < k, a + t * d < b ^ D) : d < b ^ D := by
  have h := hgrid 1 hk
  simpa only [one_mul] using (Nat.le_add_left (1 * d) a).trans_lt h

def energy (D : ℕ) (B : ℕ → ℤ) : ℤ := ∑ i ∈ range D, B i ^ 2

theorem energy_pos_iff (D : ℕ) (B : ℕ → ℤ) :
    0 < energy D B ↔ ∃ i < D, B i ≠ 0 := by
  simpa only [energy, mem_range, sq_pos_iff] using
    (sum_pos_iff_of_nonneg (s := range D) (f := fun i => B i ^ 2) (fun i _ => sq_nonneg _))

theorem stride_energy_pos {b D d : ℕ} {q : ℤ} {u : ℕ → ℤ}
    (hq : 0 < q) (hd : 0 < d) (hdD : d < b ^ D) (hu0 : u 0 = 0) (huD : u D = 0) :
    0 < energy D (stride b d q u) :=
  (energy_pos_iff ..).2 (exists_stride_ne_zero hq hd hdD hu0 huD)

theorem abs_stride_le {b D d : ℕ} {q : ℤ} {u : ℕ → ℤ} (hb : 0 < b) (hq : 0 ≤ q)
    (hu : ∀ j ≤ D, 0 ≤ u j ∧ u j ≤ q) {i : ℕ} (hi : i < D) :
    |stride b d q u i| ≤ q * (b : ℤ) := by
  have hiu := hu i hi.le
  have hju := hu (i + 1) hi
  have hdig : (dig b i d : ℤ) + 1 ≤ (b : ℤ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt (d / b ^ i) hb)
  have hb0 : 0 ≤ (b : ℤ) := Nat.cast_nonneg b
  rw [abs_le, stride]
  constructor
  · linarith only [mul_nonneg hq (Nat.cast_nonneg (dig b i d)), hiu.1,
      mul_le_mul_of_nonneg_left hju.2 hb0]
  · linarith only [mul_le_mul_of_nonneg_left hdig hq, hiu.2, mul_nonneg hb0 hju.1]

theorem stride_energy_le {b D d : ℕ} {q : ℤ} {u : ℕ → ℤ} (hb : 0 < b) (hq : 0 ≤ q)
    (hu : ∀ i ≤ D, 0 ≤ u i ∧ u i ≤ q) :
    energy D (stride b d q u) ≤ (D : ℤ) * (q * (b : ℤ)) ^ 2 := by
  have hs (i : ℕ) (hi : i ∈ range D) : stride b d q u i ^ 2 ≤ (q * (b : ℤ)) ^ 2 :=
    sq_le_sq.mpr ((abs_stride_le hb hq hu (mem_range.mp hi)).trans (le_abs_self _))
  simpa only [energy, card_range, nsmul_eq_mul] using
    (range D).sum_le_card_nsmul (fun i => stride b d q u i ^ 2) _ hs

theorem stride_energy_le_bound {b D d k : ℕ} {q : ℤ} {u : ℕ → ℤ}
    (hb : 0 < b) (hq : 0 ≤ q) (hqk : q ≤ (k : ℤ)) (hu : ∀ i ≤ D, 0 ≤ u i ∧ u i ≤ q) :
    energy D (stride b d q u) ≤ (D : ℤ) * (3 * (k : ℤ) * (b : ℤ)) ^ 2 := by
  have hq3 : q ≤ 3 * (k : ℤ) := hqk.trans (by omega)
  exact (stride_energy_le hb hq hu).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hq (Nat.cast_nonneg b))
      (mul_le_mul_of_nonneg_right hq3 (Nat.cast_nonneg b)) 2) (Nat.cast_nonneg D)

def digitVec (b n i : ℕ) : ℤ := dig b i n

def radius (b D n : ℕ) : ℤ := energy D (digitVec b n)

theorem radius_eq_sum (b D n : ℕ) :
    radius b D n = ∑ i ∈ range D, (dig b i n : ℤ) ^ 2 := rfl

def linearCoeff (D : ℕ) (A B : ℕ → ℤ) : ℤ := 2 * ∑ i ∈ range D, A i * B i

theorem energy_affine (D : ℕ) (A B : ℕ → ℤ) (l : ℤ) :
    energy D (fun i => A i + l * B i) =
      energy D A + linearCoeff D A B * l + energy D B * l ^ 2 := by
  calc
    _ = ∑ i ∈ range D, (A i ^ 2 + 2 * (A i * B i) * l + B i ^ 2 * l ^ 2) :=
      sum_congr rfl (fun i _ => by ring)
    _ = _ := by simp only [energy, linearCoeff, sum_add_distrib, ← sum_mul, ← mul_sum]

noncomputable def affinePoly (D : ℕ) (A B : ℕ → ℤ) : Polynomial ℤ :=
  Polynomial.C (energy D B) * Polynomial.X ^ 2 +
    Polynomial.C (linearCoeff D A B) * Polynomial.X + Polynomial.C (energy D A)

theorem affinePoly_eval (D : ℕ) (A B : ℕ → ℤ) (l : ℤ) :
    (affinePoly D A B).eval l = energy D (fun i => A i + l * B i) := by
  rw [energy_affine]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, affinePoly]
  ring

theorem affinePoly_natDegree {D : ℕ} (A : ℕ → ℤ) {B : ℕ → ℤ} (h : energy D B ≠ 0) :
    (affinePoly D A B).natDegree = 2 := Polynomial.natDegree_quadratic h

theorem affinePoly_leadingCoeff {D : ℕ} (A : ℕ → ℤ) {B : ℕ → ℤ} (h : energy D B ≠ 0) :
    (affinePoly D A B).leadingCoeff = energy D B := Polynomial.leadingCoeff_quadratic h

theorem radius_eq_energy_affine {b D a d s t : ℕ} {q l : ℤ} {u : ℕ → ℤ}
    (hb : 0 < b) (hq : 0 < q) (ht : (t : ℤ) = (s : ℤ) + q * l)
    (he : SameResidual b D a d q u s t) :
    radius b D (a + t * d) =
      energy D (fun i => digitVec b (a + s * d) i + l * stride b d q u i) := by
  unfold radius energy
  apply sum_congr rfl
  intro i hi
  have h := dig_sub_of_sameResidual hb hq ht he (mem_range.mp hi)
  have hx : digitVec b (a + t * d) i = digitVec b (a + s * d) i + l * stride b d q u i :=
    (eq_add_of_sub_eq h).trans (add_comm _ _)
  exact congrArg (fun x : ℤ => x ^ 2) hx

theorem radius_eq_quadratic {b D a d s t : ℕ} {q l : ℤ} {u : ℕ → ℤ}
    (hb : 0 < b) (hq : 0 < q) (ht : (t : ℤ) = (s : ℤ) + q * l)
    (he : SameResidual b D a d q u s t) :
    radius b D (a + t * d) = radius b D (a + s * d) +
      linearCoeff D (digitVec b (a + s * d)) (stride b d q u) * l +
      energy D (stride b d q u) * l ^ 2 :=
  (radius_eq_energy_affine hb hq ht he).trans (energy_affine ..)

theorem radius_eq_poly_eval {b D a d s t : ℕ} {q l : ℤ} {u : ℕ → ℤ}
    (hb : 0 < b) (hq : 0 < q) (ht : (t : ℤ) = (s : ℤ) + q * l)
    (he : SameResidual b D a d q u s t) :
    radius b D (a + t * d) = (affinePoly D (digitVec b (a + s * d)) (stride b d q u)).eval l :=
  (radius_eq_energy_affine hb hq ht he).trans (affinePoly_eval ..).symm

theorem radius_on_class {b D a d q s l : ℕ} {u : ℕ → ℤ}
    (hb : 0 < b) (hq : 0 < q) (he : SameResidual b D a d q u s (s + q * l)) :
    radius b D (a + (s + q * l) * d) = radius b D (a + s * d) +
      linearCoeff D (digitVec b (a + s * d)) (stride b d q u) * (l : ℤ) +
      energy D (stride b d q u) * (l : ℤ) ^ 2 :=
  radius_eq_quadratic hb (by exact_mod_cast hq) (by push_cast; rfl) he

theorem radial_factorization {b D a d k : ℕ} {q : ℤ} {u : ℕ → ℤ}
    (hb : 2 ≤ b) (hd : 0 < d) (hk : 1 < k) (hgrid : ∀ t < k, a + t * d < b ^ D)
    (hq : 0 < q) (hqk : q ≤ (k : ℤ)) (hu0 : u 0 = 0) (huD : u D = 0)
    (hu : ∀ i ≤ D, 0 ≤ u i ∧ u i ≤ q) :
    ∃ E : ℤ, E = energy D (stride b d q u) ∧ 0 < E ∧
      E ≤ (D : ℤ) * (3 * (k : ℤ) * (b : ℤ)) ^ 2 ∧
      ∀ s : ℕ, ∃ H : ℤ, ∀ (t : ℕ) (l : ℤ), (t : ℤ) = (s : ℤ) + q * l →
        SameResidual b D a d q u s t →
        radius b D (a + t * d) = radius b D (a + s * d) + H * l + E * l ^ 2 := by
  have hb0 : 0 < b := by omega
  refine ⟨_, rfl, stride_energy_pos hq hd (step_lt_of_grid hk hgrid) hu0 huD,
    stride_energy_le_bound hb0 hq.le hqk hu, ?_⟩
  exact fun s => ⟨_, fun _ _ ht he => radius_eq_quadratic hb0 hq ht he⟩

end Erdos138.Radial
