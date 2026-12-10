import Mathlib

/-!
# Finite numerical budgets for a relative near-dense node

`Hyp n z` is the scale assumption. All orders, costs, and divisions in the
router/sampler interfaces are natural numbers; only cut densities are real.
Poor and rich estimates are independent: the rich graph is the residual graph
*after* the poor phase. The doubled caps allow separate batches/layers if desired.
No bound on `log n` in terms of `z` is assumed.
-/

namespace EG.NearNumbers

/-- Host order and scale. Cluster order, number of parts, poor edge count, and
sampling denominator are local to the lemmas which actually use them. -/
structure Hyp (n z : ℕ) : Prop where
  large : 10000 ≤ z
  scale : z^1000 ≤ n

def R (n z : ℕ) := n / z^20
def Λ (n z : ℕ) := n / z^12
def L (z : ℕ) := z^3
def Zcap (n z : ℕ) := n / z^12
def Dcap (n z : ℕ) := 2 * Λ n z + R n z

noncomputable def partDensity (z : ℕ) := (1 : ℝ) / (2 * (z : ℝ))
noncomputable def dMin (z : ℕ) := (1 : ℝ) / (16 * (z : ℝ)^2)

def T (z : ℕ) := z^8
def Λ' (n z : ℕ) := n / z^16
def len (z : ℕ) := z^5
def M (n z : ℕ) := n * len z
def z0 (n z : ℕ) := M n z / Λ' n z
def d0 (n z : ℕ) := 2 * Λ' n z + T z
def minHit (n z : ℕ) := n / z^7

variable {n z m : ℕ}

/-- Cardinality of the ordered poor edge catalogue, before dividing or rounding. -/
theorem poor_mass {t : ℕ} (ht : t ≤ 2*z) (hm : m ≤ t^2*(n*z^40)) : m ≤ 4*n*z^42 :=
  hm.trans <| (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2)).trans_eq (by ring)

namespace Hyp

variable (h : Hyp n z)
include h

private theorem small {c : ℕ} (hc : c ≤ 10000) : c ≤ z := hc.trans h.large

theorem z_pos : 0 < z := (by decide : 0 < 10000).trans_le h.large

set_option exponentiation.threshold 1024 in
theorem n_pos : 0 < n := (Nat.pow_pos h.z_pos (n := 1000)).trans_le h.scale

set_option exponentiation.threshold 1024 in
theorem pow_le {a : ℕ} (ha : a ≤ 1000) : z^a ≤ n := (Nat.pow_le_pow_right h.z_pos ha).trans h.scale

private theorem absorb {a b c : ℕ} (hc : c ≤ z) (hab : a < b) : c*z^a ≤ z^b := calc
  c*z^a ≤ z*z^a := Nat.mul_le_mul_right _ hc
  _ = z^(a+1) := (pow_succ' z a).symm
  _ ≤ z^b := Nat.pow_le_pow_right h.z_pos hab

/-- Pay for a power of `z` using an integer quotient of the host order. -/
theorem pow_le_floor {a b : ℕ} (hab : a+b ≤ 1000) : z^a ≤ n/z^b :=
  (Nat.le_div_iff_mul_le (pow_pos h.z_pos b)).2 ((pow_add z a b).symm.le.trans (h.pow_le hab))

private theorem floor_pos {a : ℕ} (ha : a ≤ 1000) : 0 < n/z^a := Nat.div_pos (h.pow_le ha) (pow_pos h.z_pos a)

/-- Handle any remainder, including at the smallest permitted host order. -/
private theorem round_up {b : ℕ} (hb : b ≤ 1000) : n ≤ 2 * (n/z^b) * z^b := calc
  n ≤ z^b * (n/z^b + 1) := (Nat.lt_mul_div_succ n (pow_pos h.z_pos b)).le
  _ ≤ z^b * (2*(n/z^b)) := Nat.mul_le_mul_left _ (by have := h.floor_pos hb; omega)
  _ = _ := mul_comm ..

/-- One spare power pays the coefficient, with a *floored* target. -/
private theorem floor_shift {a b e c : ℕ} (hc : c ≤ z) (he : e+a < b) :
    c*(n/z^b)*z^e ≤ n/z^a := by
  apply (Nat.le_div_iff_mul_le (pow_pos h.z_pos a)).2
  calc _ = (n/z^b)*(c*z^(e+a)) := by rw [pow_add]; ring
       _ ≤ (n/z^b)*z^b := Nat.mul_le_mul_left _ (h.absorb hc he)
       _ ≤ n := Nat.div_mul_le_self ..

private theorem shrink {a b c : ℕ} (hc : c ≤ z) (hab : a < b) : c*(n/z^b) ≤ n/z^a := by
  simpa only [pow_zero, mul_one] using h.floor_shift (e := 0) hc (by simpa only [zero_add] using hab)

private theorem floor_mono {a b : ℕ} (hab : a ≤ b) : n/z^b ≤ n/z^a :=
  Nat.div_le_div_left (Nat.pow_le_pow_right h.z_pos hab) (pow_pos h.z_pos _)

/-- Uniform bound for the two saturation counts and the high-vertex count. -/
private theorem cancel_floor (c e b : ℕ) (hb : b ≤ 1000) :
    c*n*z^e / (n/z^b) ≤ (2*c)*z^(b+e) := by
  apply Nat.div_le_of_le_mul
  calc c*n*z^e ≤ c*(2*(n/z^b)*z^b)*z^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (h.round_up hb))
       _ = _ := by rw [pow_add]; ac_rfl

theorem R_pos : 0 < R n z := h.floor_pos (by decide)
theorem Λ_pos : 0 < Λ n z := h.floor_pos (by decide)
theorem R_le_Λ : R n z ≤ Λ n z := h.floor_mono (by decide)

/-- Both ends may be high, so the sum of their degrees is bounded by `2*m`, not `m`. -/
theorem high_card {ι : Type*} (H : Finset ι) (deg : ι → ℕ)
    (hdeg : ∀ v ∈ H, R n z ≤ deg v) (hm : ∑ v ∈ H, deg v ≤ 2*m) : H.card ≤ 2*m/R n z := by
  apply (Nat.le_div_iff_mul_le h.R_pos).2
  calc H.card * R n z = ∑ _ ∈ H, R n z := by simp
       _ ≤ ∑ v ∈ H, deg v := Finset.sum_le_sum hdeg
       _ ≤ _ := hm

theorem high_bound (hm : m ≤ 4*n*z^42) : 2*m/R n z ≤ z^63 := by
  have h2 : 2*m ≤ 8*n*z^42 := (Nat.mul_le_mul_left 2 hm).trans_eq (by ring)
  exact ((Nat.div_le_div_right h2).trans (h.cancel_floor 8 42 20 (by decide))).trans
    (h.absorb (h.small (by decide)) (by decide))

/-- Pay both the edges inside the high set and one unmatched edge per (hub, part). -/
theorem high_cost {H t : ℕ} (hm : m ≤ 4*n*z^42) (hH : H ≤ 2*m/R n z) (ht : t ≤ 2*z) :
    H^2 + H*t ≤ n := by
  have hh := hH.trans (h.high_bound hm)
  have ht' : t ≤ z^63 := ht.trans <| by simpa only [pow_one] using h.absorb (a := 1) (h.small (by decide : 2 ≤ 10000)) (by decide : 1 < 63)
  have hx : H^2 ≤ z^126 := (Nat.pow_le_pow_left hh 2).trans_eq (pow_mul z 63 2).symm
  have hy : H*t ≤ z^126 := (Nat.mul_le_mul hh ht').trans_eq (pow_add z 63 63).symm
  exact (show H^2+H*t ≤ 2*z^126 by omega).trans <|
    (h.absorb (h.small (by decide)) (by decide : 126 < 127)).trans (h.pow_le (by decide))

/-- Constant color budgets for ordered pairs AND for one high-hub class per part,
plus the splits into bounded-size batches. The extra per-part hub budgets sum to `n`
and are accounted for separately by `batch_sum`. -/
theorem class_cost {t : ℕ} (hm : m ≤ 4*n*z^42) (ht : t ≤ 2*z) :
    (t^2+t)*(2*R n z+1) + 2*m/R n z ≤ n := by
  have ht2 : t^2 ≤ 4*z^2 := (Nat.pow_le_pow_left ht 2).trans_eq (by ring)
  have ht' : t ≤ 2*z^2 := ht.trans (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) _))
  have hcol : (t^2+t)*(2*R n z+1) ≤ n/z := calc
    _ ≤ (6*z^2)*(3*R n z) := Nat.mul_le_mul (by omega) (by have := h.R_pos; omega)
    _ = 18*(n/z^20)*z^2 := by unfold R; ring
    _ ≤ n/z := by simpa only [pow_one] using h.floor_shift (a := 1) (h.small (by decide : 18 ≤ 10000)) (by decide : 2+1 < 20)
  have hh : 2*m/R n z ≤ n/z := (h.high_bound hm).trans <| by simpa only [pow_one] using h.pow_le_floor (by decide : 63+1 ≤ 1000)
  calc _ ≤ 2*(n/z) := by omega
       _ ≤ z*(n/z) := Nat.mul_le_mul_right _ (h.small (by decide))
       _ ≤ n := Nat.mul_div_le n z

/-- Add high-hub class budgets (at most the sum of the orders of the parts).
A separate floor per class is harmless. -/
theorem batch_sum {ι : Type*} (I : Finset ι) (size hub : ι → ℕ) {t : ℕ}
    (hm : m ≤ 4*n*z^42) (ht : t ≤ 2*z) (hc : I.card ≤ t^2+t)
    (hs : ∑ i ∈ I, size i ≤ 2*m) (hu : ∑ i ∈ I, hub i ≤ n) :
    ∑ i ∈ I, (2*R n z+1 + hub i + size i/R n z) ≤ 2*n := by
  have hdiv : ∑ i ∈ I, size i/R n z ≤ 2*m/R n z := by
    apply (Nat.le_div_iff_mul_le h.R_pos).2
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun i _ ↦ Nat.div_mul_le_self (size i) (R n z)).trans hs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  simp only [Nat.cast_id]
  have hcost := h.class_cost hm ht
  have hI := Nat.mul_le_mul_right (2*R n z+1) hc
  omega

/-- Raw number of batches, before charging up to four pieces for each. -/
theorem batch_count {b t : ℕ} (hm : m ≤ 4*n*z^42) (ht : t ≤ 2*z)
    (hb : b ≤ (t^2+t)*(2*R n z+1) + n + 2*m/R n z) : b ≤ 2*n := by
  have := h.class_cost hm ht
  omega

theorem hh_cost {H : ℕ} (hm : m ≤ 4*n*z^42) (hH : H ≤ 2*m/R n z) : H^2 ≤ n := by
  simpa using h.high_cost hm hH (t := 0) (Nat.zero_le _)

/-- Four pieces per batch (including odd leftovers), HH singles, unmatched
hub singles, and the two rich layers with four reserves each. -/
theorem paid_cost {H t b c r : ℕ} (hm : m ≤ 4*n*z^42) (hH : H ≤ 2*m/R n z)
    (ht : t ≤ 2*z) (hb : b ≤ 2*n) (hc : c ≤ H^2+H*t+4*b) (hr : r ≤ 10*n) : c+r ≤ 19*n := by
  have := h.high_cost hm hH ht
  omega

/-- Double the poor catalogue if two ear layers are counted separately. -/
theorem saturation (hm : m ≤ 4*n*z^42) : 2*m*L z/Λ n z ≤ z^58 := by
  have h2 : 2*m*L z ≤ 8*n*z^45 := (Nat.mul_le_mul_right (L z) (Nat.mul_le_mul_left 2 hm)).trans_eq (by unfold L; ring)
  exact ((Nat.div_le_div_right h2).trans (h.cancel_floor 8 45 12 (by decide))).trans
    (h.absorb (h.small (by decide)) (by decide))

/-- All high vertices, all three vertices per ear in a batch, saturated vertices,
and the *whole support* of every earlier path in the batch. -/
theorem forbidden {H : ℕ} (hm : m ≤ 4*n*z^42) (hH : H ≤ 2*m/R n z) :
    H + 3*R n z + 2*m*L z/Λ n z + R n z*(L z+1) ≤ Zcap n z := by
  have h1 := (hH.trans (h.high_bound hm)).trans (h.pow_le_floor (by decide : 63+13 ≤ 1000))
  have h2 : 3*R n z ≤ n/z^13 := h.shrink (h.small (by decide)) (by decide)
  have h3 := (h.saturation hm).trans (h.pow_le_floor (by decide : 58+13 ≤ 1000))
  have hL : L z + 1 ≤ 2*z^3 := by unfold L; have := pow_pos h.z_pos 3; omega
  have h4 : R n z*(L z+1) ≤ n/z^13 := calc
    _ ≤ R n z*(2*z^3) := Nat.mul_le_mul_left _ hL
    _ = 2*(n/z^20)*z^3 := by unfold R; ac_rfl
    _ ≤ n/z^13 := h.floor_shift (h.small (by decide)) (by decide)
  exact (show _ ≤ 4*(n/z^13) by omega).trans (h.shrink (h.small (by decide)) (by decide))

/-- Direct form of the last cardinality input to `RouteBatch.route`. -/
theorem route_cap {H p a b : ℕ} (hm : m ≤ 4*n*z^42) (hH : H ≤ 2*m/R n z)
    (hp : p ≤ H+3*R n z) (ha : a ≤ 2*m) (hb : b ≤ R n z) :
    p + a*L z/Λ n z + b*(L z+1) ≤ Zcap n z :=
  (Nat.add_le_add (Nat.add_le_add hp (Nat.div_le_div_right (Nat.mul_le_mul_right _ ha)))
    (Nat.mul_le_mul_right _ hb)).trans (h.forbidden hm hH)

/-- Includes the oracle's doubled degree allowance AND charges two whole poor passes. -/
theorem safety : Zcap n z + 2*(2*Dcap n z) ≤ n/z^11 := by
  have hR := h.R_le_Λ
  change Λ n z + 2*(2*(2*Λ n z+R n z)) ≤ _
  exact (show _ ≤ 13*Λ n z by omega).trans (h.shrink (h.small (by decide)) (by decide))

theorem dMin_pos : 0 < dMin z := by have hz : (0:ℝ) < z := Nat.cast_pos.mpr h.z_pos; unfold dMin; positivity

theorem dMin_le_one : dMin z ≤ 1 := by
  have hz : (1:ℝ) ≤ z := by exact_mod_cast h.z_pos
  have hz2 : (1:ℝ) ≤ (z:ℝ)^2 := one_le_pow₀ hz
  unfold dMin
  apply (div_le_iff₀ (by positivity)).2
  linarith

/-- Even an initial density weakened to `1/(8z)` may be halved. -/
theorem dMin_le_half_weak : dMin z ≤ ((1:ℝ)/(8*(z:ℝ)))/2 := by
  have hz : (0:ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have hz2 : (z:ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) z
  unfold dMin
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem dMin_le_half_partDensity : dMin z ≤ partDensity z / 2 := by
  have hz : (0:ℝ) < z := Nat.cast_pos.mpr h.z_pos
  exact h.dMin_le_half_weak.trans (by unfold partDensity; gcongr; linarith)

/-- The order/count consequences of `cutDensePartition_with_count`, given a
lower bound for its common expression `q = minDeg - d*n`. -/
theorem part_sizes {u t : ℕ} {q : ℝ} (hq : (n:ℝ)/(2*(z:ℝ)) ≤ q)
    (hu : q ≤ u) (ht : (t:ℝ)*q ≤ n) : n ≤ 2*z*u ∧ t ≤ 2*z := by
  have hz : (0:ℝ) < 2*(z:ℝ) := by have := Nat.cast_pos (α := ℝ) |>.2 h.z_pos; positivity
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.n_pos
  have hu' := (div_le_iff₀ hz).1 (hq.trans hu)
  rw [mul_comm] at hu'
  refine ⟨by exact_mod_cast hu', ?_⟩
  have ht' := (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) t)).trans ht
  rw [mul_div_assoc', div_le_iff₀ hz, mul_comm (n:ℝ)] at ht'
  exact_mod_cast (mul_le_mul_iff_left₀ hn).1 ht'

/-- If the degree promise itself was rounded down, use initial density
`1/(8z)` instead of `1/(2z)`. This avoids losing a vertex to the floor. -/
theorem part_margin_floor {deg : ℕ} {d : ℝ} (hg : n/z ≤ deg) (hd : d ≤ 1/(8*(z:ℝ))) :
    (n:ℝ)/(2*(z:ℝ)) ≤ deg-d*(n:ℝ) := by
  have hz : (0:ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have hq : 2 ≤ n/z := (h.small (by decide)).trans <| by simpa only [pow_one] using h.pow_le_floor (by decide : 1+1 ≤ 1000)
  have hn' : 5*n ≤ z*(8*deg) := calc
    _ ≤ 5*(z*(n/z+1)) := Nat.mul_le_mul_left 5 (Nat.lt_mul_div_succ n h.z_pos).le
    _ = z*(5*(n/z+1)) := by ac_rfl
    _ ≤ z*(8*deg) := Nat.mul_le_mul_left _ (by omega)
  have hn'' : 5*(n:ℝ) ≤ (z:ℝ)*(8*(deg:ℝ)) := by exact_mod_cast hn'
  apply (div_le_iff₀ (by positivity)).2
  have hd' := (le_div_iff₀ (by positivity : 0 < 8*(z:ℝ))).1 hd
  nlinarith only [hn'', mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) n)]

/-- Without a floor loss the natural partition density is `1/(2z)`. -/
theorem part_margin {d : ℝ} (hd : d ≤ partDensity z) :
    (n:ℝ)/(2*(z:ℝ)) ≤ (n:ℝ)/(z:ℝ) - d*(n:ℝ) := by
  have hz : (0:ℝ) < z := Nat.cast_pos.mpr h.z_pos
  calc _ = (n:ℝ)/(z:ℝ) - partDensity z*(n:ℝ) := by unfold partDensity; field_simp; ring
       _ ≤ _ := sub_le_sub_left (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)) _

private theorem ceil_bound {d : ℝ} (hd : dMin z ≤ d) : ⌈8 / d⌉₊ ≤ 128*z^2 := Nat.ceil_le.mpr <| calc
  (8:ℝ)/d ≤ 8/dMin z := div_le_div_of_nonneg_left (by norm_num) h.dMin_pos hd
  _ = ↑(128*z^2 : ℕ) := by push_cast; simp only [dMin, div_div_eq_mul_div, div_one]; ring

/-- Includes the extra two edges used in each rich-chain length calculation. -/
theorem local_length {d : ℝ} (hd : dMin z ≤ d) : 2*⌈8 / d⌉₊ + 4 ≤ L z := calc
  _ ≤ 260*z^2 := by have := h.ceil_bound hd; have := pow_pos h.z_pos 2; omega
  _ ≤ _ := h.absorb (h.small (by decide)) (by decide : 2 < 3)

theorem oracle_length {d : ℝ} (hd : dMin z ≤ d) : 2*⌈8 / d⌉₊ + 2 ≤ L z := by have := h.local_length hd; omega

/-- Exact lower bound for every robust-router test at the weakest admitted density. -/
theorem test_lower_real {u d : ℝ} (hu : (n:ℝ) ≤ 2*(z:ℝ)*u) (hd : dMin z ≤ d) :
    (n:ℝ)/(2048*(z:ℝ)^5) ≤ d^2*u/4 := by
  have hz : (0:ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have hu0 := (mul_pos_iff_of_pos_left (by positivity : 0 < 2*(z:ℝ))).mp ((Nat.cast_pos.mpr h.n_pos).trans_le hu)
  calc _ ≤ (dMin z)^2*u/4 := by
         apply (div_le_iff₀ (by positivity)).2
         calc (n:ℝ) ≤ 2*z*u := hu
              _ = _ := by unfold dMin; field_simp; ring
       _ ≤ _ := by gcongr; exact h.dMin_pos.le

private theorem test_lower_strict {u d : ℝ} (hu : (n:ℝ) ≤ 2*(z:ℝ)*u) (hd : dMin z ≤ d) :
    (n:ℝ)/(z:ℝ)^6 < d^2*u/4 := by
  have hz : (0:ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have hc : (2048:ℝ) < z := by exact_mod_cast ((by decide : 2048 < 10000).trans_le h.large)
  apply lt_of_lt_of_le _ (h.test_lower_real hu hd)
  apply div_lt_div_of_pos_left (Nat.cast_pos.mpr h.n_pos) (by positivity)
  rw [show (z:ℝ)^6 = z*(z:ℝ)^5 from pow_succ' _ 5]
  exact mul_lt_mul_of_pos_right hc (pow_pos hz _)

/-- Literal strict room bound for arbitrary real lower cluster order, with up to
TWO sets of used edges, each of maximum degree `2*Λ+R`. -/
theorem oracle_room_real {u d : ℝ} (hu : (n:ℝ) ≤ 2*(z:ℝ)*u) (hd : dMin z ≤ d) :
    ((Zcap n z + 2*(2*Dcap n z) : ℕ) : ℝ) < d^2*u/4 := by
  calc _ ≤ ↑(n/z^6) := by exact_mod_cast h.safety.trans (h.floor_mono (by decide : 6 ≤ 11))
       _ ≤ (n:ℝ)/(z:ℝ)^6 := by rw [← Nat.cast_pow]; exact Nat.cast_div_le
       _ < _ := h.test_lower_strict hu hd

/-- Convenience version that accepts the caps actually passed to `cutDense_oracle`. -/
theorem oracle_room_of_le {u Z D : ℕ} {d : ℝ} (hu : n ≤ 2*z*u) (hd : dMin z ≤ d)
    (hZ : Z ≤ Zcap n z) (hD : D ≤ 2*Dcap n z) : ((Z+2*D : ℕ):ℝ) < d^2*(u:ℝ)/4 :=
  (Nat.cast_le.mpr (Nat.add_le_add hZ (Nat.mul_le_mul_left 2 hD))).trans_lt
    (h.oracle_room_real (by exact_mod_cast hu) hd)

theorem oracle_room {u : ℕ} {d : ℝ} (hu : n ≤ 2*z*u) (hd : dMin z ≤ d) :
    ((Zcap n z+2*Dcap n z:ℕ):ℝ) < d^2*(u:ℝ)/4 :=
  h.oracle_room_of_le hu hd le_rfl (by omega)

theorem cluster_two {u : ℕ} (hu : n ≤ 2*z*u) : 2 ≤ u := by
  apply Nat.le_of_mul_le_mul_left (c := 2*z) _ (Nat.mul_pos (by decide) h.z_pos)
  calc 2*z*2 = 4*z^1 := by rw [pow_one]; omega
       _ ≤ z^2 := h.absorb (h.small (by decide)) (by decide)
       _ ≤ n := h.pow_le (by decide)
       _ ≤ _ := hu

/-- Numerical hypothesis for preserving half of the cut density after deleting
edges, even if two entire poor passes are charged. -/
theorem delete_margin {u : ℕ} {d : ℝ} (hu : n ≤ 2*z*u) (hd : dMin z ≤ d) :
    4*((2*Dcap n z : ℕ):ℝ) ≤ d*(u:ℝ) := by
  have hor := h.oracle_room_of_le (Z := 0) (D := 2*Dcap n z) hu (le_refl (dMin z)) (Nat.zero_le _) le_rfl
  simp only [zero_add, Nat.cast_mul, Nat.cast_ofNat] at hor ⊢
  have hsq : (dMin z)^2 ≤ dMin z := by simpa only [sq, one_mul] using mul_le_mul_of_nonneg_right h.dMin_le_one h.dMin_pos.le
  have hscale := mul_le_mul_of_nonneg_right (hsq.trans hd) (Nat.cast_nonneg (α := ℝ) u)
  linarith only [hor, hscale, Nat.cast_nonneg (α := ℝ) (Dcap n z)]

end Hyp

/-! ## Edge deletion and cut density

`DenseOn` is merely the unfolded ordered-cut predicate: the following results
can be used with `EG.CutDense`/`EG.degreeOn` by definitional equality. `H`
need bound only losses *within* `S`, not all losses in the ambient graph. -/

section Cut
open Finset
variable {V : Type*} [DecidableEq V]

abbrev DenseOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (d : ℝ) : Prop :=
  ∀ A ⊆ S, d * (A.card : ℝ) * ((S \ A).card : ℝ) ≤ (Rel.interedges G.Adj A (S \ A)).card

omit [DecidableEq V] in
private theorem loss_le_rows (H : SimpleGraph V) [DecidableRel H.Adj] {A B S : Finset V}
    {D : ℕ} (hA : A ⊆ S) (hB : B ⊆ S) (hdeg : ∀ v ∈ S, (S.filter (H.Adj v)).card ≤ D) :
    (Rel.interedges H.Adj A B).card ≤ A.card * D := by
  calc _ = ∑ v ∈ A, (B.filter (H.Adj v)).card := by simp only [Rel.interedges, card_filter, sum_product]
       _ ≤ ∑ _ ∈ A, D := sum_le_sum fun v hv ↦ (card_le_card (filter_subset_filter _ hB)).trans (hdeg v (hA hv))
       _ = _ := by simp

/-- Edge deletions of maximum degree `D` cost at most `D` times the size of the
*smaller* shore. Thus `4D ≤ d|S|` preserves density `d/2`. `K` need not literally
be `G \ H`; an edgewise covering on just `S` suffices. -/
theorem cutDense_half_of_cover (G K H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj]
    [DecidableRel H.Adj] {S : Finset V} {d : ℝ} {D : ℕ} (hdense : DenseOn G S d) (hd : 0 ≤ d)
    (hcover : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → K.Adj x y ∨ H.Adj x y)
    (hdeg : ∀ v ∈ S, (S.filter (H.Adj v)).card ≤ D) (hsmall : 4*(D:ℝ) ≤ d*(S.card:ℝ)) :
    DenseOn K S (d/2) := by
  intro A hA
  let B := S \ A
  have hB : B ⊆ S := sdiff_subset
  have hc : Rel.interedges G.Adj A B ⊆ Rel.interedges K.Adj A B ∪ Rel.interedges H.Adj A B := by
    intro e he
    obtain ⟨ha, hb, hg⟩ := Rel.mem_interedges_iff.mp he
    rcases hcover _ (hA ha) _ (hB hb) hg with hk | hh
    · exact mem_union_left _ (Rel.mem_interedges_iff.mpr ⟨ha, hb, hk⟩)
    · exact mem_union_right _ (Rel.mem_interedges_iff.mpr ⟨ha, hb, hh⟩)
  have hcut := (hdense A hA).trans (Nat.cast_le (α := ℝ) |>.2 ((card_le_card hc).trans (card_union_le _ _)))
  rw [Nat.cast_add] at hcut
  change d*A.card*B.card ≤ ((Rel.interedges K.Adj A B).card:ℝ) + (Rel.interedges H.Adj A B).card at hcut
  change (d/2)*A.card*B.card ≤ ((Rel.interedges K.Adj A B).card:ℝ)
  have hsum : (A.card : ℝ) + B.card = S.card := by change _ + ((S \ A).card : ℝ) = _; rw [cast_card_sdiff hA]; ring
  rw [← hsum] at hsmall
  rcases le_total (A.card:ℝ) B.card with hab | hba
  · have hD : (D:ℝ) ≤ d*B.card/2 := by nlinarith only [hsmall, mul_le_mul_of_nonneg_left hab hd]
    have hrow : ((Rel.interedges H.Adj A B).card:ℝ) ≤ (A.card:ℝ)*D := by exact_mod_cast loss_le_rows H hA hB hdeg
    nlinarith only [hcut, hrow, mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) A.card)]
  · have hD : (D:ℝ) ≤ d*A.card/2 := by nlinarith only [hsmall, mul_le_mul_of_nonneg_left hba hd]
    have hcol : ((Rel.interedges H.Adj A B).card:ℝ) ≤ (B.card:ℝ)*D := by
      have := H.symm
      rw [Rel.card_interedges_comm (r := H.Adj) A B]
      exact_mod_cast loss_le_rows H hB hA hdeg
    nlinarith only [hcut, hcol, mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) B.card)]

/-- Scale-specialized version, phrased in terms of the actual residual graph. -/
theorem Hyp.retain_cut (h : Hyp n z) (G K H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel K.Adj]
    [DecidableRel H.Adj] {S : Finset V} {d : ℝ} (hu : n ≤ 2*z*S.card) (hd : dMin z ≤ d)
    (hdense : DenseOn G S d) (hcover : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → K.Adj x y ∨ H.Adj x y)
    (hdeg : ∀ v ∈ S, (S.filter (H.Adj v)).card ≤ 2*Dcap n z) : DenseOn K S (d/2) :=
  cutDense_half_of_cover G K H hdense (h.dMin_pos.le.trans hd) hcover hdeg (h.delete_margin hu hd)

theorem Hyp.retain_sdiff (h : Hyp n z) (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {S : Finset V} {d : ℝ} (hu : n ≤ 2*z*S.card) (hd : dMin z ≤ d) (hdense : DenseOn G S d)
    (hdeg : ∀ v ∈ S, (S.filter (H.Adj v)).card ≤ 2*Dcap n z) : DenseOn (G \ H) S (d/2) := by
  apply h.retain_cut G (G \ H) H hu hd hdense _ hdeg
  intro x _ y _ hg
  by_cases hxy : H.Adj x y
  · exact Or.inr hxy
  · exact Or.inl ((SimpleGraph.sdiff_adj G H x y).2 ⟨hg, hxy⟩)

end Cut

/-! ## Rich routing and use of the sampled cardinalities -/

namespace Hyp
variable (h : Hyp n z)
include h

theorem T_pos : 0 < T z := pow_pos h.z_pos _
theorem Λ'_pos : 0 < Λ' n z := h.floor_pos (by decide)
theorem minHit_pos : 0 < minHit n z := h.floor_pos (by decide)

/-- Entire chain of local routes and bridges, not just one local route. -/
theorem rich_length {d : ℝ} {t : ℕ} (ht : t ≤ 2*z) (hd : dMin z ≤ d) :
    (t+1)*(2*⌈8 / d⌉₊+4) ≤ len z := calc
  _ ≤ (3*z)*z^3 := Nat.mul_le_mul (by have := h.z_pos; omega) (h.local_length hd)
  _ = 3*z^4 := by ring
  _ ≤ _ := h.absorb (h.small (by decide)) (by decide : 4 < 5)

theorem rich_Z (a : ℕ) : a*M n z/Λ' n z ≤ (2*a)*z^21 := by
  simpa only [M, len, Λ', Nat.mul_assoc] using h.cancel_floor a 5 16 (by decide)

theorem z0_bound : z0 n z ≤ z^22 := (by simpa only [one_mul, mul_one, z0] using h.rich_Z 1 : z0 n z ≤ 2*z^21).trans
  (h.absorb (h.small (by decide)) (by decide))

/-- If allocating the two layers separately, their *total* saturated-vertex bound
and their *total* maximum degree still fit strictly in one sampled test. -/
theorem rich_room_two : 2*M n z/Λ' n z + 2*(2*d0 n z) < minHit n z := by
  have hs : 2*M n z/Λ' n z ≤ n/z^8 := ((h.rich_Z 2).trans (h.absorb (h.small (by decide)) (by decide : 21 < 22))).trans
    (h.pow_le_floor (by decide))
  have hT : T z ≤ Λ' n z := h.pow_le_floor (by decide)
  have hΛ : Λ' n z ≤ n/z^8 := h.floor_mono (by decide)
  have hq := h.floor_pos (by decide : 8 ≤ 1000)
  calc _ < 14*(n/z^8) := by unfold d0; omega
       _ ≤ _ := h.shrink (h.small (by decide)) (by decide)

omit h in
private theorem z0_le_double : z0 n z ≤ 2*M n z/Λ' n z := Nat.div_le_div_right (by omega)

theorem rich_room : z0 n z + 2*d0 n z < minHit n z := by
  have := h.rich_room_two
  have := z0_le_double (n := n) (z := z)
  omega

/-- The actual parameters need not be the universal caps. -/
theorem rich_room_of_le {Z D a ℓ : ℕ} (ha : a ≤ 2*n) (hl : ℓ ≤ len z)
    (hZ : Z ≤ a*ℓ/Λ' n z) (hD : D ≤ 2*d0 n z) : Z+2*D < minHit n z := by
  have hm : a*ℓ ≤ 2*M n z := (Nat.mul_le_mul ha hl).trans_eq (Nat.mul_assoc ..)
  exact (Nat.add_le_add (hZ.trans (Nat.div_le_div_right hm)) (Nat.mul_le_mul_left 2 hD)).trans_lt h.rich_room_two

/-- Includes all four reserves into each of two pools, the incoming loads, and
capacity rejections at full target vertices. The division is *after* `8*n`. -/
theorem entrance_room : 12 + 8*n/T z + T z ≤ minHit n z := by
  have hz : 12 ≤ n/z^8 := (h.small (by decide)).trans <| by simpa only [pow_one] using h.pow_le_floor (by decide : 1+8 ≤ 1000)
  have hT : T z ≤ n/z^8 := h.pow_le_floor (by decide)
  have hload : 8*n/T z ≤ 16*(n/z^8) := by
    apply Nat.div_le_of_le_mul
    calc 8*n ≤ 8*(2*(n/z^8)*z^8) := Nat.mul_le_mul_left 8 (h.round_up (by decide))
         _ = _ := by unfold T; ring
  exact (show _ ≤ 18*(n/z^8) by omega).trans (h.shrink (h.small (by decide)) (by decide))

/-- Form of `choosePoolEntrances` before simplifying the cardinality of the pool-index set. -/
theorem entrance_room' {j : ℕ} (hj : j ≤ 2) : 4 + n*j*4/T z + T z + j*4 ≤ minHit n z := by
  have hnum : n*j*4 ≤ 8*n := (Nat.mul_le_mul_right 4 (Nat.mul_le_mul_left n hj)).trans_eq (by ring)
  have hdiv := Nat.div_le_div_right (c := T z) hnum
  have := h.entrance_room
  omega

/-- Clear the density and order denominators in a router test cardinality bound. -/
theorem test_mass {u f : ℕ} {d : ℝ} (hu : n ≤ 2*z*u) (hd : dMin z ≤ d) (hf : d^2*(u:ℝ)/4 ≤ f) :
    n ≤ (2048*z^5)*f := by
  have hz : (0:ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have hf' := (h.test_lower_real (by exact_mod_cast hu) hd).trans hf
  have hr := (div_le_iff₀ (by positivity : 0 < 2048*(z:ℝ)^5)).1 hf'
  rw [mul_comm] at hr
  exact_mod_cast hr

theorem test_floor {u f : ℕ} {d : ℝ} (hu : n ≤ 2*z*u) (hd : dMin z ≤ d) (hf : d^2*(u:ℝ)/4 ≤ f) :
    n/z^6 ≤ f := Nat.div_le_of_le_mul <| (h.test_mass hu hd hf).trans <| Nat.mul_le_mul_right _ (h.absorb (h.small (by decide)) (by decide))

theorem test_sqrt {u f : ℕ} {d : ℝ} (hu : n ≤ 2*z*u) (hd : dMin z ≤ d) (hf : d^2*(u:ℝ)/4 ≤ f) :
    n.sqrt ≤ f := by
  have h₁ : n ≤ z^6*f := (h.test_mass hu hd hf).trans (Nat.mul_le_mul_right _ (h.absorb (h.small (by decide)) (by decide)))
  have h₂ : z^6 ≤ f := (h.pow_le_floor (by decide : 6+6 ≤ 1000)).trans (h.test_floor hu hd hf)
  simpa only [Nat.sqrt_eq] using Nat.sqrt_le_sqrt (h₁.trans (Nat.mul_le_mul_right f h₂))

/-- Literal hit inequality from `sample_rich` or `sample_with_edge_budget`. -/
theorem retained_hit {u f b k : ℕ} {d : ℝ} (hu : n ≤ 2*z*u) (hd : dMin z ≤ d)
    (hf : d^2*(u:ℝ)/4 ≤ f) (hkz : k ≤ z) (hit : f ≤ (2*k)*b) : minHit n z ≤ b := by
  apply Nat.div_le_of_le_mul
  calc n ≤ (2048*z^5)*f := h.test_mass hu hd hf
       _ ≤ (2048*z^5)*((2*z)*b) := Nat.mul_le_mul_left _ (hit.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hkz)))
       _ = (4096*z^6)*b := by ring
       _ ≤ z^7*b := Nat.mul_le_mul_right _ (h.absorb (h.small (by decide)) (by decide))

/-- End-to-end inputs to a pool router and to entrance selection for this test. -/
theorem local_room_of_hit {u f b k : ℕ} {d : ℝ} (hu : n ≤ 2*z*u) (hd : dMin z ≤ d)
    (hf : d^2*(u:ℝ)/4 ≤ f) (hkz : k ≤ z) (hit : f ≤ (2*k)*b) :
    z0 n z+2*d0 n z < b ∧ 12+8*n/T z+T z ≤ b :=
  let hb := h.retained_hit hu hd hf hkz hit
  ⟨h.rich_room.trans_le hb, h.entrance_room.trans hb⟩

/-- At the intended post-cleanup density `1/(16z)` or higher, even the
stronger threshold `(n/z^5)/(2*k)` is beaten strictly. -/
theorem strong_hit {u f b k : ℕ} {d : ℝ} (hu : n ≤ 2*z*u) (hd : (1:ℝ)/(16*(z:ℝ)) ≤ d)
    (hf : d^2*(u:ℝ)/4 ≤ f) (hk : 0 < k) (hit : f ≤ (2*k)*b) : n/z^5/(2*k) < b := by
  have hz : (0:ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.n_pos
  have hu' : (n:ℝ) ≤ 2*(z:ℝ)*(u:ℝ) := by exact_mod_cast hu
  have hpow : (2048:ℝ)*(z:ℝ)^3 < (z:ℝ)^5 := by
    have hc : (2048:ℝ) < z := by exact_mod_cast ((by decide : 2048 < 10000).trans_le h.large)
    calc _ < (z:ℝ)*z^3 := mul_lt_mul_of_pos_right hc (pow_pos hz _)
         _ = (z:ℝ)^4 := (pow_succ' _ 3).symm
         _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right h.z_pos (by decide : 4 ≤ 5)
  have hlt : ((n/z^5:ℕ):ℝ) < f := calc
    _ ≤ (n:ℝ)/(z:ℝ)^5 := by rw [← Nat.cast_pow]; exact Nat.cast_div_le
    _ < (n:ℝ)/(2048*(z:ℝ)^3) := div_lt_div_of_pos_left hn (by positivity) hpow
    _ ≤ (1/(16*(z:ℝ)))^2*(u:ℝ)/4 := by
      apply (div_le_iff₀ (by positivity)).2
      calc (n:ℝ) ≤ 2*(z:ℝ)*(u:ℝ) := hu'
           _ = _ := by field_simp; ring
    _ ≤ d^2*(u:ℝ)/4 := by gcongr
    _ ≤ _ := hf
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) hk)).2
  exact (Nat.cast_lt.mp hlt).trans_le (hit.trans_eq (mul_comm ..))

private theorem bridge_cost_two : 2*n*(2*M n z/Λ' n z) + 2*(2*M n z) ≤ n*z^22 := by
  have h5 : z^5 ≤ z^21 := Nat.pow_le_pow_right h.z_pos (by decide)
  calc _ ≤ 2*n*(4*z^21) + 2*(2*(n*z^21)) := Nat.add_le_add (Nat.mul_le_mul_left _ (h.rich_Z 2))
         (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left n h5)))
       _ = n*(12*z^21) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (h.absorb (h.small (by decide)) (by decide))

/-- Strict even with Nat.div on the right. Uses `0 < k`, since Nat.div by 0 is 0. -/
theorem bridge_floor_two {k : ℕ} (hk : 0 < k) (hkz : k ≤ z) :
    2*n*(2*M n z/Λ' n z)+2*(2*M n z) < n*z^40/(8*k^2) := by
  have he : 2*(n*z^22) ≤ n*z^40/(8*k^2) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    calc _ ≤ 2*(n*z^22)*(8*z^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hkz 2))
         _ = n*(16*z^24) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (h.absorb (h.small (by decide)) (by decide))
  exact h.bridge_cost_two.trans_lt <| lt_of_lt_of_le (by have := Nat.mul_pos h.n_pos (pow_pos h.z_pos 22); omega) he

theorem bridge_floor {k : ℕ} (hk : 0 < k) (hkz : k ≤ z) :
    2*n*z0 n z+2*M n z < n*z^40/(8*k^2) :=
  (Nat.add_le_add (Nat.mul_le_mul_left _ (z0_le_double (n := n) (z := z))) (by omega)).trans_lt (h.bridge_floor_two hk hkz)

/-- From an original rich cut and the sampler's factor `8*k^2` to the exact
strict bridge input of `Rich.oracle_of_clusters`. -/
theorem bridge_of_hit {k orig kept : ℕ} (hk : 0 < k) (hkz : k ≤ z)
    (hrich : n*z^40 ≤ orig) (hit : orig ≤ (8*k^2)*kept) : 2*n*z0 n z+2*M n z < kept :=
  (h.bridge_floor hk hkz).trans_le (Nat.div_le_of_le_mul (hrich.trans hit))

theorem bridge_of_hit_two {k orig kept Z A : ℕ} (hk : 0 < k) (hkz : k ≤ z)
    (hrich : n*z^40 ≤ orig) (hit : orig ≤ (8*k^2)*kept) (hZ : Z ≤ 2*M n z/Λ' n z) (hA : A ≤ 2*M n z) :
    2*n*Z+2*A < kept :=
  (Nat.add_le_add (Nat.mul_le_mul_left _ hZ) (Nat.mul_le_mul_left _ hA)).trans_lt
    ((h.bridge_floor_two hk hkz).trans_le (Nat.div_le_of_le_mul (hrich.trans hit)))

/-- Number of local tests allowed by `sample_rich`, using only the coarsest possible
union bound for the part families. No extra tests needed for entrances. -/
theorem tests_budget {t : ℕ} (ht : t ≤ 2*z) : t*(2*n^2) ≤ n^5 := by
  have hn : 2 ≤ n := (h.small (by decide)).trans (by simpa only [pow_one] using h.pow_le (by decide : 1 ≤ 1000))
  have hzt : 2*z ≤ n := (by simpa only [pow_one] using h.absorb (a := 1) (h.small (by decide : 2 ≤ 10000)) (by decide : 1 < 2) : 2*z ≤ z^2).trans (h.pow_le (by decide))
  calc _ ≤ n*(n*n^2) := Nat.mul_le_mul (ht.trans hzt) (Nat.mul_le_mul_right _ hn)
       _ = n^4 := by ring
       _ ≤ _ := Nat.pow_le_pow_right h.n_pos (by decide)

theorem tests_card {ι α : Type*} [DecidableEq α] (I : Finset ι) (Fs : ι → Finset α) (order : ι → ℕ)
    (ht : I.card ≤ 2*z) (hs : ∀ i ∈ I, order i ≤ n) (hF : ∀ i ∈ I, (Fs i).card ≤ 2*(order i)^2) :
    (I.biUnion Fs).card ≤ n^5 := calc
  _ ≤ ∑ i ∈ I, (Fs i).card := Finset.card_biUnion_le
  _ ≤ ∑ _ ∈ I, 2*n^2 := Finset.sum_le_sum fun i hi ↦ (hF i hi).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hs i hi) 2))
  _ = I.card*(2*n^2) := by simp
  _ ≤ _ := h.tests_budget ht

omit h in
theorem rich_pairs {a t : ℕ} (ha : a ≤ t^2) (ht : t ≤ 2*z) : a ≤ 4*z^2 :=
  (ha.trans (Nat.pow_le_pow_left ht 2)).trans_eq (by ring)

end Hyp

/-- The real retained fraction; unlike a strict bound on the *floor*, this
also records the undiminished `1/(8k²)` sampler guarantee. -/
theorem bridge_fraction {k orig kept : ℕ} (hk : 0 < k) (hrich : n*z^40 ≤ orig)
    (hit : orig ≤ (8*k^2)*kept) : (n:ℝ)*(z:ℝ)^40/(8*(k:ℝ)^2) ≤ kept := by
  apply (div_le_iff₀ (by positivity)).2
  exact_mod_cast (hrich.trans (hit.trans_eq (mul_comm ..)))

section TestFamily
open Finset
variable {V : Type*} [DecidableEq V] {S : Finset V}

/-- Combine the families from `poolRouter`. The partition may live in an infinite
ambient type, and different part families may have tests in common. -/
theorem Hyp.poolTests (h : Hyp S.card z) (P : Finpartition S) (Fs : Finset V → Finset (Finset V))
    {d : ℝ} (ht : P.parts.card ≤ 2*z) (hu : ∀ C ∈ P.parts, S.card ≤ 2*z*C.card) (hd : dMin z ≤ d)
    (hnum : ∀ C ∈ P.parts, (Fs C).card ≤ 2*C.card^2)
    (hf : ∀ C ∈ P.parts, ∀ A ∈ Fs C, A ⊆ C ∧ d^2*(C.card:ℝ)/4 ≤ A.card) :
    (P.parts.biUnion Fs).card ≤ S.card^5 ∧ ∀ A ∈ P.parts.biUnion Fs, A ⊆ S ∧ S.card.sqrt ≤ A.card := by
  refine ⟨h.tests_card _ Fs card ht (fun C hC ↦ card_le_card (P.subset hC)) hnum, ?_⟩
  intro A hA
  obtain ⟨C,hC,hAC⟩ := mem_biUnion.mp hA
  obtain ⟨hsub,hsize⟩ := hf C hC A hAC
  exact ⟨hsub.trans (P.subset hC), h.test_sqrt (hu C hC) hd hsize⟩

/-- Use a hit in the whole pool for the local router on the cluster slice. -/
theorem Hyp.slice_hit (h : Hyp n z) {C A B : Finset V} {d : ℝ} {k : ℕ} (hu : n ≤ 2*z*C.card)
    (hd : dMin z ≤ d) (hf : d^2*(C.card:ℝ)/4 ≤ A.card) (hs : A ⊆ C) (hkz : k ≤ z)
    (hit : A.card ≤ (2*k)*(A ∩ B).card) : minHit n z ≤ (A ∩ (C ∩ B)).card := by
  rw [← inter_assoc, inter_eq_left.mpr hs]
  exact h.retained_hit hu hd hf hkz hit

/-- Entrance-degree form: no graph or finiteness hypotheses other than the local
neighbor test. By `Finset.filter_inter`, the sampled set is exactly the needed one. -/
theorem Hyp.entrance_of_hit (h : Hyp n z) {C B : Finset V} (p : V → Prop) [DecidablePred p]
    {d : ℝ} {k j : ℕ} (hu : n ≤ 2*z*C.card) (hd : dMin z ≤ d) (hf : d^2*(C.card:ℝ)/4 ≤ (C.filter p).card)
    (hkz : k ≤ z) (hit : (C.filter p).card ≤ (2*k)*(C.filter p ∩ B).card) (hj : j ≤ 2) :
    4+n*j*4/T z+T z+j*4 ≤ ((C ∩ B).filter p).card := by
  rw [← filter_inter]
  exact (h.entrance_room' hj).trans (h.retained_hit hu hd hf hkz hit)

end TestFamily

/-! ## Explicit finite inputs to the first-moment sampler

The abstract `sample_rich` theorem may use a large-order cutoff depending on
`k`. These estimates alternatively supply the hypotheses of the underlying
`sample_with_edge_budget` *directly*, for every `n,z` above our scale. This is
important if `k` varies: no unspecified constant, and no comparison of `log n`
with `z`, is needed. `rate` unfolds to `EG.twoPoolsRate`. -/

noncomputable abbrev rate (k : ℕ) : ℝ := 1 - (1 / (2 * (k : ℝ)))^2

private theorem rate_nonneg {k : ℕ} (hk : 0 < k) : 0 ≤ rate k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he : 1 / (2*(k:ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  exact sub_nonneg.mpr (pow_le_one₀ (by positivity) he)

/-- A single block of Bernoulli decay, before taking the sixteenth power. -/
private theorem block_decay {k : ℕ} (hk : 0 < k) (w : ℕ) : (w:ℝ)*(rate k)^w ≤ (2*(k:ℝ))^2 := by
  let δ : ℝ := (1/(2*(k:ℝ)))^2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hr := rate_nonneg hk
  have hone : (1+δ)*(rate k) ≤ 1 := by change (1+δ)*(1-δ) ≤ 1; nlinarith only [sq_nonneg δ]
  have hrw := pow_nonneg hr w
  have hb : (1+(w:ℝ)*δ)*(rate k)^w ≤ 1 := calc
    _ ≤ (1+δ)^w*(rate k)^w := mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by linarith only [hδ]) w) hrw
    _ = ((1+δ)*(rate k))^w := (mul_pow ..).symm
    _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith only [hδ]) hr) hone
  apply (mul_le_mul_iff_left₀ hδ).mp
  calc _ ≤ 1 := by nlinarith only [hrw, hb]
       _ = (2*(k:ℝ))^2*δ := by dsimp [δ]; field_simp

namespace Hyp
variable (h : Hyp n z)
include h

/-- The external-test sum of `Pools.sample_with_edge_budget`, not just an
asymptotic small-o estimate. A `sqrt n`-sized test contains 16 full blocks of
`w = sqrt n / 16`. Since `n ≤ (32w)^2`, the block bound raised to power 16
pays for all `k*n^5` failures. -/
theorem sampler_sum {V : Type*} (F : Finset (Finset V)) {k : ℕ} (hk : 0 < k) (hkz : k ≤ z)
    (hnF : F.card ≤ n^5) (hF : ∀ A ∈ F, n.sqrt ≤ A.card) :
    (∑ A ∈ F, (k:ℝ)*(rate k)^A.card) < 1/2 := by
  let w := n.sqrt/16
  have h16 : 16 ≤ n.sqrt := Nat.le_sqrt'.2 <| (Nat.pow_le_pow_left (h.small (by decide)) 2).trans (h.pow_le (by decide))
  have hw : 0 < w := Nat.div_pos h16 (by decide)
  have hw16 : 16*w ≤ n.sqrt := Nat.mul_div_le ..
  have hs : n.sqrt+1 ≤ 32*w := by
    have hx := Nat.lt_mul_div_succ n.sqrt (by decide : 0 < 16)
    change n.sqrt < 16*(w+1) at hx
    omega
  have hn32 : n ≤ (32*w)^2 := (Nat.le_succ _).trans ((Nat.succ_le_succ_sqrt' n).trans (Nat.pow_le_pow_left hs 2))
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr h.n_pos
  have hr := rate_nonneg hk
  have hr1 : rate k ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hcoef : 32*(2*(k:ℝ))^2 ≤ (z:ℝ)^3 := by
    exact_mod_cast (show 32*(2*k)^2 ≤ z^3 from calc
      32*(2*k)^2 ≤ 32*(2*z)^2 := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hkz) 2)
      _ = 128*z^2 := by ring
      _ ≤ _ := h.absorb (h.small (by decide)) (by decide))
  have hblock : (32*(w:ℝ))*(rate k)^w ≤ (z:ℝ)^3 := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (block_decay hk w) (by norm_num : (0:ℝ) ≤ 32)).trans hcoef
  have hn32' : (n:ℝ) ≤ (32*(w:ℝ))^2 := by exact_mod_cast hn32
  have hpair : (n:ℝ)*(rate k)^(w*2) ≤ (z:ℝ)^6 := calc
    _ ≤ (32*(w:ℝ))^2*(rate k)^(w*2) := mul_le_mul_of_nonneg_right hn32' (pow_nonneg hr _)
    _ = ((32*(w:ℝ))*(rate k)^w)^2 := by rw [pow_mul]; ring
    _ ≤ ((z:ℝ)^3)^2 := pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg hr _)) hblock 2
    _ = _ := (pow_mul (z:ℝ) 3 2).symm
  have hmass : (n:ℝ)^8*(rate k)^(16*w) ≤ (z:ℝ)^48 := calc
    _ = ((n:ℝ)*(rate k)^(w*2))^8 := by rw [mul_pow, ← pow_mul]; congr 2; omega
    _ ≤ ((z:ℝ)^6)^8 := pow_le_pow_left₀ (mul_nonneg hnR.le (pow_nonneg hr _)) hpair 8
    _ = _ := (pow_mul (z:ℝ) 6 8).symm
  have hc : 2*k*z^48 < n^3 := by
    calc 2*k*z^48 ≤ 2*z*z^48 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hkz)
         _ = 2*z^49 := by ring
         _ ≤ z^50 := h.absorb (h.small (by decide)) (by decide)
         _ < z^51 := Nat.pow_lt_pow_right (h.small (by decide : 2 ≤ 10000)) (by decide)
         _ ≤ n := h.pow_le (by decide)
         _ ≤ n^3 := Nat.le_self_pow (by decide) n
  have hc' : (2:ℝ)*k*(z:ℝ)^48 < (n:ℝ)^3 := by exact_mod_cast hc
  calc _ ≤ ∑ _A ∈ F, (k:ℝ)*(rate k)^(16*w) := Finset.sum_le_sum fun A hA ↦
         mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 (hw16.trans (hF A hA))) (Nat.cast_nonneg k)
       _ = (F.card:ℝ)*((k:ℝ)*(rate k)^(16*w)) := by simp
       _ ≤ (n:ℝ)^5*((k:ℝ)*(rate k)^(16*w)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnF) (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr _))
       _ < _ := by
         apply (mul_lt_mul_iff_left₀ (pow_pos hnR 3)).mp
         calc _ = ((n:ℝ)^8*(rate k)^(16*w))*k := by ring
              _ ≤ (z:ℝ)^48*k := mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg k)
              _ < _ := by linarith only [hc']

/-- At all ordered part pairs together, four times the sampler's `edgeBudget`
is already below the rich threshold. -/
theorem sampler_edge_budget {k i : ℕ} (hkz : k ≤ z) (hi : i ≤ 4*z^2) :
    4*(k*i*(2*k+1)*n*(2*k)^2) ≤ n*z^40 := calc
  _ ≤ 4*(z*(4*z^2)*(3*z)*n*(2*z)^2) := by
    have hc : 2*k+1 ≤ 3*z := by have := h.z_pos; omega
    gcongr
  _ = n*(192*z^6) := by ring
  _ ≤ _ := Nat.mul_le_mul_left _ (h.absorb (h.small (by decide)) (by decide))

end Hyp
end EG.NearNumbers
