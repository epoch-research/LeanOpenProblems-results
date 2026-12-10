import Mathlib

/-!
# Integer budgets for the outer degree-ladder step

All graph counts enter as natural numbers; the only real parameter is the cut density.
`Hyp` records the common assumptions. Additional order bounds are local to the estimates
that use them. `Zcap` bounds the *entire* forbidden set, and `Dcap` charges the edges
used in **two** consecutive routing phases, not just one.

For the floor arithmetic, write `q = n / z^200`. At exponent `a` we use the unit
`q * z^a`. For `a + b = 200` the integer quotient `n / z^b` lies between one and
two such units, including at the smallest allowed host order. Power products are
handled by adding exponents, without expanding the large ladder powers.
-/

namespace EG.OuterNumbers

def R (n z : ℕ) := n / z^25
def Λ (n z : ℕ) := n / z^15
def L (z : ℕ) := z^4
/-- Convenient density for the initial partition; it may subsequently be halved. -/
noncomputable def partDensity (z : ℕ) := (1 : ℝ) / (2 * (z : ℝ))

/-- Lower density at which we promise the routing budgets. -/
noncomputable def dMin (z : ℕ) := (1 : ℝ) / (8 * (z : ℝ)^3)

def Zcap (n z : ℕ) := n / z^12
def Dcap (n z : ℕ) := 4 * Λ n z + 2 * R n z

def poolK : ℕ := 100 * 200^16

structure Hyp (n z m : ℕ) : Prop where
  large : 10000 ≤ z
  scale : z^200 ≤ n
  boundary : m * z^200 ≤ n^2

/-- Base integer unit (always nonzero under `Hyp`). -/
def q (n z : ℕ) := n / z^200

def unit (n z a : ℕ) := q n z * z^a

variable {n z m : ℕ}

private theorem unit_mul_pow (a b : ℕ) : unit n z a * z^b = unit n z (a+b) := by
  simp only [unit, pow_add, mul_assoc]

private theorem unit_mul_unit (a b : ℕ) :
    unit n z a * unit n z b = q n z * unit n z (a+b) := by
  unfold unit
  rw [pow_add]
  ac_rfl

/-- Move between a real ceiling and the integer `ceilDiv` interface of the degree cores. -/
theorem ceil_real_div (a b : ℕ) (hb : 0 < b) : ⌈(a : ℝ)/(b:ℝ)⌉₊ = a ⌈/⌉ b := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hb').2
    have hc : a ≤ b * (a ⌈/⌉ b) := (ceilDiv_le_iff_le_mul hb).1 le_rfl
    rw [mul_comm] at hc
    exact_mod_cast hc
  · apply (ceilDiv_le_iff_le_mul hb).2
    have hc := (div_le_iff₀ hb').1 (Nat.le_ceil ((a:ℝ)/(b:ℝ)))
    rw [mul_comm] at hc
    exact_mod_cast hc

/-- The fixed reservoir denominator for the next, relative step. -/
theorem poolK_pos : 0 < poolK := by unfold poolK; positivity

/-- For obtaining a large outer parameter from the log lower bound of the ladder. -/
theorem poolK_le_of_scale {ell : ℕ} (he : 200 ≤ ell) (hz : ell^32 ≤ z) : poolK ≤ z := calc
  100*200^16 ≤ ell*ell^16 := Nat.mul_le_mul ((by decide : 100 ≤ 200).trans he)
    (Nat.pow_le_pow_left he 16)
  _ = ell^17 := (pow_succ' ell 16).symm
  _ ≤ ell^32 := Nat.pow_le_pow_right ((by decide : 0 < 200).trans_le he) (by decide)
  _ ≤ z := hz

theorem poolK_le_of_log_scale (hn : 2^200 ≤ n) (hz : (Nat.log 2 n)^32 ≤ z) : poolK ≤ z :=
  poolK_le_of_scale (Nat.le_log_of_pow_le (by decide) hn) hz

/-- Total requests from separate boundary-pair and quotient certificates. -/
theorem requests_le {p f : ℕ} (hp : p ≤ m) (hf : f ≤ n) : p + f ≤ m + n :=
  Nat.add_le_add hp hf

/-- Margin for two independent uses of `Solution.degree`, one from each phase. -/
theorem double_degree {a b : ℕ} (ha : a ≤ 2*Λ n z+R n z) (hb : b ≤ 2*Λ n z+R n z) :
    a+b ≤ Dcap n z := by unfold Dcap; omega

/-- Spend a single power of `z`, obtaining a bound even for the rounded-down order.
Works symbolically in the exponents, including for very large ladder heights. -/
theorem div_of_scale_gap {e f b : ℕ} (hz : 0 < z) (hexp : e*f+1 ≤ b)
    (hlarge : z^b ≤ n) : (z^e)^f ≤ n/z := by
  apply (Nat.le_div_iff_mul_le hz).2
  calc (z^e)^f*z = z^(e*f+1) := by rw [← pow_mul, pow_succ]
       _ ≤ z^b := Nat.pow_le_pow_right hz hexp
       _ ≤ n := hlarge

theorem order_of_scale_gap {e f b s : ℕ} (hz : 0 < z) (hexp : e*f+1 ≤ b)
    (hs : n ≤ z*s) (hlarge : z^b ≤ n) : (z^e)^f ≤ s :=
  (div_of_scale_gap hz hexp hlarge).trans (Nat.div_le_of_le_mul hs)

private theorem lower_scale {b a : ℕ} (hz : 0 < z) (hab : a ≤ b) (hn : z^b ≤ n) : z^a ≤ n :=
  (Nat.pow_le_pow_right hz hab).trans hn

namespace Hyp

variable (h : Hyp n z m)
include h
local notation "U" => unit n z

theorem z_pos : 0 < z := lt_of_lt_of_le (by decide : 0 < 10000) h.large

theorem n_pos : 0 < n := (pow_pos h.z_pos _).trans_le h.scale

theorem q_pos : 0 < q n z := Nat.div_pos h.scale (pow_pos h.z_pos _)

theorem unit_pos (a : ℕ) : 0 < U a := Nat.mul_pos h.q_pos (pow_pos h.z_pos _)

private theorem mono {a b : ℕ} (hab : a ≤ b) : U a ≤ U b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.z_pos hab)

/-- One unused power of `z` absorbs a small fixed coefficient. -/
private theorem absorb {a b c : ℕ} (hc : c ≤ z) (hab : a < b) : c * U a ≤ U b := calc
  c * U a ≤ z * U a := Nat.mul_le_mul_right _ hc
  _ = U (a+1) := by rw [mul_comm, ← unit_mul_pow, pow_one]
  _ ≤ U b := h.mono hab

private theorem n_upper : n ≤ 2 * U 200 := calc
  n ≤ z^200 * (q n z + 1) := (Nat.lt_mul_div_succ _ (pow_pos h.z_pos _)).le
  _ ≤ z^200 * (2 * q n z) := Nat.mul_le_mul_left _ (by have := h.q_pos; omega)
  _ = _ := by unfold unit; ac_rfl

/-- Two-sided estimates for all the integer thresholds at once. -/
theorem div_lower {a b : ℕ} (hab : a+b = 200) : U a ≤ n / z^b := by
  apply (Nat.le_div_iff_mul_le (pow_pos h.z_pos _)).2
  rw [unit_mul_pow, hab]
  exact Nat.div_mul_le_self ..

theorem div_upper {a b : ℕ} (hab : a+b = 200) : n / z^b ≤ 2 * U a := by
  apply Nat.div_le_of_le_mul
  calc n ≤ 2 * U 200 := h.n_upper
       _ = 2 * (U a * z^b) := by rw [unit_mul_pow, hab]
       _ = _ := by ac_rfl

theorem R_pos : 0 < R n z := (h.unit_pos 175).trans_le (h.div_lower (b := 25) rfl)

theorem Λ_pos : 0 < Λ n z := (h.unit_pos 185).trans_le (h.div_lower (b := 15) rfl)

theorem R_le_Λ : R n z ≤ Λ n z :=
  Nat.div_le_div_left (Nat.pow_le_pow_right h.z_pos (by decide : 15 ≤ 25)) (pow_pos h.z_pos _)

/-- The outside-endpoint threshold, even if rounded **up** rather than down. -/
theorem ceil_le_two_q : n ⌈/⌉ z^200 ≤ 2 * q n z := by
  apply (ceilDiv_le_iff_le_mul (pow_pos h.z_pos _)).2
  simpa only [unit, mul_left_comm, mul_comm, mul_assoc] using h.n_upper

theorem endpoint : n ⌈/⌉ z^200 ≤ R n z := by
  apply h.ceil_le_two_q.trans
  have h2 : 2 * U 0 ≤ U 175 := h.absorb ((by decide : 2 ≤ 10000).trans h.large) (by decide)
  simpa only [unit, pow_zero, mul_one, R] using h2.trans (h.div_lower (b := 25) rfl)

theorem endpoint_floor : n / z^200 ≤ R n z :=
  Nat.div_le_div_left (Nat.pow_le_pow_right h.z_pos (by decide : 25 ≤ 200)) (pow_pos h.z_pos _)

/-- Directly usable with a lower bound for the sum of degrees at high vertices. -/
theorem high_count {H : ℕ} (hH : H * R n z ≤ m) : H ≤ m / R n z :=
  (Nat.le_div_iff_mul_le h.R_pos).2 hH

theorem request_mass : (m+n) * z^200 ≤ 2 * n^2 := by
  have hn := Nat.mul_le_mul_left n h.scale
  rw [add_mul, sq]
  have := h.boundary
  rw [sq] at this
  omega

/-- Cancelling a factor `z^200` in the boundary edge bound. -/
private theorem boundary_units : m ≤ 4 * q n z * U 200 := by
  apply Nat.le_of_mul_le_mul_right (c := z^200) _ (pow_pos h.z_pos _)
  calc m * z^200 ≤ n^2 := h.boundary
       _ ≤ (2 * U 200)^2 := Nat.pow_le_pow_left h.n_upper _
       _ = _ := by rw [sq, show (4 : ℕ) = 2*2 by decide]; unfold unit; ac_rfl

private theorem request_units : m+n ≤ 6 * q n z * U 200 := by
  have hu : U 200 ≤ q n z * U 200 := Nat.le_mul_of_pos_left _ h.q_pos
  have hn := h.n_upper.trans (Nat.mul_le_mul_left 2 hu)
  have hm := h.boundary_units
  rw [mul_assoc] at hm ⊢
  omega

theorem high_bound : m / R n z ≤ 4 * U 25 := by
  apply Nat.div_le_of_le_mul
  calc m ≤ 4 * q n z * U 200 := h.boundary_units
       _ = 4 * (U 175 * U 25) := by rw [unit_mul_unit, mul_assoc]
       _ = U 175 * (4 * U 25) := by ac_rfl
       _ ≤ R n z * (4 * U 25) := Nat.mul_le_mul_right _ (h.div_lower (b := 25) rfl)

private theorem inner_size {s : ℕ} (hs : n ≤ z*s) : U 199 ≤ s := by
  have := h.div_lower (a := 199) (b := 1) rfl
  rw [pow_one] at this
  exact this.trans (Nat.div_le_of_le_mul hs)

/-- Charge at most `3R+1` color classes per ordered cluster pair, as well as
all the splits into batches of size `R`. This costs at most the inner order. -/
theorem class_cost {s t : ℕ} (hs : n ≤ z*s) (ht : t ≤ 2*z) :
    t^2 * (3*R n z+1) + m/R n z ≤ s := by
  have hR : 3*R n z+1 ≤ 7 * U 175 := by
    have hu : R n z ≤ 2 * U 175 := h.div_upper (b := 25) rfl
    have := h.unit_pos 175
    omega
  have ht2 : t^2 ≤ 4*z^2 := (Nat.pow_le_pow_left ht 2).trans_eq (by ring)
  have htR : t^2 * (3*R n z+1) ≤ 28 * U 177 := calc
    _ ≤ (4*z^2) * (7 * U 175) := Nat.mul_le_mul ht2 hR
    _ = 28 * (U 175 * z^2) := by rw [show (28 : ℕ) = 4*7 by decide]; ac_rfl
    _ = _ := by rw [unit_mul_pow]
  have hm := h.high_bound.trans (Nat.mul_le_mul_left 4 (h.mono (by decide : 25 ≤ 177)))
  calc _ ≤ 32 * U 177 := by omega
       _ ≤ U 199 := h.absorb ((by decide : 32 ≤ 10000).trans h.large) (by decide)
       _ ≤ s := h.inner_size hs

/-- Specialization for accounting schemes that charge `R+1` rather than `3R+1`. -/
theorem class_cost' {s t : ℕ} (hs : n ≤ z*s) (ht : t ≤ 2*z) :
    t^2 * (R n z+1) + m/R n z ≤ s := by
  apply le_trans _ (h.class_cost hs ht)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _

/-- High vertices retained outside and extra quotient representatives, together. -/
theorem quot_slack {s t H : ℕ} (hs : n ≤ z*s) (ht : t ≤ 2*z) (hH : H ≤ m/R n z) :
    t + H ≤ s/4 := by
  have hz : z ≤ U 1 := by simpa only [unit, pow_one] using Nat.le_mul_of_pos_left z h.q_pos
  have ht' := ht.trans (Nat.mul_le_mul_left 2 (hz.trans (h.mono (by decide : 1 ≤ 25))))
  have hH' := hH.trans h.high_bound
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
  calc _ ≤ 24 * U 25 := by omega
       _ ≤ U 199 := h.absorb ((by decide : 24 ≤ 10000).trans h.large) (by decide)
       _ ≤ s := h.inner_size hs

/-- Count high vertices from their degree sum, with no graph-type assumptions. -/
theorem high_card {ι : Type*} (H : Finset ι) (deg : ι → ℕ)
    (hdeg : ∀ i ∈ H, R n z ≤ deg i) (hm : ∑ i ∈ H, deg i ≤ m) : H.card ≤ m/R n z := by
  apply h.high_count
  calc H.card * R n z = ∑ _i ∈ H, R n z := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
       _ ≤ ∑ i ∈ H, deg i := Finset.sum_le_sum hdeg
       _ ≤ m := hm

/-- Summed version for a collection of classes: all separate floors together
cost at most the floor of the global edge count divided by `R`. -/
theorem class_sum_cost {ι : Type*} (A : Finset ι) (size : ι → ℕ) {s t : ℕ}
    (hs : n ≤ z*s) (ht : t ≤ 2*z) (hA : A.card ≤ t^2) (hm : ∑ i ∈ A, size i ≤ m) :
    ∑ i ∈ A, (3*R n z+1 + size i/R n z) ≤ s := by
  have hdiv : (∑ i ∈ A, size i/R n z) ≤ m/R n z := by
    apply (Nat.le_div_iff_mul_le h.R_pos).2
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun i _ ↦ Nat.div_mul_le_self (size i) (R n z)).trans hm
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ hA) hdiv).trans (h.class_cost hs ht)

/-- All saturated transit vertices, even counting requests from both phases. -/
theorem saturation : (m+n)*L z/Λ n z ≤ 6 * U 19 := by
  apply Nat.div_le_of_le_mul
  calc (m+n) * L z ≤ (6 * q n z * U 200) * z^4 := Nat.mul_le_mul_right _ h.request_units
       _ = 6 * q n z * U 204 := by rw [mul_assoc (6 * q n z), unit_mul_pow]
       _ = 6 * (U 185 * U 19) := by rw [unit_mul_unit, mul_assoc]
       _ = U 185 * (6 * U 19) := by ac_rfl
       _ ≤ Λ n z * (6 * U 19) := Nat.mul_le_mul_right _ (h.div_lower (b := 15) rfl)

/-- High vertices, prescribed ear vertices, saturation, and past whole paths.
Endpoints are counted in `L+1`. Integer division is only used where the router uses it. -/
theorem forbidden {H : ℕ} (hH : H ≤ m/R n z) :
    H + 3*R n z + (m+n)*L z/Λ n z + R n z*(L z+1) ≤ Zcap n z := by
  have hR : R n z ≤ 2 * U 175 := h.div_upper (b := 25) rfl
  have hL : L z+1 ≤ 2*z^4 := by change z^4+1 ≤ _; have := pow_pos h.z_pos 4; omega
  have hbatch : R n z * (L z+1) ≤ 4 * U 179 := calc
    _ ≤ (2 * U 175) * (2*z^4) := Nat.mul_le_mul hR hL
    _ = 4 * (U 175 * z^4) := by rw [show (4 : ℕ) = 2*2 by decide]; ac_rfl
    _ = _ := by rw [unit_mul_pow]
  have hH' := (hH.trans h.high_bound).trans (Nat.mul_le_mul_left 4 (h.mono (by decide : 25 ≤ 179)))
  have hR' := hR.trans (Nat.mul_le_mul_left 2 (h.mono (by decide : 175 ≤ 179)))
  have hSat := h.saturation.trans (Nat.mul_le_mul_left 6 (h.mono (by decide : 19 ≤ 179)))
  calc _ ≤ 20 * U 179 := by omega
       _ ≤ U 188 := h.absorb ((by decide : 20 ≤ 10000).trans h.large) (by decide)
       _ ≤ Zcap n z := h.div_lower (b := 12) rfl

/-- The literal `hz` input to `RouteBatch.route`, with independently smaller counts. -/
theorem route_cap {H p M b : ℕ} (hH : H ≤ m/R n z) (hp : p ≤ H + 3*R n z)
    (hM : M ≤ m+n) (hb : b ≤ R n z) : p + M*L z/Λ n z + b*(L z+1) ≤ Zcap n z :=
  (Nat.add_le_add (Nat.add_le_add hp (Nat.div_le_div_right (Nat.mul_le_mul_right _ hM)))
    (Nat.mul_le_mul_right _ hb)).trans (h.forbidden hH)

/-- In the quotient phase there are no prescribed ear vertices or batch interactions. -/
theorem spoke_cap {H f : ℕ} (hH : H ≤ m/R n z) (hf : f ≤ n) :
    H + f*L z/Λ n z ≤ Zcap n z := by
  have hc := h.route_cap (p := H) (M := f) (b := 0) hH (by omega) (by omega) (Nat.zero_le _)
  simpa only [zero_mul, add_zero] using hc

private theorem degree_units : Dcap n z ≤ 12 * U 185 := by
  have hΛ : Λ n z ≤ 2 * U 185 := h.div_upper (b := 15) rfl
  have hR := h.R_le_Λ
  unfold Dcap
  omega

/-- The used degree, even doubled as in the oracle's room test, is within `Zcap`. -/
theorem twice_degree : 2 * Dcap n z ≤ Zcap n z := calc
  _ ≤ 24 * U 185 := by have := h.degree_units; omega
  _ ≤ U 188 := h.absorb ((by decide : 24 ≤ 10000).trans h.large) (by decide)
  _ ≤ Zcap n z := h.div_lower (b := 12) rfl

/-- Stronger than the `n/z^7` scale corresponding to `d² * clusterOrder`. -/
theorem safety : Zcap n z + 2*Dcap n z ≤ n/z^11 := calc
  _ ≤ 4 * U 188 := by
    have hz : Zcap n z ≤ 2 * U 188 := h.div_upper (b := 12) rfl
    have := h.twice_degree
    omega
  _ ≤ U 189 := h.absorb ((by decide : 4 ≤ 10000).trans h.large) (by decide)
  _ ≤ n/z^11 := h.div_lower rfl

theorem dMin_pos : 0 < dMin z := by
  have hz : (0 : ℝ) < z := Nat.cast_pos.mpr h.z_pos
  unfold dMin
  positivity

private theorem dMin_le_quarter : dMin z ≤ 1/4 := by
  have hz : (1 : ℝ) ≤ z := by exact_mod_cast h.z_pos
  have hz3 : (1 : ℝ) ≤ (z : ℝ)^3 := one_le_pow₀ hz
  unfold dMin
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem dMin_le_one : dMin z ≤ 1 := h.dMin_le_quarter.trans (by norm_num)

/-- A partition taken at `partDensity` still exceeds the oracle minimum after halving. -/
theorem dMin_le_half_partDensity : dMin z ≤ partDensity z / 2 := by
  have hz : (0 : ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have hz3 : (z : ℝ) ≤ (z : ℝ)^3 := by exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) z
  calc (1 : ℝ)/(8*(z:ℝ)^3) ≤ 1/(4*(z:ℝ)) :=
         one_div_le_one_div_of_le (by positivity) (by linarith)
       _ = partDensity z / 2 := by unfold partDensity; rw [div_div]; congr 1; ring

/-- Numerical lower bound on `k - d * S.card` in `cutDensePartition_with_count`,
for `k = n/z` as a *real* threshold. -/
theorem part_lower {s : ℕ} {d : ℝ} (hs : s ≤ n) (hd : d ≤ partDensity z) :
    (n:ℝ)/(2*(z:ℝ)) ≤ (n:ℝ)/(z:ℝ) - d*(s:ℝ) := by
  have hz : (0 : ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have hnonneg : 0 ≤ partDensity z := by unfold partDensity; positivity
  have hm := mul_le_mul hd (Nat.cast_le.mpr hs : (s:ℝ) ≤ n) (Nat.cast_nonneg s) hnonneg
  have he : (n:ℝ)/(z:ℝ) - partDensity z*(n:ℝ) = (n:ℝ)/(2*(z:ℝ)) := by
    unfold partDensity; field_simp; ring
  linarith only [hm, he]

/-- Direct conversion of the cluster order bound supplied by the partition. -/
theorem part_order {s u : ℕ} {d : ℝ} (hs : s ≤ n) (hd : d ≤ partDensity z)
    (hu : (n:ℝ)/(z:ℝ) - d*s ≤ u) : n ≤ 2*z*u := by
  have hz : (0 : ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have h' := (div_le_iff₀ (by positivity : 0 < 2*(z:ℝ))).1 ((h.part_lower hs hd).trans hu)
  rw [mul_comm (u:ℝ)] at h'
  exact_mod_cast h'

/-- Direct conversion of the count bound supplied by the partition. -/
theorem part_count {s t : ℕ} {d : ℝ} (hs : s ≤ n) (hd : d ≤ partDensity z)
    (ht : (t:ℝ) * ((n:ℝ)/(z:ℝ) - d*s) ≤ s) : t ≤ 2*z := by
  have hz : (0 : ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have h' := (mul_le_mul_of_nonneg_left (h.part_lower hs hd) (Nat.cast_nonneg t)).trans
    (ht.trans (Nat.cast_le.mpr hs))
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2*(z:ℝ)), mul_comm (n:ℝ)] at h'
  exact_mod_cast le_of_mul_le_mul_right h' (Nat.cast_pos.mpr h.n_pos)

/-- Length of a cut-dense short path, including both outer edges. -/
theorem oracle_length {d : ℝ} (hd : dMin z ≤ d) : 2 * ⌈8 / d⌉₊ + 2 ≤ L z := by
  have hc : ⌈8 / d⌉₊ ≤ 64*z^3 := Nat.ceil_le.mpr <| calc
    (8 : ℝ)/d ≤ 8/dMin z := div_le_div_of_nonneg_left (by norm_num) h.dMin_pos hd
    _ = ↑(64*z^3 : ℕ) := by push_cast; simp only [dMin, div_div_eq_mul_div, div_one]; ring
  have hp := pow_pos h.z_pos 3
  calc _ ≤ 130*z^3 := by omega
       _ ≤ z*z^3 := Nat.mul_le_mul_right _ ((by decide : 130 ≤ 10000).trans h.large)
       _ = L z := (pow_succ' z 3).symm

/-- Exact strict room inequality, also usable with an unfloored real lower bound
`u` for the orders (in particular, `n/(2*z)`). -/
theorem oracle_room_real {u d : ℝ} (hu : (n : ℝ) ≤ 2*(z:ℝ)*u) (hd : dMin z ≤ d) :
    ((Zcap n z + 2*Dcap n z : ℕ) : ℝ) < d^2 * u / 4 := by
  have hz : (0 : ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr h.n_pos
  have hu0 := (mul_pos_iff_of_pos_left (by positivity : 0 < 2*(z:ℝ))).mp (hn.trans_le hu)
  have h8 : Zcap n z + 2*Dcap n z ≤ n/z^8 := h.safety.trans <|
    Nat.div_le_div_left (Nat.pow_le_pow_right h.z_pos (by decide : 8 ≤ 11)) (pow_pos h.z_pos _)
  have hpow : 512*(z:ℝ)^7 < (z:ℝ)^8 := calc
    _ < (z:ℝ)*z^7 := mul_lt_mul_of_pos_right
      (by exact_mod_cast ((by decide : 512 < 10000).trans_le h.large)) (pow_pos hz 7)
    _ = _ := (pow_succ' (z:ℝ) 7).symm
  calc ((Zcap n z + 2*Dcap n z : ℕ) : ℝ) ≤ ↑(n/z^8) := by exact_mod_cast h8
       _ ≤ (n : ℝ)/(z:ℝ)^8 := by rw [← Nat.cast_pow]; exact Nat.cast_div_le
       _ < (n : ℝ)/(512*(z:ℝ)^7) := div_lt_div_of_pos_left hn (by positivity) hpow
       _ ≤ (dMin z)^2 * u / 4 := by
         apply (div_le_iff₀ (by positivity)).2
         calc (n : ℝ) ≤ 2*(z:ℝ)*u := hu
              _ = _ := by unfold dMin; field_simp; ring
       _ ≤ d^2 * u / 4 := by gcongr; exact h.dMin_pos.le

/-- `cutDense_oracle`'s `hroom` with a natural cluster order and both phases charged. -/
theorem oracle_room {u : ℕ} {d : ℝ} (hu : n ≤ 2*z*u) (hd : dMin z ≤ d) :
    ((Zcap n z + 2*Dcap n z : ℕ) : ℝ) < d^2 * (u:ℝ) / 4 :=
  h.oracle_room_real (by exact_mod_cast hu) hd

/-- The literal room check for any independently smaller caps. -/
theorem oracle_room_of_le {u d : ℝ} {Z D : ℕ} (hu : (n:ℝ) ≤ 2*(z:ℝ)*u) (hd : dMin z ≤ d)
    (hZ : Z ≤ Zcap n z) (hD : D ≤ Dcap n z) : ((Z+2*D : ℕ) : ℝ) < d^2 * u / 4 :=
  (Nat.cast_le.mpr (Nat.add_le_add hZ (Nat.mul_le_mul_left 2 hD))).trans_lt (h.oracle_room_real hu hd)

/-- Specialize to the quotient router's one-phase deleted-degree parameter. -/
theorem spoke_room {u d : ℝ} (hu : (n:ℝ) ≤ 2*(z:ℝ)*u) (hd : dMin z ≤ d) :
    ((Zcap n z + 2*(2*Λ n z+R n z) : ℕ) : ℝ) < d^2 * u / 4 :=
  h.oracle_room_of_le hu hd le_rfl (by unfold Dcap; omega)

/-- An additional factor of 16 fits even in the linear-density cut margin. -/
theorem cut_margin {u d : ℝ} (hu : (n:ℝ) ≤ 2*(z:ℝ)*u) (hd : dMin z ≤ d) :
    16 * ((Zcap n z + 2*Dcap n z : ℕ) : ℝ) < d*u := by
  have hz : (0:ℝ) < z := Nat.cast_pos.mpr h.z_pos
  have hu0 := (mul_pos_iff_of_pos_left (by positivity : 0 < 2*(z:ℝ))).mp
    ((Nat.cast_pos.mpr h.n_pos).trans_le hu)
  have h4 : 4*(dMin z)^2 ≤ dMin z := calc
    _ = (4*dMin z)*dMin z := by ring
    _ ≤ 1*dMin z := mul_le_mul_of_nonneg_right (by linarith only [h.dMin_le_quarter]) h.dMin_pos.le
    _ = _ := one_mul _
  have hroom := h.oracle_room_real hu (le_rfl : dMin z ≤ dMin z)
  calc _ < 4*(dMin z)^2*u := by linarith only [hroom]
       _ ≤ dMin z*u := mul_le_mul_of_nonneg_right h4 hu0.le
       _ ≤ _ := mul_le_mul_of_nonneg_right hd hu0.le

theorem cluster_two {u : ℕ} (hu : n ≤ 2*z*u) : 2 ≤ u := by
  apply Nat.le_of_mul_le_mul_left (c := 2*z) _ (Nat.mul_pos (by decide) h.z_pos)
  calc 2*z*2 = 4*z := by omega
       _ ≤ z*z := Nat.mul_le_mul_right _ ((by decide : 4 ≤ 10000).trans h.large)
       _ = z^2 := (sq _).symm
       _ ≤ z^200 := Nat.pow_le_pow_right h.z_pos (by decide)
       _ ≤ n := h.scale
       _ ≤ _ := hu

/-- There is room in every cluster for a representative outside the high set. -/
theorem high_lt_cluster {H u : ℕ} (hu : n ≤ 2*z*u) (hH : H ≤ m/R n z) : H < u := by
  have hcap : H ≤ Zcap n z := by simpa using h.spoke_cap hH (Nat.zero_le n)
  have hH' := hcap.trans (Nat.le_add_right _ (2*Dcap n z))
  have hr := h.cut_margin (u := (u:ℝ)) (by exact_mod_cast hu) (le_rfl : dMin z ≤ dMin z)
  have hdu : dMin z*(u:ℝ) ≤ u := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h.dMin_le_one (Nat.cast_nonneg (α := ℝ) u)
  have hh := (Nat.cast_le (α := ℝ)).2 hH'
  exact_mod_cast (show (H:ℝ) < (u:ℝ) by linarith only [hr, hdu, hh, Nat.cast_nonneg (α := ℝ) H])

/-- Residual degree: round the requirement up, the available inner degree down,
and debit both phases in full. -/
theorem retained : n ⌈/⌉ z^200 + Dcap n z ≤ n/z := by
  have hΛ : Λ n z ≤ 2 * U 185 := h.div_upper (b := 15) rfl
  have hc := (h.endpoint.trans h.R_le_Λ).trans hΛ
  calc _ ≤ 14 * U 185 := by have := h.degree_units; omega
       _ ≤ U 199 := h.absorb ((by decide : 14 ≤ 10000).trans h.large) (by decide)
       _ ≤ n/z := by simpa only [pow_one] using h.div_lower (a := 199) (b := 1) rfl

theorem retained_real_ceil : ⌈(n : ℝ)/(z:ℝ)^200⌉₊ ≤ n/z - Dcap n z := by
  rw [← Nat.cast_pow, ceil_real_div n (z^200) (pow_pos h.z_pos _)]
  have := h.retained
  omega

/-- In denominator-cleared form. Outside the inner set the original outer
degree bound already suffices since no edges there were deleted. -/
theorem residual_degree {a lost : ℕ} (ha : n ≤ z*a) (hlost : lost ≤ Dcap n z) :
    n ≤ z^200 * (a-lost) := by
  apply (ceilDiv_le_iff_le_mul (pow_pos h.z_pos _)).1
  have hret := h.retained.trans (Nat.div_le_of_le_mul ha)
  omega

/-- `scale_size` of the ladder leaves the full 1000 powers required at `z' = z^200`.
Only the exponents are compared. In particular this proof never evaluates `z^(200*1001)`. -/
theorem next_size {s : ℕ} (hs : n ≤ z*s) (hlarge : z^(200*1001) ≤ n) : (z^200)^1000 ≤ s := by
  exact order_of_scale_gap (b := 200*1001) h.z_pos (by decide) hs hlarge

theorem next_size_of_div {s : ℕ} (hs : n/z ≤ s) (hlarge : z^(200*1001) ≤ n) :
    (z^200)^1000 ≤ s :=
  (div_of_scale_gap (b := 200*1001) h.z_pos (by decide) hlarge).trans hs

/-- No assumption `poolK ≤ z` is needed at the *next* scale. -/
theorem poolK_le_next : poolK ≤ z^200 :=
  poolK_le_of_scale ((by decide : 200 ≤ 10000).trans h.large) (Nat.pow_le_pow_right h.z_pos (by decide))

end Hyp

/-- Construct the common assumptions directly in the orientation supplied by the ladder. -/
theorem of_ladder (hz : 10000 ≤ z) (hlarge : z^(200*1001) ≤ n) (hm : z^200*m ≤ n^2) :
    Hyp n z m := by
  have hz' := (by decide : 0 < 10000).trans_le hz
  exact ⟨hz, lower_scale (b := 200*1001) hz' (by decide) hlarge,
    by simpa only [mul_comm m] using hm⟩

/-- Translating the relative two-pool leftover cost from outer order `c` to inner order `s`. -/
theorem pool_child {c s B : ℕ} (hc : c ≤ 200^16*s) (hB : B ≤ 2*c/poolK) : 50*B ≤ s := by
  apply Nat.le_of_mul_le_mul_left (c := 2*200^16) _ (by positivity)
  calc 2*200^16*(50*B) = B*poolK := by unfold poolK; rw [show (100:ℕ) = 2*50 by decide]; ac_rfl
       _ ≤ 2*c := (Nat.le_div_iff_mul_le poolK_pos).1 hB
       _ ≤ 2*(200^16*s) := Nat.mul_le_mul_left _ hc
       _ = _ := by ac_rfl

theorem pool_child_of_mul {c s B : ℕ} (hc : c ≤ 200^16*s) (hB : poolK*B ≤ 2*c) : 50*B ≤ s :=
  pool_child hc ((Nat.le_div_iff_mul_le poolK_pos).2 (mul_comm poolK B ▸ hB))

/-- Two-child order inequality in exactly the real form used to pay for a dense step. -/
theorem child_orders {s t H Q B : ℕ} (hsn : s ≤ n) (hQ : Q ≤ n-s+H+t)
    (hsmall : t+H ≤ s/4) (hB : 50*B ≤ s) : (Q:ℝ) + B ≤ (n:ℝ) - (s:ℝ)/4 := by
  have hn : 4*(Q+B)+s ≤ 4*n := by omega
  have hn' : 4*((Q:ℝ)+B)+s ≤ 4*(n:ℝ) := by exact_mod_cast hn
  linarith only [hn']

end EG.OuterNumbers
