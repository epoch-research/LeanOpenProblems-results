import Mathlib

/-!
# Finite numerical budgets for the near-dense step

`EG.NearNums.bounds` is the single entry point. It uses `2 ≤ k ≤ z`, `200 ≤ z`
and `z^1000 ≤ n`. It is uniform in the number of parts, the cluster order,
the number of high vertices, and the sizes of the sampled sets. There are no
asymptotic qualifiers or divisibility assumptions.

Only the two cut densities, the ceiling defining a route length, and the
comparisons with cut/test sizes use reals. In particular, `R`, both load caps,
`Z0`, `Z1`, `hit` and all the edge and batch budgets use **floor** division.
The elementary `slice` lemmas also work at other exponents. `part_order` and
`part_count` convert the partition estimates at the **real** minimum-degree
target `(n : ℝ)/z`; they do not silently identify this with `↑(n/z : ℕ)`.
-/

namespace EG.NearNums

/-- The integral scale `⌊n/z^a⌋`. -/
def slice (n z a : ℕ) : ℕ := n / z^a

/-- Increasing the exponent makes the integral scale smaller. -/
theorem slice_antitone {n z a b : ℕ} (hz : 0 < z) (hab : a ≤ b) :
    slice n z b ≤ slice n z a :=
  Nat.div_le_div_left (Nat.pow_le_pow_right hz hab) (pow_pos hz _)

/-- Absorb a monomial into a floor, without assuming that the floor is exact. -/
theorem pow_le_slice {n z a b e : ℕ} (hz : 0 < z) (hn : z^e ≤ n) (hab : a+b ≤ e) :
    z^a ≤ slice n z b := by
  apply (Nat.le_div_iff_mul_le (pow_pos hz _)).2
  rw [← pow_add]
  exact (Nat.pow_le_pow_right hz hab).trans hn

/-- Pay for a factor `z^a` by giving up `a` powers in the denominator. -/
theorem slice_mul_pow {n z a b e : ℕ} (hz : 0 < z) (hab : a+b ≤ e) :
    slice n z e * z^a ≤ slice n z b := by
  apply (Nat.le_div_iff_mul_le (pow_pos hz _)).2
  rw [mul_assoc, ← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz hab)).trans (Nat.div_mul_le_self ..)

/-- The same rule for a sum, useful when changing the constants in a budget. -/
theorem sum_le_slice {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n z a b e : ℕ}
    (hz : 0 < z) (hab : a+b ≤ e) (hs : s.card ≤ z^a) (hf : ∀ i ∈ s, f i ≤ slice n z e) :
    ∑ i ∈ s, f i ≤ slice n z b := by
  calc
    _ ≤ s.card * slice n z e := Finset.sum_le_card_nsmul s f _ hf
    _ ≤ z^a * slice n z e := Nat.mul_le_mul_right _ hs
    _ ≤ _ := by rw [mul_comm]; exact slice_mul_pow hz hab

/-- One factor of two covers the rounding in a nonzero integral scale. -/
theorem floor_cover {b n : ℕ} (hb : 0 < b) (h : b ≤ n) : n ≤ 2 * (n / b) * b := by
  have hq := Nat.div_pos h hb
  calc
    n ≤ b * (n / b + 1) := (Nat.lt_mul_div_succ n hb).le
    _ ≤ b * (2 * (n/b)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := mul_comm ..

/-- Cancellation against a *floored* capacity, for counting saturated vertices. -/
theorem div_floor_cap {b n : ℕ} (a : ℕ) (hb : 0 < b) (h : b ≤ n) :
    n*a / (n/b) ≤ 2*b*a := by
  apply Nat.div_le_of_le_mul
  calc
    n*a ≤ (2*(n/b)*b)*a := Nat.mul_le_mul_right _ (floor_cover hb h)
    _ = _ := by ac_rfl

/-- Free poor edge budget, counting at most `t²` cluster pairs. -/
def M (n z : ℕ) : ℕ := 4*n*z^42
/-- Both the low-degree cutoff and the maximum batch size. -/
def R (n z : ℕ) : ℕ := slice n z 20
/-- Poor-phase transit cap. -/
def Λ0 (n z : ℕ) : ℕ := slice n z 12
/-- Rich-phase transit cap. -/
def Λ1 (n z : ℕ) : ℕ := slice n z 16
/-- Entrance load cap. -/
def T (z : ℕ) : ℕ := z^8
/-- Initial cut density. -/
noncomputable def d (z : ℕ) : ℝ := 1 / (2*(z : ℝ))
/-- Density after deletion of poor routes. -/
noncomputable def d' (z : ℕ) : ℝ := d z / 2
/-- Uniform local length, valid also at the smaller density `d'`. -/
noncomputable def L (z : ℕ) : ℕ := 2 * ⌈8 / d' z⌉₊ + 2
/-- Length for a route through a path of rich parts, including the bridges. -/
noncomputable def ell (z : ℕ) : ℕ := (2*z+1) * (2 * ⌈8 / d' z⌉₊ + 4)
/-- All forbidden vertices in a poor batch with `h` high vertices. -/
noncomputable def Z0 (n z h : ℕ) : ℕ :=
  h + 3*R n z + M n z * L z / Λ0 n z + R n z * (L z + 1)
/-- Maximum used poor degree. -/
def T0 (n z : ℕ) : ℕ := 2*Λ0 n z + R n z
/-- Rich vertices already at their transit cap. -/
noncomputable def Z1 (n z : ℕ) : ℕ := n * ell z / Λ1 n z
/-- Maximum used rich degree (including entrance load). -/
def d1 (n z : ℕ) : ℕ := 2*Λ1 n z + T z
/-- Uniform hit count required of every test in either pool. -/
def hit (n z k : ℕ) : ℕ := n / (z^6*k)
/-- Bridge losses from forbidden vertices and previously used edges, respectively. -/
noncomputable def bridgeLoss (n z : ℕ) : ℕ := 2*n*Z1 n z + 2*(n*ell z)

private theorem pow_small {n z a e : ℕ} (hz : 0 < z) (hn : z^e ≤ n) (ha : a ≤ e) :
    z^a ≤ n := (Nat.pow_le_pow_right hz ha).trans hn

theorem slice_pos {n z a e : ℕ} (hz : 0 < z) (hn : z^e ≤ n) (ha : a ≤ e) :
    0 < slice n z a := Nat.div_pos (pow_small hz hn ha) (pow_pos hz _)

private theorem absorb {n z b e c : ℕ} (hz : 0 < z) (hc : c ≤ z) (he : 1+b ≤ e) :
    c * slice n z e ≤ slice n z b := by
  calc
    _ ≤ z * slice n z e := Nat.mul_le_mul_right _ hc
    _ ≤ _ := by simpa only [pow_one, mul_comm z] using
                  (slice_mul_pow (n := n) hz he)

private theorem lengths {z : ℕ} (hz : 200 ≤ z) :
    2*⌈8 / d z⌉₊ + 2 ≤ L z ∧ L z ≤ z^2 ∧ ell z ≤ z^4 := by
  have hpos : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have c (X : ℕ) (r : ℝ) (hr : r = (X : ℝ)) : ⌈r⌉₊ = X := hr ▸ Nat.ceil_natCast _
  have c0 : ⌈8 / d z⌉₊ = 16*z := c _ _ (by unfold d; push_cast; field_simp; ring)
  have c1 : ⌈8 / d' z⌉₊ = 32*z := c _ _ (by unfold d' d; push_cast; field_simp; ring)
  unfold L ell
  rw [c0, c1]
  have h65 : 65*z ≤ z^2 := by simpa [pow_two] using Nat.mul_le_mul_right z (show 65 ≤ z by omega)
  have h3 : 2*z+1 ≤ z^2 := (show 2*z+1 ≤ 65*z by omega).trans h65
  refine ⟨by omega, (show 2*(32*z)+2 ≤ 65*z by omega).trans h65, ?_⟩
  calc
    _ ≤ z^2 * z^2 := Nat.mul_le_mul h3 ((show 2*(32*z)+4 ≤ 65*z by omega).trans h65)
    _ = _ := (pow_add ..).symm

private theorem poor_div {n z : ℕ} (hz : 0 < z) (hn : z^1000 ≤ n) :
    2*M n z / R n z ≤ 16*z^62 := by
  calc
    _ = n*(8*z^42) / (n/z^20) := by unfold M R slice; congr 1; ring
    _ ≤ 2*z^20*(8*z^42) := div_floor_cap _ (pow_pos hz _) (pow_small hz hn (by decide))
    _ = _ := by rw [show (62:ℕ) = 20+42 by decide, pow_add]; ring

private theorem high_of_degree {n z h : ℕ} (hz : 0 < z) (hn : z^1000 ≤ n)
    (hh : h*(R n z+1) ≤ 2*M n z) : h ≤ 16*z^62 := by
  apply le_trans _ (poor_div hz hn)
  apply (Nat.le_div_iff_mul_le (slice_pos hz hn (by decide : 20 ≤ 1000))).2
  exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hh

private theorem coarse_high {z h : ℕ} (hz : 200 ≤ z) (hh : h ≤ 16*z^62) : h ≤ z^63 := by
  calc
    h ≤ 16*z^62 := hh
    _ ≤ z*z^62 := Nat.mul_le_mul_right _ (by omega)
    _ = z^63 := (pow_succ' z 62).symm

private theorem high_cost {n z h : ℕ} (hz : 200 ≤ z) (hn : z^1000 ≤ n) (hh : h ≤ 16*z^62) :
    h^2 + 2*z*h ≤ n := by
  have hz' : 0 < z := by omega
  have hb := coarse_high hz hh
  have ht : 2*z ≤ z^63 := calc
    2*z ≤ z^2 := by simpa [pow_two] using Nat.mul_le_mul_right z (show 2 ≤ z by omega)
    _ ≤ _ := Nat.pow_le_pow_right hz' (by decide)
  calc
    _ ≤ (z^63)^2 + z^63*z^63 := Nat.add_le_add (Nat.pow_le_pow_left hb _) (Nat.mul_le_mul ht hb)
    _ = 2*z^126 := by rw [← pow_mul, ← pow_add]; change z^126 + z^126 = 2*z^126; omega
    _ ≤ z*z^126 := Nat.mul_le_mul_right _ (by omega)
    _ = z^127 := (pow_succ' z 126).symm
    _ ≤ _ := pow_small hz' hn (by decide)

private theorem batch_cost {n z t : ℕ} (hz : 200 ≤ z) (hn : z^1000 ≤ n) (ht : t ≤ 2*z) :
    (t^2+t)*(3*R n z+1) + t + n + 2*M n z/R n z ≤ 2*n := by
  have hz' : 0 < z := by omega
  have hR : 0 < R n z := slice_pos hz' hn (by decide)
  have ht2 : t ≤ z^2 := ht.trans (by simpa [pow_two] using Nat.mul_le_mul_right z (show 2 ≤ z by omega))
  have ht4 : t ≤ z^4 := ht2.trans (Nat.pow_le_pow_right hz' (by decide))
  have htq : t ≤ slice n z 16 := ht2.trans (pow_le_slice hz' hn (by decide))
  have hmq : 2*M n z/R n z ≤ slice n z 16 :=
    (coarse_high hz (poor_div hz' hn)).trans (pow_le_slice hz' hn (by decide))
  have hclasses : (t^2+t)*(3*R n z+1) ≤ 8*slice n z 16 := calc
    _ ≤ ((z^2)^2+z^4)*(4*R n z) := Nat.mul_le_mul (Nat.add_le_add (Nat.pow_le_pow_left ht2 _) ht4) (by omega)
    _ = 8*(R n z*z^4) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (slice_mul_pow hz' (by decide : 4+16 ≤ 20))
  have hpay : 10*slice n z 16 ≤ n := by
    simpa [slice] using (absorb (n := n) (e := 16) (b := 0) hz' (show 10 ≤ z by omega) (by decide))
  omega

private theorem poor_margin {n z h : ℕ} (hz : 200 ≤ z) (hn : z^1000 ≤ n) (hL : L z ≤ z^2)
    (hh : h ≤ 16*z^62) : 10*(Z0 n z h + 2*T0 n z + 1) ≤ slice n z 11 := by
  have hz' : 0 < z := by omega
  have h1 : 1 ≤ Λ0 n z := slice_pos hz' hn (by decide)
  have hhq : h ≤ Λ0 n z := (coarse_high hz hh).trans (pow_le_slice hz' hn (by decide))
  have hrq : R n z ≤ Λ0 n z := slice_antitone hz' (by decide)
  have hsat : M n z*L z/Λ0 n z ≤ Λ0 n z := calc
    _ = n*(4*z^42*L z)/(n/z^12) := by unfold M Λ0 slice; congr 1; ac_rfl
    _ ≤ 2*z^12*(4*z^42*L z) := div_floor_cap _ (pow_pos hz' _) (pow_small hz' hn (by decide))
    _ ≤ 2*z^12*(4*z^42*z^2) := by gcongr
    _ = 8*z^56 := by ring
    _ ≤ z*z^56 := Nat.mul_le_mul_right _ (by omega)
    _ = z^57 := (pow_succ' z 56).symm
    _ ≤ _ := pow_le_slice hz' hn (by decide)
  have hlen : R n z*(L z+1) ≤ 2*Λ0 n z := by
    have hlq : R n z*L z ≤ Λ0 n z :=
      (Nat.mul_le_mul_left _ hL).trans (slice_mul_pow hz' (by decide : 2+12 ≤ 20))
    rw [mul_add, mul_one]; omega
  have hsum : 10*(Z0 n z h + 2*T0 n z + 1) ≤ 140*Λ0 n z := by unfold Z0 T0; omega
  exact hsum.trans (absorb hz' (by omega) (by decide))

private theorem rich_sat {n z : ℕ} (hz : 0 < z) (hn : z^1000 ≤ n) (hl : ell z ≤ z^4) :
    Z1 n z ≤ 2*z^20 := calc
  _ ≤ 2*z^16*ell z := div_floor_cap _ (pow_pos hz _) (pow_small hz hn (by decide))
  _ ≤ 2*z^16*z^4 := Nat.mul_le_mul_left _ hl
  _ = _ := by rw [mul_assoc, ← pow_add]

private theorem rich_margin {n z : ℕ} (hz : 200 ≤ z) (hn : z^1000 ≤ n) (hl : ell z ≤ z^4) :
    10*(Z1 n z + 2*d1 n z + ell z + T z + 1) + 1 ≤ slice n z 15 := by
  have hz' : 0 < z := by omega
  have hsat : Z1 n z ≤ Λ1 n z := calc
    _ ≤ 2*z^20 := rich_sat hz' hn hl
    _ ≤ z*z^20 := Nat.mul_le_mul_right _ (by omega)
    _ = z^21 := (pow_succ' ..).symm
    _ ≤ _ := pow_le_slice hz' hn (by decide)
  have h1 : 1 ≤ Λ1 n z := slice_pos hz' hn (by decide)
  have hT : T z ≤ Λ1 n z := pow_le_slice hz' hn (by decide)
  have hlen : ell z ≤ Λ1 n z := hl.trans (pow_le_slice hz' hn (by decide))
  have hsum : 10*(Z1 n z + 2*d1 n z + ell z + T z + 1) + 1 ≤ 101*Λ1 n z := by
    unfold d1; omega
  exact hsum.trans (absorb hz' (by omega) (by decide))

private theorem hit_lo {n z k : ℕ} (hz : 0 < z) (hk : 0 < k) (hkz : k ≤ z) :
    slice n z 7 ≤ hit n z k := by
  apply Nat.div_le_div_left _ (Nat.mul_pos (pow_pos hz _) hk)
  simpa only [pow_succ z 6] using Nat.mul_le_mul_left (z^6) hkz

private theorem hit_hi {n z k : ℕ} (hz : 200 ≤ z) (hk : 0 < k) :
    hit n z k ≤ n/(100*k*z^5) := by
  apply Nat.div_le_div_left _ (by positivity)
  calc
    100*k*z^5 ≤ z*k*z^5 := by gcongr; omega
    _ = z^6*k := by ring

private theorem entrances {n z k : ℕ} (hz : 200 ≤ z) (hn : z^1000 ≤ n) (hk : 0 < k) (hkz : k ≤ z) :
    10*(12+8*n/T z+T z) + 1 ≤ hit n z k := by
  have hz' : 0 < z := by omega
  have ht : T z ≤ slice n z 8 := pow_le_slice hz' hn (by decide)
  have h12 : 12 ≤ slice n z 8 := calc
    12 ≤ z^1 := by rw [pow_one]; omega
    _ ≤ _ := pow_le_slice hz' hn (by decide)
  have hfloor : 8*n/T z ≤ 16*slice n z 8 := by
    apply Nat.div_le_of_le_mul
    calc
      8*n ≤ 8*(2*(n/z^8)*z^8) := Nat.mul_le_mul_left _ (floor_cover (pow_pos hz' _) (pow_small hz' hn (by decide)))
      _ = _ := by unfold T slice; ring
  have hsum : 10*(12+8*n/T z+T z) + 1 ≤ 181*slice n z 8 := by omega
  exact hsum.trans ((absorb hz' (by omega) (by decide : 1+7 ≤ 8)).trans (hit_lo hz' hk hkz))

private theorem bridges {n z k m : ℕ} (hz : 200 ≤ z) (hn : z^1000 ≤ n) (hk : 0 < k) (hkz : k ≤ z)
    (hl : ell z ≤ z^4) (hm : n*z^40 ≤ m) : 10*(bridgeLoss n z+1) < m/(8*k^2) := by
  have hz' : 0 < z := by omega
  have h1 : 0 < n := (pow_pos hz' 1000).trans_le hn
  have hs : Z1 n z ≤ z^21 := calc
    _ ≤ 2*z^20 := rich_sat hz' hn hl
    _ ≤ z*z^20 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' ..).symm
  have he : ell z ≤ z^21 := hl.trans (Nat.pow_le_pow_right hz' (by decide))
  have hLoss : bridgeLoss n z ≤ 4*(n*z^21) := calc
    _ ≤ 2*n*z^21 + 2*(n*z^21) := Nat.add_le_add (Nat.mul_le_mul_left _ hs)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))
    _ = _ := by ring
  have hpos : 0 < n*z^21 := by positivity
  have hlos : 10*(bridgeLoss n z+1)+1 ≤ n*z^22 := calc
    _ ≤ 51*(n*z^21) := by omega
    _ ≤ z*(n*z^21) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [pow_succ' z 21]; ac_rfl
  have hfactor : 8*k^2 ≤ z^3 := calc
    _ ≤ z*z^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hkz _)
    _ = _ := (pow_succ' ..).symm
  apply Nat.lt_iff_add_one_le.mpr
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 8*k^2)).2
  calc
    _ ≤ n*z^22*z^3 := Nat.mul_le_mul hlos hfactor
    _ = n*z^25 := by rw [mul_assoc, ← pow_add]
    _ ≤ n*z^40 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz' (by decide))
    _ ≤ _ := hm

/-! The real comparisons share one denominator: even *after* halving the
cut density, every local test has size at least `n/(128*z^3)`. -/

private theorem test_size {n z u : ℕ} (hz : 0 < z) (hu : n ≤ 2*z*u) :
    (n : ℝ)/(128*(z : ℝ)^3) ≤ (d' z)^2*u/4 := by
  have hp : 0 < (z : ℝ) := Nat.cast_pos.mpr hz
  apply (div_le_iff₀ (by positivity)).2
  calc
    (n : ℝ) ≤ 2*(z : ℝ)*u := by exact_mod_cast hu
    _ = _ := by unfold d' d; field_simp; ring

private theorem cut_slack {n z u : ℕ} (hz : 200 ≤ z) (hn : z^1000 ≤ n) (hu : n ≤ 2*z*u) :
    (↑(slice n z 6) : ℝ) < (d' z)^2*u/4 := by
  have hz' : 0 < z := by omega
  have hpos := Nat.cast_pos (α := ℝ) |>.mpr hz'
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr ((pow_pos hz' 1000).trans_le hn)
  have hden : 128*z^3 < z^6 := calc
    _ < z*z^3 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hz' _)
    _ = z^4 := (pow_succ' ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hz' (by decide)
  calc
    _ ≤ (n : ℝ)/(z : ℝ)^6 := by rw [← Nat.cast_pow]; exact Nat.cast_div_le
    _ < (n : ℝ)/(128*(z : ℝ)^3) := div_lt_div_of_pos_left hp (by positivity) (by exact_mod_cast hden)
    _ ≤ _ := test_size hz' hu

private theorem sqrt_size {n z u : ℕ} (hz : 200 ≤ z) (hn : z^1000 ≤ n) (hu : n ≤ 2*z*u) :
    Real.sqrt n ≤ (d' z)^2*u/4 := by
  have hz' : 0 < z := by omega
  have hpos : 0 < (z : ℝ) := Nat.cast_pos.mpr hz'
  have hden : 128*z^3 ≤ z^4 := (Nat.mul_le_mul_right _ (show 128 ≤ z by omega)).trans_eq (pow_succ' z 3).symm
  have hs : (128*z^3)^2 ≤ n := calc
    _ ≤ (z^4)^2 := Nat.pow_le_pow_left hden _
    _ = z^8 := (pow_mul ..).symm
    _ ≤ n := pow_small hz' hn (by decide)
  have hs' : 128*(z : ℝ)^3 ≤ Real.sqrt n := (Real.le_sqrt (by positivity) (by positivity)).2 (by exact_mod_cast hs)
  apply le_trans _ (test_size hz' hu)
  apply (le_div_iff₀ (by positivity)).2
  exact (mul_le_mul_of_nonneg_left hs' (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))

private theorem test_product {n z u f : ℕ} (hz : 0 < z) (hu : n ≤ 2*z*u)
    (hf : (d' z)^2*u/4 ≤ (f : ℝ)) : n ≤ f*(128*z^3) := by
  have hpos : 0 < (z : ℝ) := Nat.cast_pos.mpr hz
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 128*(z : ℝ)^3)).1 ((test_size hz hu).trans hf)
  exact_mod_cast h

private theorem sampled {n z k u f : ℕ} (hz : 200 ≤ z) (hk : 0 < k) (hu : n ≤ 2*z*u)
    (hf : (d' z)^2*u/4 ≤ (f : ℝ)) : hit n z k ≤ f/(2*k) := by
  have hz' : 0 < z := by omega
  have hnat := test_product hz' hu hf
  have h256 : 256 ≤ z^2 := Nat.pow_le_pow_left (show 16 ≤ z by omega) 2
  have hden : 256*z^3 ≤ z^6 := calc
    _ ≤ z^2*z^3 := Nat.mul_le_mul_right _ h256
    _ = z^5 := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hz' (by decide)
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*k)).2
  apply Nat.le_of_mul_le_mul_right (c := 128*z^3) _ (by positivity)
  calc
    _ = hit n z k * (256*z^3*k) := by ring
    _ ≤ hit n z k * (z^6*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hden)
    _ ≤ n := Nat.div_mul_le_self ..
    _ ≤ _ := hnat

/-! An optional fully finite version of the sampling cutoff. `rate` is the
penalty per vertex in a test. Splitting `√n` into eleven blocks gives eleven
factors of first-moment decay; only ten are needed to pay for `n^5` tests. -/

/-- Per-vertex factor in the two-pool finite sampling estimate. -/
noncomputable def rate (k : ℕ) : ℝ := 1 - (1/(2*(k : ℝ)))^2

private theorem rate_info {k : ℕ} (hk : 0 < k) :
    0 ≤ rate k ∧ rate k ≤ 1 ∧ 1-rate k = 1/(((2*k)^2 : ℕ) : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h : (1 : ℝ)/(2*(k : ℝ)) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h0 : (0 : ℝ) ≤ 1/(2*(k : ℝ)) := by positivity
  unfold rate
  refine ⟨?_, by linarith [sq_nonneg (1/(2*(k : ℝ)))], ?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg h0 zero_le_one)]
  · push_cast; ring

private theorem rate_moment (k b : ℕ) (hk : 0 < k) : (b : ℝ)*(rate k)^b ≤ (((2*k)^2 : ℕ) : ℝ) := by
  obtain ⟨h0,h1,he⟩ := rate_info hk
  have hs : (b : ℝ)*(rate k)^b ≤ ∑ i ∈ Finset.range b, (rate k)^i := calc
    _ = ∑ _i ∈ Finset.range b, (rate k)^b := by simp
    _ ≤ _ := Finset.sum_le_sum fun _ hi ↦ pow_le_pow_of_le_one h0 h1 (Finset.mem_range.1 hi).le
  apply (div_le_one (by positivity : (0 : ℝ) < (((2*k)^2 : ℕ) : ℝ))).1
  rw [div_eq_mul_one_div, ← he]
  exact (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h1)).trans
    ((geom_sum_mul_neg (rate k) b).le.trans (sub_le_self _ (pow_nonneg h0 _)))

private theorem sample_tail {n z k : ℕ} (hz : 200 ≤ z) (hn : z^1000 ≤ n) (hk : 0 < k) (hkz : k ≤ z) :
    (n : ℝ)^5 * ((k : ℝ)*(rate k)^n.sqrt) < 1/2 := by
  let b := n.sqrt / 11
  let D := (2*k)^2
  have hz' : 0 < z := by omega
  have hs : z^50 ≤ n.sqrt := Nat.le_sqrt'.2 (by rw [← pow_mul]; exact pow_small hz' hn (by decide))
  have hbank : z^49 ≤ b := (Nat.le_div_iff_mul_le (by decide : 0 < 11)).2 <| calc
    z^49*11 ≤ z^49*z := Nat.mul_le_mul_left _ (by omega)
    _ = z^50 := (pow_succ ..).symm
    _ ≤ _ := hs
  have hb : 0 < b := (pow_pos hz' _).trans_le hbank
  have hcoeff : 2*22^10*k*D^11 < b := calc
    _ ≤ z*z^10*z*(z^3)^11 := by
      have hD : D ≤ z^3 := calc
        _ = 4*k^2 := by dsimp [D]; ring
        _ ≤ z*z^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hkz _)
        _ = _ := (pow_succ' ..).symm
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)) hkz)
        (Nat.pow_le_pow_left hD _)
    _ = z^45 := by ring
    _ < z^49 := Nat.pow_lt_pow_right (by omega) (by decide)
    _ ≤ b := hbank
  have hs' : n.sqrt+1 ≤ 22*b := calc
    _ ≤ 11*(b+1) := Nat.lt_mul_div_succ n.sqrt (by decide)
    _ ≤ _ := by omega
  have hnr : (n : ℝ) ≤ (22*(b : ℝ))^2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left hs' 2)
  obtain ⟨h0,h1,_⟩ := rate_info hk
  have hblock : rate k ^ n.sqrt ≤ (rate k ^ b)^11 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 (Nat.div_mul_le_self ..)
  have hqr : (b : ℝ)*(rate k)^b ≤ D := rate_moment k b hk
  have hpos : 0 < (2 : ℝ)*b := by positivity
  apply (mul_lt_mul_iff_left₀ hpos).1
  calc
    _ ≤ ((22*(b : ℝ))^2)^5 * ((k : ℝ)*((rate k)^b)^11) * (2*b) := by gcongr
    _ = (2*22^10*(k : ℝ))*((b : ℝ)*(rate k)^b)^11 := by ring
    _ ≤ (2*22^10*(k : ℝ))*(D : ℝ)^11 := by gcongr
    _ < b := by exact_mod_cast hcoeff
    _ = (1/2 : ℝ)*(2*b) := by ring

private theorem part_base {n z : ℕ} (hz : 0 < z) :
    (n : ℝ)/z - d z*n = (n : ℝ)/(2*z) := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hz
  unfold d; field_simp; ring

private theorem part_order_of_real {n z u : ℕ} (hz : 0 < z) (hu : (n : ℝ)/z - d z*n ≤ u) :
    n ≤ 2*z*u := by
  have hp : 0 < (z : ℝ) := by exact_mod_cast hz
  rw [part_base hz] at hu
  have h := (div_le_iff₀ (by positivity : 0 < 2*(z : ℝ))).1 hu
  rw [mul_comm] at h; exact_mod_cast h

private theorem part_count_of_real {n z t : ℕ} (hz : 0 < z) (hn : 0 < n)
    (ht : (t : ℝ)*((n : ℝ)/z - d z*n) ≤ n) : t ≤ 2*z := by
  have hp : 0 < (z : ℝ) := by exact_mod_cast hz
  rw [part_base hz, ← mul_div_assoc] at ht
  have h := (div_le_iff₀ (by positivity : 0 < 2*(z : ℝ))).1 ht
  rw [mul_comm (t : ℝ)] at h
  have h' : n*t ≤ n*(2*z) := by exact_mod_cast h
  exact Nat.le_of_mul_le_mul_left h' hn

/-- Moving a multiplicative constant outside a floor costs at most one
extra unit *before* scaling. In particular this also works when `a < b`. -/
theorem scale_div_le (c a : ℕ) {b : ℕ} (hb : 0 < b) : c*a/b ≤ c*(a/b+1) := by
  apply Nat.div_le_of_le_mul
  exact (Nat.mul_le_mul_left c (Nat.lt_mul_div_succ a hb).le).trans_eq (by ac_rfl)

/-- Summing independently rounded-down loads never exceeds rounding down the sum. -/
theorem sum_floor_le {ι : Type*} (I : Finset ι) (a : ι → ℕ) {b : ℕ} (hb : 0 < b) :
    ∑ i ∈ I, a i/b ≤ (∑ i ∈ I, a i)/b := by
  apply (Nat.le_div_iff_mul_le hb).2
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ Nat.div_mul_le_self (a i) b

/-- All the numerical obligations at a single near-dense node. The parameters
`u`, `t`, `h`, `m`, etc. of the fields are implicit: one certificate works
simultaneously for every cluster, every test, and both pools. -/
structure Bounds (n z k : ℕ) : Prop where
  -- Basic scale and cut-partition facts.
  n_pos : 0 < n
  z_pos : 0 < z
  k_pos : 0 < k
  R_pos : 0 < R n z
  cap0_pos : 0 < Λ0 n z
  cap1_pos : 0 < Λ1 n z
  T_pos : 0 < T z
  density : 0 < d z ∧ d z ≤ 1
  residual_density : 0 < d' z ∧ d' z ≤ 1
  part_order : ∀ {u : ℕ}, (n : ℝ)/z - d z*n ≤ u → n ≤ 2*z*u
  part_count : ∀ {t : ℕ}, (t : ℝ)*((n : ℝ)/z - d z*n) ≤ n → t ≤ 2*z
  cluster_two : ∀ {u}, n ≤ 2*z*u → 2 ≤ u
  pair_count : ∀ {t}, t ≤ 2*z → t^2 ≤ 4*z^2
  poor_edges : ∀ {t}, t ≤ 2*z → t^2*(n*z^40) ≤ M n z
  -- High vertices, discarded edges and batches (including per-part hub charges).
  high_quot : 2*M n z / R n z ≤ 16*z^62
  high_bound : ∀ {h}, h*(R n z+1) ≤ 2*M n z → h ≤ 16*z^62
  high_cost : ∀ {h}, h ≤ 16*z^62 → h^2 + 2*z*h ≤ n
  batch_cost : ∀ {t}, t ≤ 2*z → (t^2+t)*(3*R n z+1) + t + n + 2*M n z/R n z ≤ 2*n
  batch_simple : ∀ {t}, t ≤ 2*z → t^2*3*R n z + t + n + M n z/R n z ≤ 2*n
  paid_cost : ∀ {t h batches}, t ≤ 2*z → h ≤ 16*z^62 → batches ≤ 2*n →
    h^2 + t*h + 4*batches + 10*n ≤ 19*n
  -- Poor router. The factor ten also covers changes to the *numerators* of floors.
  poor_length : 2*⌈8 / d z⌉₊ + 2 ≤ L z
  local_length : L z ≤ z^2
  poor_margin : ∀ {h}, h ≤ 16*z^62 → 10*(Z0 n z h + 2*T0 n z + 1) ≤ slice n z 11
  poor_cap : ∀ {h p m b}, h ≤ 16*z^62 → p ≤ 10*(h+3*R n z) → m ≤ 10*M n z → b ≤ 10*R n z →
    p + m*L z/Λ0 n z + b*(L z+1) + 2*(10*T0 n z) ≤ slice n z 11
  poor_room_nat : ∀ {h}, h ≤ 16*z^62 → Z0 n z h + 2*T0 n z ≤ slice n z 6
  cut_slack : ∀ {u}, n ≤ 2*z*u → (↑(slice n z 6) : ℝ) < (d' z)^2*u/4
  poor_room : ∀ {u h}, n ≤ 2*z*u → h ≤ 16*z^62 →
    (↑(Z0 n z h + 2*T0 n z) : ℝ) < (d z)^2*u/4
  deletion_room : ∀ {u}, n ≤ 2*z*u → (T0 n z : ℝ) < d z*u/8
  -- Local tests before and after sampling; `f` is the original test cardinality.
  test_count : ∀ {t}, t ≤ 2*z → t*(2*n^2) ≤ n^5
  test_size : ∀ {u}, n ≤ 2*z*u → (n : ℝ)/(128*(z : ℝ)^3) ≤ (d' z)^2*u/4
  test_sqrt : ∀ {u}, n ≤ 2*z*u → Real.sqrt n ≤ (d' z)^2*u/4
  test_nat_sqrt : ∀ {u f : ℕ}, n ≤ 2*z*u → (d' z)^2*u/4 ≤ f → n.sqrt ≤ f
  sampler_tail : (n : ℝ)^5*((k : ℝ)*(rate k)^n.sqrt) < 1/2
  sampler_edges : ∀ {i}, i ≤ 4*z^2 → 4*(k*i*(2*k+1)*n*(2*k)^2) ≤ n*z^40
  sampled_floor : ∀ {u f : ℕ}, n ≤ 2*z*u → (d' z)^2*u/4 ≤ f → hit n z k ≤ f/(2*k)
  sampled_hit : ∀ {u f s : ℕ}, n ≤ 2*z*u → (d' z)^2*u/4 ≤ f → f ≤ (2*k)*s → hit n z k ≤ s
  strong_hit : ∀ {u f s : ℕ}, n ≤ 2*z*u → (d' z)^2*u/4 ≤ f → f ≤ (2*k)*s → (n/z^5)/(2*k) < s
  -- Rich routing, including reservation of four entry edges for each of two pools.
  rich_length : ell z ≤ z^4
  cluster_length : ∀ {t}, t ≤ 2*z → (t+1)*(2*⌈8 / d' z⌉₊ + 4) ≤ ell z
  rich_sat : Z1 n z ≤ 2*z^20
  rich_margin : 10*(Z1 n z + 2*d1 n z + ell z + T z + 1) + 1 ≤ slice n z 15
  rich_room : Z1 n z + 2*d1 n z < hit n z k
  rich_room_spare : 10*(Z1 n z + 2*d1 n z + ell z + T z + 1) < n/(100*k*z^5)
  rich_room_six : 6*(Z1 n z + 2*d1 n z + ell z + T z + 12 + 8*n/T z + 1) < hit n z k
  entrance_room : 12 + 8*n/T z + T z ≤ hit n z k
  entrance_spare : 10*(12 + 8*n/T z + T z) < hit n z k
  four_entries : ∀ {u f s : ℕ}, n ≤ 2*z*u → (d' z)^2*u/4 ≤ f → f ≤ (2*k)*s →
    4 + 2*n*4/T z + T z + 2*4 ≤ s
  bridge_floor : ∀ {m}, n*z^40 ≤ m → 10*(bridgeLoss n z + 1) < m/(8*k^2)
  bridge_room : ∀ {m e}, n*z^40 ≤ m → m ≤ (8*k^2)*e → 2*n*Z1 n z + 2*(n*ell z) < e

/-- **The numerical scale package.** No cutoff depending on `k` is hidden in
this statement. For example, `B := bounds hk hkz hz hn` supplies
`B.poor_room hu (B.high_bound hh)`, `B.sampled_hit hu hf hs`, and
`B.bridge_room hm he`. Here `hu : n ≤ 2*z*u`; if one's partition estimate is
real-valued, obtain it by `B.part_order` instead. -/
theorem bounds {n z k : ℕ} (hk : 2 ≤ k) (hkz : k ≤ z) (hz : 200 ≤ z) (hn : z^1000 ≤ n) :
    Bounds n z k := by
  have hz' : 0 < z := by omega
  have hk' : 0 < k := by omega
  have hn' : 0 < n := (pow_pos hz' 1000).trans_le hn
  have hp : 0 < (z : ℝ) := Nat.cast_pos.mpr hz'
  have h200 : (200 : ℝ) ≤ z := by exact_mod_cast hz
  have hd : 0 < d z := by unfold d; positivity
  have hd1 : d z ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < 2*z)).2 (by linarith)
  have hd' : 0 < d' z := div_pos hd (by norm_num)
  have hhalf : d' z ≤ d z := by unfold d'; linarith
  obtain ⟨hL0,hL,hℓ⟩ := lengths hz
  have hpur {h} (hh : h ≤ 16*z^62) := poor_margin hz hn hL hh
  have hRich := rich_margin hz hn hℓ
  have hRH := hRich.trans ((slice_antitone hz' (by decide : 7 ≤ 15)).trans (hit_lo hz' hk' hkz))
  have hEnt := entrances hz hn hk' hkz
  have hR10 := (absorb (n := n) hz' (show 10 ≤ z by omega) (by decide : 1+7 ≤ 15)).trans (hit_lo hz' hk' hkz)
  have hPN {h} (hh : h ≤ 16*z^62) : Z0 n z h + 2*T0 n z ≤ slice n z 6 := by
    have hs := (hpur hh).trans (slice_antitone hz' (by decide : 6 ≤ 11))
    omega
  have hbr {m} (hm : n*z^40 ≤ m) := bridges hz hn hk' hkz hℓ hm
  have hcost {t} (ht : t ≤ 2*z) := batch_cost hz hn ht
  have hPairs {t : ℕ} (ht : t ≤ 2*z) : t^2 ≤ 4*z^2 := (Nat.pow_le_pow_left ht _).trans_eq (by ring)
  refine {
    n_pos := hn', z_pos := hz', k_pos := hk', R_pos := slice_pos hz' hn (by decide)
    cap0_pos := slice_pos hz' hn (by decide), cap1_pos := slice_pos hz' hn (by decide)
    T_pos := pow_pos hz' _, density := ⟨hd, hd1⟩, residual_density := ⟨hd', hhalf.trans hd1⟩
    part_order := part_order_of_real hz', part_count := part_count_of_real hz' hn'
    cluster_two := ?_, pair_count := hPairs, poor_edges := ?_
    high_quot := poor_div hz' hn, high_bound := high_of_degree hz' hn, high_cost := high_cost hz hn
    batch_cost := hcost, batch_simple := ?_, paid_cost := ?_, poor_length := hL0, local_length := hL
    poor_margin := hpur, poor_cap := ?_, poor_room_nat := hPN, cut_slack := cut_slack hz hn, poor_room := ?_, deletion_room := ?_
    test_count := ?_, test_size := test_size hz', test_sqrt := sqrt_size hz hn, test_nat_sqrt := ?_
    sampler_tail := sample_tail hz hn hk' hkz, sampler_edges := ?_, sampled_floor := sampled hz hk', sampled_hit := ?_, strong_hit := ?_
    rich_length := hℓ, cluster_length := ?_, rich_sat := rich_sat hz' hn hℓ, rich_margin := hRich
    rich_room := by omega, rich_room_spare := (Nat.add_one_le_iff.1 hRH).trans_le (hit_hi hz hk')
    rich_room_six := by omega, entrance_room := by omega, entrance_spare := Nat.add_one_le_iff.1 hEnt
    four_entries := ?_, bridge_floor := hbr, bridge_room := ?_ }
  · intro u hu
    have h4z : 4*z ≤ n := calc
      4*z ≤ z*z := Nat.mul_le_mul_right _ (by omega)
      _ = z^2 := (pow_two _).symm
      _ ≤ _ := pow_small hz' hn (by decide)
    apply Nat.le_of_mul_le_mul_left (c := 2*z) _ (by positivity)
    calc 2*z*2 = 4*z := by ring
         _ ≤ _ := h4z.trans hu
  · intro t ht
    exact (Nat.mul_le_mul_right _ (hPairs ht)).trans_eq (by unfold M; ring)
  · intro t ht
    apply le_trans _ (hcost ht)
    have hcl : t^2*3*R n z ≤ (t^2+t)*(3*R n z+1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_succ _)
    have hm : M n z / R n z ≤ 2*M n z / R n z := Nat.div_le_div_right (by omega)
    omega
  · intro t h batches ht hh hb
    have hcost' := high_cost hz hn hh
    have hth := Nat.mul_le_mul_right h ht
    omega
  · intro h p m b hh hp' hm hb
    have hsat : m*L z/Λ0 n z ≤ 10*(M n z*L z/Λ0 n z + 1) := calc
      _ ≤ 10*M n z*L z/Λ0 n z := Nat.div_le_div_right (Nat.mul_le_mul_right _ hm)
      _ ≤ _ := by rw [mul_assoc]; exact scale_div_le _ _ (slice_pos hz' hn (by decide))
    have hbatch : b*(L z+1) ≤ 10*(R n z*(L z+1)) := (Nat.mul_le_mul_right _ hb).trans_eq (mul_assoc ..)
    apply le_trans _ (hpur hh)
    unfold Z0; omega
  · intro u h hu hh
    calc
      _ ≤ (↑(slice n z 6) : ℝ) := Nat.cast_le.mpr (hPN hh)
      _ < (d' z)^2*u/4 := cut_slack hz hn hu
      _ ≤ _ := by gcongr
  · intro u hu
    have hs := hPN (h := 0) (Nat.zero_le _)
    have hd2 : (d' z)^2 ≤ d' z := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left (hhalf.trans hd1) hd'.le
    calc
      _ ≤ (↑(slice n z 6) : ℝ) := by exact_mod_cast (show T0 n z ≤ slice n z 6 by omega)
      _ < (d' z)^2*u/4 := cut_slack hz hn hu
      _ ≤ d' z*u/4 := by gcongr
      _ = _ := by unfold d'; ring
  · intro t ht
    have h2z : 2*z ≤ n := calc
      2*z ≤ z^2 := by simpa [pow_two] using Nat.mul_le_mul_right z (show 2 ≤ z by omega)
      _ ≤ n := pow_small hz' hn (by decide)
    have h2n : 2 ≤ n := by omega
    calc
      _ ≤ n*(n*n^2) := Nat.mul_le_mul (ht.trans h2z) (Nat.mul_le_mul_right _ h2n)
      _ = n^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hn' (by decide)
  · intro u f hu hf
    exact Nat.cast_le.mp (Real.nat_sqrt_le_real_sqrt.trans ((sqrt_size hz hn hu).trans hf))
  · intro i hi
    calc
      _ ≤ 4*(z*(4*z^2)*(3*z)*n*(2*z)^2) := by gcongr; omega
      _ = n*(192*z^6) := by ring
      _ ≤ n*(z*z^6) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = n*z^7 := by rw [pow_succ' z 6]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz' (by decide))
  · intro u f s hu hf hs
    exact (sampled hz hk' hu hf).trans (Nat.div_le_of_le_mul hs)
  · intro u f s hu hf hs
    have h := test_product hz' hu hf
    have hfp : 0 < f := by by_contra! hzero; simp [Nat.eq_zero_of_le_zero hzero] at h; omega
    have hden : 128*z^3 < z^5 := calc
      _ < z*z^3 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hz' _)
      _ = z^4 := (pow_succ' ..).symm
      _ ≤ _ := Nat.pow_le_pow_right hz' (by decide)
    have hf' : n/z^5 < f := (Nat.div_lt_iff_lt_mul (pow_pos hz' _)).2
      (h.trans_lt (Nat.mul_lt_mul_of_pos_left hden hfp))
    exact Nat.div_lt_of_lt_mul (hf'.trans_le hs)
  · intro t ht; exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ht 1)
  · intro u f s hu hf hs
    have htot := (sampled hz hk' hu hf).trans (Nat.div_le_of_le_mul hs)
    rw [show 2*n*4 = 8*n by ring]; omega
  · intro m e hm he
    have hs := (hbr hm).trans_le (Nat.div_le_of_le_mul he)
    change bridgeLoss n z < e
    omega

/-- Sum a per-class greedy-color bound plus the cost of splitting colors into
batches. Floors are taken in each class, not after pooling the class sizes. -/
theorem Bounds.batch_sum {n z k t : ℕ} (B : Bounds n z k) {ι : Type*} (I : Finset ι)
    (colors edges batches : ι → ℕ) (ht : t ≤ 2*z)
    (hc : ∑ i ∈ I, colors i ≤ (t^2+t)*(3*R n z+1) + t + n)
    (he : ∑ i ∈ I, edges i ≤ 2*M n z)
    (hb : ∀ i ∈ I, batches i ≤ colors i + edges i/R n z) : ∑ i ∈ I, batches i ≤ 2*n := by
  calc
    _ ≤ ∑ i ∈ I, (colors i + edges i/R n z) := Finset.sum_le_sum hb
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := Nat.add_le_add hc ((sum_floor_le I edges B.R_pos).trans (Nat.div_le_div_right he))
    _ ≤ _ := B.batch_cost ht

/-- Direct finite first-moment hypothesis for the sampler, without assuming an
unspecified large-`n` threshold. Any finite index type of tests works. -/
theorem Bounds.sampler_sum {n z k : ℕ} (B : Bounds n z k) {ι : Type*} (F : Finset ι) (size : ι → ℕ)
    (hnum : F.card ≤ n^5) (hsize : ∀ i ∈ F, n.sqrt ≤ size i) :
    ∑ i ∈ F, (k : ℝ)*(rate k)^size i < 1/2 := by
  obtain ⟨h0,h1,_⟩ := rate_info B.k_pos
  calc
    _ ≤ ∑ _i ∈ F, (k : ℝ)*(rate k)^n.sqrt := Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 h1 (hsize i hi)) (by positivity)
    _ = (F.card : ℝ)*((k : ℝ)*(rate k)^n.sqrt) := by simp
    _ ≤ (n : ℝ)^5*((k : ℝ)*(rate k)^n.sqrt) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
    _ < _ := B.sampler_tail

end EG.NearNums
