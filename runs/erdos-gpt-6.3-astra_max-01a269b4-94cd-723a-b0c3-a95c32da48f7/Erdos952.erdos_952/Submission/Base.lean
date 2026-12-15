import FormalConjecturesUtil

/-! Dyadic notation, paths and the split-prime coordinates. -/

noncomputable section
open Finset
open scoped BigOperators
namespace Moat

/-- Power of two, allowing negative exponents. -/
def E (i : ℤ) : ℝ := 2 ^ i

variable {a b c : ℤ}
@[simp] theorem E_pos (i : ℤ) : 0 < E i := zpow_pos (by norm_num) _
@[simp] theorem E_nonneg (i : ℤ) : 0 ≤ E i := (E_pos _).le
@[simp] theorem E_ne (i : ℤ) : E i ≠ 0 := (E_pos _).ne'
@[simp] theorem E_zero : E 0 = 1 := by norm_num [E]
@[simp] theorem E_one : E 1 = 2 := by norm_num [E]
@[simp] theorem E_le : E a ≤ E b ↔ a ≤ b := zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)
@[simp] theorem E_lt : E a < E b ↔ a < b := zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)
@[simp] theorem E_eq : E a = E b ↔ a = b := by simp [le_antisymm_iff]
@[simp] theorem E_mul (a b : ℤ) : E a * E b = E (a+b) := (zpow_add₀ (by norm_num : (2:ℝ) ≠ 0) _ _).symm
@[simp] theorem E_div (a b : ℤ) : E a / E b = E (a-b) := (zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0) _ _).symm
@[simp] theorem E_inv (a : ℤ) : (E a)⁻¹ = E (-a) := (zpow_neg _ _).symm
@[simp] theorem E_pow (a : ℤ) (k : ℕ) : E a ^ k = E (a * k) := by rw [E, E, zpow_mul, zpow_natCast]
theorem E_add (a : ℤ) : E a + E a = E (a+1) := by rw [← E_mul, E_one]; ring
theorem E_two_mul (a : ℤ) : 2 * E a = E (1+a) := by rw [← E_mul, E_one]
theorem E_mul_two (a : ℤ) : E a * 2 = E (a+1) := by rw [← E_mul, E_one]
theorem E_nat (n : ℕ) : E n = (2:ℝ)^n := zpow_natCast _ _
theorem E_natCast (n : ℕ) : (↑(2^n : ℕ) : ℝ) = E n := by rw [E_nat]; norm_cast
theorem one_le_E (ha : 0 ≤ a) : 1 ≤ E a := by simpa using (E_le.mpr ha)
theorem E_le_one (ha : a ≤ 0) : E a ≤ 1 := by simpa using (E_le.mpr ha)
theorem E_sum_le {x y : ℝ} (hx : x ≤ E a) (hy : y ≤ E a) : x+y ≤ E (a+1) := by
  rw [← E_add]; exact add_le_add hx hy

theorem logE (i : ℤ) : Real.log (E i) = i * Real.log 2 := Real.log_zpow _ _

theorem E_le_iff_log (i : ℤ) {x : ℝ} (hx : 0 < x) : E i ≤ x ↔ i * Real.log 2 ≤ Real.log x := by
  rw [← logE, Real.log_le_log_iff (E_pos _) hx]

theorem le_E_iff_log (i : ℤ) {x : ℝ} (hx : 0 < x) : x ≤ E i ↔ Real.log x ≤ i * Real.log 2 := by
  rw [← logE, Real.log_le_log_iff hx (E_pos _)]

/-- Coarse scale parameter `h`: enough to absorb polynomial factors in the dyadic
index `j` and the step bound `K`. -/
structure Scale (K j h : ℕ) : Prop where
  hK : 1 ≤ K
  hbig : 100 ≤ h
  hj : h ≤ j
  jle : j ≤ 2^h
  Kle : K ≤ 2^h

variable {K j h : ℕ}

theorem Scale.jE (s : Scale K j h) : (j:ℝ) ≤ E h := by rw [← E_natCast]; exact_mod_cast s.jle
theorem Scale.KE (s : Scale K j h) : (K:ℝ) ≤ E h := by rw [← E_natCast]; exact_mod_cast s.Kle

/-- The rational primes indexing our projections. -/
def SP := {p : ℕ // p.Prime ∧ p % 4 = 1}
deriving DecidableEq

def SP.p (i : SP) : ℕ := i.1

@[ext] theorem SP.ext {i k : SP} (h : i.p = k.p) : i = k := Subtype.ext h

theorem SP.inj : Function.Injective SP.p := fun _ _ h ↦ SP.ext h

theorem SP.prime (i : SP) : i.p.Prime := i.2.1
theorem SP.mod4 (i : SP) : i.p % 4 = 1 := i.2.2
instance (i : SP) : Fact i.p.Prime := ⟨i.prime⟩
instance (i : SP) : NeZero i.p := ⟨i.prime.ne_zero⟩

abbrev F (i : SP) := ZMod i.p

theorem SP.hasRoot (i : SP) : ∃ x : F i, x*x = -1 := by
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := i.p)).2 (by rw [i.mod4]; decide)
  exact ⟨x, hx.symm⟩

def SP.rt (i : SP) : F i := i.hasRoot.choose

theorem SP.rt_sq (i : SP) : i.rt*i.rt = -1 := i.hasRoot.choose_spec

def red (i : SP) : GaussianInt →+* F i := Zsqrtd.lift ⟨i.rt, by simpa using i.rt_sq⟩

theorem red_eq (i : SP) (x : GaussianInt) : red i x = x.re + x.im * i.rt := rfl

/-- Norm as a natural number. -/
def nn (z : GaussianInt) : ℕ := z.norm.natAbs

theorem nn_eq (z : GaussianInt) : nn z = z.re.natAbs^2 + z.im.natAbs^2 := by
  rw [nn, GaussianInt.natAbs_norm_eq, sq, sq]

theorem nn_int (z : GaussianInt) : (nn z : ℤ) = z.norm := Int.natAbs_of_nonneg (GaussianInt.norm_nonneg z)

theorem nn_pos {z : GaussianInt} : 0 < nn z ↔ z ≠ 0 := by
  rw [← Int.natCast_pos, nn_int, GaussianInt.norm_pos]

theorem dvd_nn (i : SP) {x : GaussianInt} (hx : red i x = 0) : i.p ∣ nn x := by
  rw [← Int.natCast_dvd_natCast, nn_int, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Zsqrtd.norm_def]
  rw [red_eq] at hx
  push_cast
  linear_combination ((x.re : F i) - (x.im : F i) * i.rt) * hx + (x.im : F i)^2 * i.rt_sq

theorem prod_dvd_nn (I : Finset SP) {x : GaussianInt} (hx : ∀ i ∈ I, red i x = 0) :
    (∏ i ∈ I, i.p) ∣ nn x := by
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime (fun i _ k _ hne ↦ ?_)
    (fun i hi ↦ Int.natCast_dvd_natCast.mpr (dvd_nn i (hx i hi)))
  exact Nat.Coprime.isCoprime ((Nat.coprime_primes i.prime k.prime).mpr (SP.inj.ne hne))

/-- A finite subfamily of a dyadic prime band. -/
def Band (j : ℕ) (I : Finset SP) : Prop := ∀ i ∈ I, 2^j ≤ i.p ∧ i.p < 2^(j+1)

variable {I J : Finset SP}
theorem Band.sub (hI : Band j I) (hs : J ⊆ I) : Band j J := fun i hi ↦ hI i (hs hi)

theorem Band.card (hI : Band j I) : I.card ≤ 2^(j+1) := by
  rw [← card_image_of_injective I SP.inj, ← card_range (2^(j+1))]
  exact card_le_card (image_subset_iff.mpr fun i hi ↦ mem_range.mpr (hI i hi).2)

theorem Band.lo (hI : Band j I) {i : SP} (hi : i ∈ I) : E j ≤ (i.p:ℝ) := by
  rw [← E_natCast]; exact_mod_cast (hI i hi).1

theorem Band.hi (hI : Band j I) {i : SP} (hi : i ∈ I) : (i.p:ℝ) ≤ E (j+1) := by
  rw [← Int.natCast_add_one, ← E_natCast]; exact_mod_cast (hI i hi).2.le

theorem Band.spacing (hI : Band j I) {x y : GaussianInt} (hne : x ≠ y)
    (hx : ∀ i ∈ I, red i x = red i y) : 2^(j*I.card) ≤ nn (x-y) := by
  refine le_trans ?_ (Nat.le_of_dvd (nn_pos.mpr (sub_ne_zero.mpr hne))
    (prod_dvd_nn I (fun i hi ↦ by rw [map_sub, hx i hi, sub_self])))
  rw [pow_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod' fun i hi ↦ (hI i hi).1

/-- A lattice box, with the origin as centre. -/
def Box (x : GaussianInt) (r : ℕ) : Prop := x.re.natAbs ≤ r ∧ x.im.natAbs ≤ r

variable {x y : GaussianInt} {r s : ℕ}
theorem Box.add (hx : Box x r) (hy : Box y s) : Box (x+y) (r+s) := by
  simp only [Box, Zsqrtd.re_add, Zsqrtd.im_add] at *; omega

theorem Box.neg (hx : Box x r) : Box (-x) r := by simpa [Box] using hx

theorem Box.sub (hx : Box x r) (hy : Box y s) : Box (x-y) (r+s) := by
  simpa [sub_eq_add_neg] using hx.add hy.neg

theorem Box.mono (hx : Box x r) (h : r ≤ s) : Box x s := ⟨hx.1.trans h, hx.2.trans h⟩

theorem Box.nn (hx : Box x r) : Moat.nn x ≤ 2 * r^2 := by
  rw [nn_eq, two_mul]; exact add_le_add (Nat.pow_le_pow_left hx.1 _) (Nat.pow_le_pow_left hx.2 _)

theorem Box.smul (hx : Box x r) (m : ℕ) : Box (m • x) (m*r) := by
  simp only [Box, nsmul_eq_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_natCast,
    Zsqrtd.im_natCast, zero_mul, mul_zero, add_zero, Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨Nat.mul_le_mul_left _ hx.1, Nat.mul_le_mul_left _ hx.2⟩

/-- Path on indices `0,..,N−1`. Lipschitz form of the step bound. -/
structure Walk (K N : ℕ) (z : ℕ → GaussianInt) : Prop where
  inj : Set.InjOn z (Set.Iio N)
  lip : ∀ a b : ℕ, a < N → b < N → Box (z a-z b) (K * a.dist b)

variable {N M : ℕ} {z : ℕ → GaussianInt}

theorem Walk.sub (hz : Walk K N z) {t : ℕ} (ht : t+M ≤ N) : Walk K M (fun s ↦ z (t+s)) := by
  refine ⟨fun a ha b hb he ↦ Nat.add_left_cancel (hz.inj (x₁ := t+a) (x₂ := t+b) ?_ ?_ he), ?_⟩
  · simp only [Set.mem_Iio] at *; omega
  · simp only [Set.mem_Iio] at *; omega
  intro a b ha hb
  simpa [Nat.dist, Nat.add_sub_add_left] using hz.lip (t+a) (t+b) (by omega) (by omega)

theorem Walk.diam (hz : Walk K N z) {a b : ℕ} (ha : a < N) (hb : b < N) :
    Box (z a-z b) (K*N) :=
  (hz.lip a b ha hb).mono (Nat.mul_le_mul_left _ (by unfold Nat.dist; omega))

/-- Admissibility, needed only at the endpoint. -/
def Avoid (M N : ℕ) (z : ℕ → GaussianInt) : Prop :=
  ∀ i : SP, i.p ≤ M → ∀ t : ℕ, t < N → red i (z t) ≠ 0

theorem Avoid.sub {P t : ℕ} (hz : Avoid P N z) (ht : t+M ≤ N) :
    Avoid P M (fun s ↦ z (t+s)) := fun i hi s hs ↦ hz i hi _ (by omega)

/-- Nonnegative subprobability density on a prime field. -/
structure Test (i : SP) (b : ℕ) where
  val : F i → ℝ
  lo : ∀ a, 0 ≤ val a
  hi : ∀ a, val a ≤ E b
  mass : ∑ a, val a ≤ (i.p:ℝ)

abbrev Tests (b : ℕ) := (i : SP) → Test i b
instance {i : SP} {b : ℕ} : CoeFun (Test i b) (fun _ ↦ F i → ℝ) := ⟨Test.val⟩

end Moat

namespace Mathlib.Meta.Positivity
open Lean.Meta Qq Moat

/-- Dyadic quantities appearing in the estimates are strictly positive. -/
@[positivity Moat.E _]
meta def evalMoatE : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(Moat.E $i) =>
    assertInstancesCommute
    pure (.positive q(Moat.E_pos $i))
  | _, _, _ => failure
end Mathlib.Meta.Positivity
