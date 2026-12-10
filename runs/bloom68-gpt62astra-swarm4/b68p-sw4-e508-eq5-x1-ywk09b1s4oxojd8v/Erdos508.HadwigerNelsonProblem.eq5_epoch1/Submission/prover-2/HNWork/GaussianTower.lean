import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic

/-!
# The split Gaussian denominator tower at 5

Arithmetic for §1 of `hnlab/regular/REPORT.md`. All the groups live in the same physical `ℂ`.
`away d` clears powers of one Gaussian denominator. The two denominators used are `13 * π`
(inverting this inverts both factors) and `65 = κ * (13 * π)`.

* `B0_le_iff`, `B_le_iff`, `B_eq_iUnion`, `v_image_Bn`, `w_image_Bn` identify the rings and tower.
* `gaussian_int_rep` uses Bézout and conjugation, rather than a choice of compatible Hensel roots.
  `base_dvd_iff` descends through localization; `levelEquiv` and `stepEquiv` are actual quotient maps.
* `w_mod_twentyfive` determines the lift of the primitive root. `order_wResidue` uses the
  prime-power lifting theorem, and `realizes_unit` acts on all cosets at once.
* `shifted_order`, `difference_cancellation`, and `eventually_pairAverage_zero` are the
  frequency-side results. `norm_pairAverage_le_one` supplies the uniform bound. The last two
  theorems use precisely `B →+ AddCircle (1 : ℝ)`; no disintegration or Haar assertion is assumed.
-/

namespace HNWork.GaussianTower

noncomputable section

local notation "G" => GaussianInt
local notation "E" => GaussianInt.toComplex

def piG : G := ⟨1, 2⟩
def kappaG : G := ⟨1, -2⟩
def etaG : G := ⟨2, 3⟩
def etaBarG : G := ⟨2, -3⟩
def den : G := 13 * piG

abbrev π₅ : ℂ := E piG
abbrev κ : ℂ := E kappaG
abbrev η : ℂ := E etaG
abbrev η' : ℂ := E etaBarG

def v : ℂ := π₅ / κ
def w : ℂ := η / η'

lemma pi_mul_kappa : piG * kappaG = 5 := by decide
lemma eta_mul_bar : etaG * etaBarG = 13 := by decide
lemma kappa_mul_den : kappaG * den = 65 := by decide
lemma star_piG : star piG = kappaG := by decide
lemma star_kappaG : star kappaG = piG := by decide
lemma coprime_kappa_pi : IsCoprime kappaG piG :=
  ⟨⟨2, -2⟩, 3, by decide⟩
lemma coprime_kappa_den : IsCoprime kappaG den :=
  ⟨⟨8, -10⟩, 1, by decide⟩

lemma pi_ne_zero : π₅ ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr (by decide)
lemma kappa_ne_zero : κ ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr (by decide)
lemma eta_ne_zero : η ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr (by decide)
lemma etaBar_ne_zero : η' ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr (by decide)
lemma den_ne_zero : E den ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr (by decide)
lemma v_ne_zero : v ≠ 0 := div_ne_zero pi_ne_zero kappa_ne_zero
lemma w_ne_zero : w ≠ 0 := div_ne_zero eta_ne_zero etaBar_ne_zero

lemma norm_v : ‖v‖ = 1 := by
  have he : ‖κ‖ = ‖π₅‖ := by
    change ‖E kappaG‖ = _; rw [← star_piG, GaussianInt.toComplex_star, Complex.norm_conj]
  rw [v, norm_div, he, div_self (norm_ne_zero_iff.mpr pi_ne_zero)]

lemma norm_w : ‖w‖ = 1 := by
  have he : ‖η'‖ = ‖η‖ := by
    change ‖E etaBarG‖ = _
    rw [show etaBarG = star etaG by decide, GaussianInt.toComplex_star, Complex.norm_conj]
  rw [w, norm_div, he, div_self (norm_ne_zero_iff.mpr eta_ne_zero)]

/-- For nonzero `d`, the subring `ℤ[i,1/d]` of `ℂ`, by clearing a common denominator. -/
def away (d : G) : Subring ℂ where
  carrier := {z | ∃ (n : ℕ) (a : G), z * E d ^ n = E a}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨m,a,ha⟩ ⟨n,b,hb⟩
    refine ⟨m+n, a*d^n+b*d^m, ?_⟩
    simp only [map_add, map_mul, map_pow, ← ha, ← hb, pow_add]; ring
  mul_mem' := by
    rintro x y ⟨m,a,ha⟩ ⟨n,b,hb⟩
    refine ⟨m+n, a*b, ?_⟩
    simp only [map_mul, ← ha, ← hb, pow_add]; ring
  neg_mem' := by
    rintro x ⟨m,a,ha⟩
    exact ⟨m, -a, by simp [ha]⟩

lemma embed_mem_away (d a : G) : E a ∈ away d := ⟨0, a, by simp⟩

lemma inv_mem_away_of_dvd {d e : G} (hd : E d ≠ 0) (he : e ∣ d) : (E e)⁻¹ ∈ away d := by
  obtain ⟨a, rfl⟩ := he
  rw [map_mul] at hd
  exact ⟨1, a, by simp [map_mul, (mul_ne_zero_iff.mp hd).1]⟩

lemma away_le_of_dvd {d e : G} (h : d ∣ e) : away d ≤ away e := by
  obtain ⟨c, rfl⟩ := h
  rintro x ⟨n,a,ha⟩
  exact ⟨n, a*c^n, by simp [map_mul, mul_pow, ← mul_assoc, ha]⟩

/-- `ℤ[i,π⁻¹,1/13]`. -/
def B0 : Subring ℂ := away den
/-- `ℤ[i,1/65]`. -/
def B : Subring ℂ := away 65
/-- Multiplication by `κ^n` clears precisely the denominators of level `n`. -/
def Bn (n : ℕ) : AddSubgroup ℂ := B0.toAddSubgroup.comap (AddMonoidHom.mulLeft (κ^n))

theorem mem_Bn {z : ℂ} {n : ℕ} : z ∈ Bn n ↔ κ^n*z ∈ B0 := Iff.rfl

@[simp] theorem Bn_zero : Bn 0 = B0.toAddSubgroup := by ext; simp [mem_Bn]

lemma B0_le_B : B0 ≤ B := away_le_of_dvd ⟨kappaG, (mul_comm ..).trans kappa_mul_den |>.symm⟩
lemma kappa_mem : κ ∈ B0 := embed_mem_away _ _
lemma pi_mem : π₅ ∈ B0 := embed_mem_away _ _
lemma pi_inv_mem : π₅⁻¹ ∈ B0 := inv_mem_away_of_dvd den_ne_zero (dvd_mul_left ..)
lemma inv13_mem : (13 : ℂ)⁻¹ ∈ B0 := by
  change _ ∈ away den
  rw [← map_ofNat E 13]
  exact inv_mem_away_of_dvd den_ne_zero (show (13 : G) ∣ den from dvd_mul_right ..)
lemma kappa_inv_mem_B : κ⁻¹ ∈ B := inv_mem_away_of_dvd (d := 65) (by norm_num)
  ⟨den, kappa_mul_den.symm⟩

/-- Generator characterization: this is the *smallest* subring inverting the specified
Gaussian denominator, not merely a ring containing the generators. -/
theorem away_le_iff {d : G} (hd : E d ≠ 0) (R : Subring ℂ) :
    away d ≤ R ↔ Complex.I ∈ R ∧ (E d)⁻¹ ∈ R := by
  constructor
  · intro h
    refine ⟨?_, h (inv_mem_away_of_dvd hd dvd_rfl)⟩
    simpa [GaussianInt.toComplex_def] using h (embed_mem_away d (⟨0,1⟩ : G))
  · rintro ⟨hi,hd'⟩ x ⟨m,a,ha⟩
    have hga : E a ∈ R := by
      rw [GaussianInt.toComplex_def]
      exact R.add_mem (intCast_mem R _) (R.mul_mem (intCast_mem R _) hi)
    have hb := R.mul_mem hga (R.pow_mem hd' m)
    rwa [← ha, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hd)] at hb

theorem B0_le_iff (R : Subring ℂ) :
    B0 ≤ R ↔ Complex.I ∈ R ∧ π₅⁻¹ ∈ R ∧ (13 : ℂ)⁻¹ ∈ R := by
  constructor
  · intro h
    exact ⟨((away_le_iff den_ne_zero R).1 h).1, h pi_inv_mem, h inv13_mem⟩
  · rintro ⟨hi,hp,hq⟩
    apply (away_le_iff den_ne_zero R).2
    exact ⟨hi, by simpa only [den, map_mul, map_ofNat, mul_inv_rev] using R.mul_mem hp hq⟩

theorem B_le_iff (R : Subring ℂ) : B ≤ R ↔ Complex.I ∈ R ∧ (65 : ℂ)⁻¹ ∈ R := by
  simpa only [B, map_ofNat] using away_le_iff (d := 65) (by norm_num) R

lemma countable_away {d : G} (hd : E d ≠ 0) : Countable (away d) := by
  let f (p : ℕ × ℤ × ℤ) : away d :=
    ⟨E (⟨p.2.1, p.2.2⟩ : G) / E d^p.1, p.1, _, div_mul_cancel₀ _ (pow_ne_zero _ hd)⟩
  apply Function.Surjective.countable (f := f)
  rintro ⟨z,n,a,ha⟩
  exact ⟨(n,a.re,a.im), Subtype.ext ((div_eq_iff (pow_ne_zero n hd)).mpr ha.symm)⟩

instance : Countable B := countable_away (d := 65) (by norm_num)
instance : Countable B0 := countable_away den_ne_zero

lemma w_mem : w ∈ B0 := by
  have h : η * η' = 13 := by rw [← map_mul E, eta_mul_bar, map_ofNat]
  have hw : w = (η * η) * 13⁻¹ := by
    rw [← h, w, div_eq_mul_inv, mul_inv_rev]; field_simp [eta_ne_zero, etaBar_ne_zero]
  exact hw ▸ B0.mul_mem (B0.mul_mem (embed_mem_away _ _) (embed_mem_away _ _)) inv13_mem

lemma w_inv_mem : w⁻¹ ∈ B0 := by
  have h : η * η' = 13 := by rw [← map_mul E, eta_mul_bar, map_ofNat]
  have hw : w⁻¹ = (η' * η') * 13⁻¹ := by
    rw [← h, w, inv_div, div_eq_mul_inv, mul_inv_rev]; field_simp [eta_ne_zero, etaBar_ne_zero]
  exact hw ▸ B0.mul_mem (B0.mul_mem (embed_mem_away _ _) (embed_mem_away _ _)) inv13_mem

lemma mul_mem_iff_of_inv_mem {R : Subring ℂ} {a z : ℂ} (ha : a ∈ R) (hi : a⁻¹ ∈ R)
    (h : a ≠ 0) : a*z ∈ R ↔ z ∈ R :=
  ⟨fun hz ↦ by simpa [h] using R.mul_mem hi hz, R.mul_mem ha⟩

theorem Bn_mono : Monotone Bn := by
  apply monotone_nat_of_le_succ
  intro n z hz
  simpa [mem_Bn, pow_succ', mul_assoc] using B0.mul_mem kappa_mem (mem_Bn.mp hz)

theorem mem_B_iff {z : ℂ} : z ∈ B ↔ ∃ n, z ∈ Bn n := by
  constructor
  · rintro ⟨n,a,ha⟩
    refine ⟨n, n, a, ?_⟩
    calc κ^n * z * E den ^ n = z * E (kappaG * den) ^ n := by rw [map_mul, mul_pow]; ring
         _ = E a := kappa_mul_den ▸ ha
  · rintro ⟨n,hn⟩
    have hx := B.mul_mem (B.pow_mem kappa_inv_mem_B n) (B0_le_B (mem_Bn.mp hn))
    rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ kappa_ne_zero)] at hx

theorem eventually_mem_Bn {z : ℂ} (hz : z ∈ B) : ∀ᶠ n in Filter.atTop, z ∈ Bn n := by
  obtain ⟨m,hm⟩ := mem_B_iff.mp hz
  exact Filter.eventually_atTop.mpr ⟨m, fun _ hn ↦ Bn_mono hn hm⟩

theorem B_eq_iUnion : (B : Set ℂ) = ⋃ n, (Bn n : Set ℂ) := by
  ext z; simpa using (mem_B_iff (z := z))

theorem v_mul_mem_iff (z : ℂ) (n : ℕ) : v*z ∈ Bn (n+1) ↔ z ∈ Bn n := by
  rw [mem_Bn, mem_Bn, show κ^(n+1)*(v*z) = π₅*(κ^n*z) by
    calc κ^(n+1)*(v*z) = κ^n*z*(v*κ) := by rw [pow_succ]; ring
         _ = _ := by rw [v, div_mul_cancel₀ _ kappa_ne_zero]; ring]
  exact mul_mem_iff_of_inv_mem pi_mem pi_inv_mem pi_ne_zero

theorem w_mul_mem_iff (z : ℂ) (n : ℕ) : w*z ∈ Bn n ↔ z ∈ Bn n := by
  rw [mem_Bn, mem_Bn, mul_left_comm]
  exact mul_mem_iff_of_inv_mem w_mem w_inv_mem w_ne_zero

private lemma mul_image_eq {a : ℂ} (ha : a ≠ 0) {s t : Set ℂ}
    (h : ∀ z, a*z ∈ t ↔ z ∈ s) : (a * ·) '' s = t := by
  ext z
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact (h _).2 hx,
    fun hz ↦ ⟨a⁻¹*z, (h _).1 (by simpa [ha] using hz), by simp [ha]⟩⟩

theorem Bn_eq_image (n : ℕ) : (Bn n : Set ℂ) = ((κ^n)⁻¹ * ·) '' (B0 : Set ℂ) := by
  symm; apply mul_image_eq (inv_ne_zero (pow_ne_zero _ kappa_ne_zero))
  intro z; change κ^n*((κ^n)⁻¹*z) ∈ B0 ↔ z ∈ B0; rw [mul_inv_cancel_left₀ (pow_ne_zero _ kappa_ne_zero)]

theorem v_image_Bn (n : ℕ) : (v * ·) '' (Bn n : Set ℂ) = Bn (n+1) :=
  mul_image_eq v_ne_zero (v_mul_mem_iff · n)

theorem w_image_Bn (n : ℕ) : (w * ·) '' (Bn n : Set ℂ) = Bn n :=
  mul_image_eq w_ne_zero (w_mul_mem_iff · n)

/-! ## The split quotient and its canonical integer coordinate -/

/-- Gaussian integer coefficients in the base ring. -/
def base : G →+* B0 := GaussianInt.toComplex.codRestrict B0 (embed_mem_away _)

@[simp] lemma coe_base (a : G) : (base a : ℂ) = E a := rfl

lemma base_injective : Function.Injective base :=
  fun _ _ h ↦ GaussianInt.toComplex_injective (congrArg Subtype.val h)

lemma clear_den (x : B0) : ∃ (n : ℕ) (a : G), x * base den ^ n = base a := by
  obtain ⟨n, a, h⟩ := x.property
  exact ⟨n, a, Subtype.ext h⟩

lemma den_unit : IsUnit (base den) := isUnit_iff_exists_inv.mpr
  ⟨⟨(E den)⁻¹, inv_mem_away_of_dvd den_ne_zero dvd_rfl⟩, Subtype.ext (mul_inv_cancel₀ den_ne_zero)⟩

/-- Compatibility with mathlib's universal-property API, in addition to the concrete
membership test in `ℂ`. -/
instance : Algebra G B0 := base.toAlgebra

instance : IsLocalization.Away den B0 :=
  IsLocalization.Away.mk den den_unit clear_den (fun _ _ h ↦ ⟨0, by rw [base_injective h]⟩)

/-- Localization away from `13π` does not introduce any new divisibility by `κ^n`. -/
theorem base_dvd_iff (n : ℕ) (a : G) : base kappaG ^ n ∣ base a ↔ kappaG ^ n ∣ a := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨m, b, hb⟩ := clear_den x
    apply (coprime_kappa_den.pow (m := n) (n := m)).dvd_of_dvd_mul_right
    refine ⟨b, base_injective ?_⟩
    rw [map_mul, map_mul, map_pow, map_pow, hx, mul_assoc, hb]
  · rintro ⟨b, rfl⟩; exact ⟨base b, by rw [map_mul, map_pow]⟩

/-- On rational integers the contraction of `(κ^n)` is exactly `(5^n)`: conjugate the
assumed divisibility and combine the two relatively prime factors. -/
theorem kappa_dvd_intCast (n : ℕ) (z : ℤ) : kappaG ^ n ∣ (z : G) ↔ (5 : ℤ)^n ∣ z := by
  constructor
  · intro h
    have hp : piG ^ n ∣ (z : G) := by
      obtain ⟨b,hb⟩ := h
      exact ⟨star b, by simpa [star_mul, star_kappaG, mul_comm] using congrArg star hb⟩
    obtain ⟨c,hc⟩ := (coprime_kappa_pi.symm.pow (m := n) (n := n)).mul_dvd hp h
    rw [← mul_pow, pi_mul_kappa] at hc
    refine ⟨c.re, ?_⟩
    have hc' : (z : G) = ((5^n : ℤ) : G) * c := by simpa using hc
    simpa only [Zsqrtd.re_intCast, Zsqrtd.re_mul, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]
      using congrArg Zsqrtd.re hc'
  · rintro ⟨c,rfl⟩
    refine ⟨piG^n * c, ?_⟩
    push_cast
    rw [← pi_mul_kappa, mul_pow]; ring

/-- CRT trace trick: take `t ≡ a mod κ^n` divisible by `π^n`. Then `t + star t` is an
integer with the desired residue, since `star t` is divisible by `κ^n`. -/
theorem gaussian_int_rep (n : ℕ) (a : G) : ∃ z : ℤ, kappaG^n ∣ a - z := by
  obtain ⟨r,s,hrs⟩ := coprime_kappa_pi.pow (m := n) (n := n)
  let t := (a*s)*piG^n
  have ht : ((t.re+t.re : ℤ) : G) = t + star t := by ext <;> simp
  refine ⟨t.re+t.re, a*r - star (a*s), ?_⟩
  rw [ht]
  calc a - (t + star t) = a*(r*kappaG^n+s*piG^n) - (t + star t) := by rw [hrs, mul_one]
       _ = _ := by simp only [t, star_mul, star_pow, star_piG]; ring

/-- In the localized base ring **every** residue modulo `κ^n` comes from an integer. -/
theorem exists_int_rep (n : ℕ) (x : B0) : ∃ z : ℤ, base kappaG^n ∣ x-z := by
  obtain ⟨m,a,ha⟩ := clear_den x
  obtain ⟨r,s,hrs⟩ := coprime_kappa_den.pow (m := n) (n := m)
  obtain ⟨z,b,hb⟩ := gaussian_int_rep n (a*s)
  have hd : x - base (a*s) = base kappaG^n * (x * base r) := by
    calc x - base (a*s) = x * base (r*kappaG^n + s*den^m) - base (a*s) := by rw [hrs]; simp
         _ = _ := by simp only [map_mul, map_add, map_pow, ← ha]; ring
  have h' := congrArg base hb
  simp only [map_sub, map_intCast, map_pow, map_mul] at h'
  rw [map_mul] at hd
  exact ⟨z, x*base r + base b, by linear_combination hd + h'⟩

/-- The base ring quotient before identifying it with a `ZMod`. -/
def modIdeal (n : ℕ) : Ideal B0 := Ideal.span {base kappaG^n}

lemma mem_modIdeal (n : ℕ) (x : B0) : x ∈ modIdeal n ↔ base kappaG^n ∣ x := Ideal.mem_span_singleton

instance (n : ℕ) : CharP (B0 ⧸ modIdeal n) (5^n) where
  cast_eq_zero_iff m := by
    rw [← map_natCast (Ideal.Quotient.mk (modIdeal n)), Ideal.Quotient.eq_zero_iff_mem, mem_modIdeal,
      ← map_natCast base, base_dvd_iff, ← Int.cast_natCast, kappa_dvd_intCast]
    exact_mod_cast Iff.rfl

/-- Canonical ring identification, inverse to the integer-cast map. -/
def baseQuotEquiv (n : ℕ) : (B0 ⧸ modIdeal n) ≃+* ZMod (5^n) :=
  (RingEquiv.ofBijective (ZMod.castHom (dvd_refl (5^n)) (B0 ⧸ modIdeal n))
    ⟨ZMod.castHom_injective _, by
      intro y
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨z,hz⟩ := exists_int_rep n x
      refine ⟨(z : ZMod _), ?_⟩
      rw [map_intCast, ← map_intCast (Ideal.Quotient.mk (modIdeal n))]
      exact (Ideal.Quotient.eq.mpr ((mem_modIdeal ..).2 hz)).symm⟩).symm

/-- Reduction of an arbitrary base-ring element at the chosen branch. -/
def residue (n : ℕ) : B0 →+* ZMod (5^n) := (baseQuotEquiv n).toRingHom.comp (Ideal.Quotient.mk _)

theorem residue_surj (n : ℕ) : Function.Surjective (residue n) :=
  (baseQuotEquiv n).surjective.comp Ideal.Quotient.mk_surjective

theorem residue_eq_zero_iff (n : ℕ) (x : B0) : residue n x = 0 ↔ base kappaG^n ∣ x := by
  change baseQuotEquiv n (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (baseQuotEquiv n).injective, Ideal.Quotient.eq_zero_iff_mem, mem_modIdeal]

theorem residue_eq_intCast_iff (n : ℕ) (x : B0) (z : ℤ) :
    residue n x = (z : ZMod _) ↔ base kappaG^n ∣ x-z := by
  rw [← sub_eq_zero, ← map_intCast (residue n), ← map_sub, residue_eq_zero_iff]

/-- The unlocalized quotient has the very same coordinate. -/
def gaussianQuotEquiv (n : ℕ) : (G ⧸ Ideal.span {kappaG^n}) ≃+* ZMod (5^n) := by
  let f := (residue n).comp base
  have hk : RingHom.ker f = Ideal.span {kappaG^n} := by
    ext a; rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact (residue_eq_zero_iff n (base a)).trans (base_dvd_iff n a)
  have hs : Function.Surjective f := by
    intro x; obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨(z : G), map_intCast f z⟩
  exact (Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)

/-- Coherent reduction from level `m` to level `n`. -/
theorem residue_reduce {n m : ℕ} (h : n ≤ m) (x : B0) :
    ZMod.castHom (pow_dvd_pow 5 h) (ZMod (5^n)) (residue m x) = residue n x := by
  obtain ⟨z,hz⟩ := exists_int_rep m x
  rw [(residue_eq_intCast_iff ..).2 hz, map_intCast]
  exact ((residue_eq_intCast_iff ..).2 ((pow_dvd_pow _ h).trans hz)).symm

/-- Clearing the denominator as an additive equivalence (not a ring equivalence). -/
def numerator (n : ℕ) : Bn n ≃+ B0 where
  toFun x := ⟨κ^n*x.val, x.property⟩
  invFun b := ⟨(κ^n)⁻¹*b.val, mem_Bn.mpr (by simp [pow_ne_zero _ kappa_ne_zero])⟩
  left_inv x := Subtype.ext (inv_mul_cancel_left₀ (pow_ne_zero _ kappa_ne_zero) _)
  right_inv b := Subtype.ext (mul_inv_cancel_left₀ (pow_ne_zero _ kappa_ne_zero) _)
  map_add' x y := Subtype.ext (mul_add ..)

instance (n : ℕ) : Countable (Bn n) := (numerator n).injective.countable

/-- The coordinate of the coset of `z` is the residue of `κ^n z`, not of `z`. -/
def coord (n : ℕ) : Bn n →+ ZMod (5^n) := (residue n).toAddMonoidHom.comp (numerator n).toAddMonoidHom

lemma coord_surj (n : ℕ) : Function.Surjective (coord n) := (residue_surj n).comp (numerator n).surjective

theorem coord_eq_zero_iff (n : ℕ) (x : Bn n) : coord n x = 0 ↔ (x : ℂ) ∈ B0 := by
  change residue n (numerator n x) = 0 ↔ _
  rw [residue_eq_zero_iff]
  constructor
  · rintro ⟨b,hb⟩
    have he : κ^n * (x : ℂ) = κ^n * (b : ℂ) := congrArg Subtype.val hb
    exact mul_left_cancel₀ (pow_ne_zero _ kappa_ne_zero) he ▸ b.property
  · intro h; exact ⟨⟨x.val,h⟩, rfl⟩

/-- The copy of `B₀` in the additive group `B_n`. -/
abbrev baseLevel (n : ℕ) := B0.toAddSubgroup.comap (Bn n).subtype

lemma coord_ker (n : ℕ) : (coord n).ker = baseLevel n := by ext x; exact coord_eq_zero_iff n x

/-- The additive quotient, including the degenerate case `n = 0`. -/
def levelEquiv (n : ℕ) : (Bn n ⧸ baseLevel n) ≃+ ZMod (5^n) :=
  (QuotientAddGroup.quotientAddEquivOfEq (coord_ker n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (coord_surj n))

@[simp] lemma levelEquiv_mk (n : ℕ) (x : Bn n) : levelEquiv n (QuotientAddGroup.mk x) = coord n x := rfl

theorem level_card (n : ℕ) : Nat.card (Bn n ⧸ baseLevel n) = 5^n :=
  (Nat.card_congr (levelEquiv n).toEquiv).trans (Nat.card_zmod _)

instance (n : ℕ) : IsAddCyclic (Bn n ⧸ baseLevel n) := (levelEquiv n).isAddCyclic.mpr inferInstance

/-- Scalar action by any base-ring element, retaining the physical value. -/
def mulBase {n : ℕ} (a : B0) (x : Bn n) : Bn n :=
  ⟨a.val*x.val, mem_Bn.mpr (by rw [mul_left_comm]; exact B0.mul_mem a.property (mem_Bn.mp x.property))⟩

lemma coord_mulBase {n : ℕ} (a : B0) (x : Bn n) : coord n (mulBase a x) = residue n a * coord n x := by
  change residue n _ = _ * residue n _
  rw [← map_mul]; exact congrArg (residue n) (Subtype.ext (mul_left_comm ..))

/-- Reduction to the first digit of a nonempty level. -/
def firstDigit (n : ℕ) : ZMod (5^(n+1)) →+* ZMod 5 := ZMod.castHom (dvd_pow_self 5 (by omega : n+1 ≠ 0)) _

lemma firstDigit_residue (n : ℕ) (b : B0) : firstDigit n (residue (n+1) b) = residue 1 b :=
  residue_reduce (n := 1) (m := n+1) (by omega) b

lemma isUnit_iff_firstDigit (n : ℕ) (a : ZMod (5^(n+1))) : IsUnit a ↔ firstDigit n a ≠ 0 := by
  rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.isUnit_natCast_iff_not_dvd_pow (by decide) (by omega),
    Ne, ZMod.natCast_eq_zero_iff]

/-- The previous level is exactly the non-generators: an element is primitive at its
level iff its cyclic coordinate is a unit. -/
theorem primitive_iff {n : ℕ} (x : Bn (n+1)) : IsUnit (coord (n+1) x) ↔ (x : ℂ) ∉ Bn n := by
  rw [isUnit_iff_firstDigit]; apply not_congr
  change firstDigit n (residue (n+1) (numerator _ x)) = 0 ↔ _
  rw [firstDigit_residue, residue_eq_zero_iff, pow_one]
  constructor
  · rintro ⟨b,hb⟩
    have he : κ^(n+1)*x.val = κ*b.val := congrArg Subtype.val hb
    rw [pow_succ', mul_assoc] at he
    apply mem_Bn.mpr; rw [mul_left_cancel₀ kappa_ne_zero he]; exact b.property
  · intro hx
    exact ⟨⟨κ^n*x.val,mem_Bn.mp hx⟩, Subtype.ext (by change κ^(n+1)*x.val = κ*(κ^n*x.val); ring)⟩

theorem Bn_strictMono : StrictMono Bn := by
  apply strictMono_nat_of_lt_succ; intro n
  obtain ⟨x,hx⟩ := coord_surj (n+1) 1
  exact SetLike.lt_iff_le_and_exists.mpr ⟨Bn_mono (Nat.le_succ _), x.val, x.property,
    (primitive_iff x).1 (hx ▸ isUnit_one)⟩

/-- Consecutive levels have index five, with quotient coordinate the *first* digit. -/
def stepEquiv (n : ℕ) : (Bn (n+1) ⧸ (Bn n).addSubgroupOf (Bn (n+1))) ≃+ ZMod 5 := by
  let f := (firstDigit n).toAddMonoidHom.comp (coord (n+1))
  have hk : f.ker = (Bn n).addSubgroupOf (Bn (n+1)) := by
    ext x; change firstDigit n (coord _ x) = 0 ↔ x.val ∈ Bn n
    exact not_iff_not.mp ((isUnit_iff_firstDigit ..).symm.trans (primitive_iff x))
  have hs : Function.Surjective f :=
    (ZMod.castHom_surjective (dvd_pow_self 5 (by omega : n+1 ≠ 0))).comp (coord_surj (n+1))
  exact (QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hs)

lemma addOrderOf_of_isUnit {n : ℕ} (a : ZMod (5^n)) (ha : IsUnit a) : addOrderOf a = 5^n := by
  rw [← ZMod.natCast_zmod_val a] at ha ⊢
  rw [ZMod.isUnit_iff_coprime] at ha
  rw [ZMod.addOrderOf_coe _ (by positivity), ha.symm.gcd_eq_one, Nat.div_one]

theorem primitive_order {n : ℕ} (x : Bn (n+1)) (hx : (x : ℂ) ∉ Bn n) :
    addOrderOf (QuotientAddGroup.mk (s := baseLevel (n+1)) x) = 5^(n+1) := by
  rw [← (levelEquiv (n+1)).addOrderOf_eq, levelEquiv_mk]
  exact addOrderOf_of_isUnit _ ((primitive_iff x).2 hx)

/-! ## Exact order of the physical rotation on every quotient -/

/-- `w` as a unit of `B₀`. -/
def wUnit : B0ˣ where
  val := ⟨w,w_mem⟩
  inv := ⟨w⁻¹,w_inv_mem⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ w_ne_zero)
  inv_val := Subtype.ext (inv_mul_cancel₀ w_ne_zero)

def wResidue (n : ℕ) : (ZMod (5^n))ˣ := Units.map (residue n).toMonoidHom wUnit

@[simp] lemma wResidue_val (n : ℕ) : (wResidue n : ZMod _) = residue n wUnit := rfl

/-- A single computation modulo `κ²` picks the *correct lift* of the primitive root
modulo 5. Namely `η - 22 η' = κ² (-6 - 15i)` and `η'` is invertible. -/
theorem w_mod_twentyfive : residue 2 wUnit = 22 := by
  have hg : etaG - 22*etaBarG = kappaG^2 * (⟨-6,-15⟩ : G) := by decide
  have hi : (η')⁻¹ ∈ B0 := inv_mem_away_of_dvd den_ne_zero
    (show etaBarG ∣ den from (show etaBarG ∣ (13 : G) from ⟨etaG, by decide⟩).trans (dvd_mul_right ..))
  apply (residue_eq_intCast_iff 2 _ (22 : ℤ)).2
  refine ⟨base (⟨-6,-15⟩ : G) * ⟨(η')⁻¹, hi⟩, Subtype.ext ?_⟩
  change w - 22 = κ^2 * (E _ * (η')⁻¹)
  have h : η - 22*η' = κ^2 * E (⟨-6,-15⟩ : G) := by
    simpa only [map_sub, map_mul, map_ofNat, map_pow] using congrArg E hg
  rw [← mul_assoc, ← h, w, div_eq_mul_inv, sub_mul, mul_assoc, mul_inv_cancel₀ etaBar_ne_zero, mul_one]

/-- The fourth-power lift has exactly one factor of κ, not merely at least one. -/
theorem w_four_exact : base kappaG ∣ (wUnit : B0)^4 - 1 ∧
    ¬ base kappaG^2 ∣ (wUnit : B0)^4 - 1 := by
  let x : B0 := (wUnit : B0)^4 - 1
  have hx : residue 2 x = 5 := by
    simp only [x, map_sub, map_pow, map_one, w_mod_twentyfive]; decide
  have h₁ : residue 1 x = 0 := by
    rw [← residue_reduce (m := 2) (n := 1) (by decide), hx, map_ofNat]; decide
  refine ⟨?_, fun h ↦ ?_⟩
  · simpa [pow_one] using (residue_eq_zero_iff 1 x).mp h₁
  · have h₂ := (residue_eq_zero_iff 2 x).mpr h
    rw [hx] at h₂; exact (by decide : (5 : ZMod (5^2)) ≠ 0) h₂

private lemma order_two_mod_five : orderOf (2 : ZMod 5) = 4 := by
  apply (orderOf_eq_iff (by decide)).2
  refine ⟨by decide, ?_⟩
  intro m hm hm'; interval_cases m <;> decide

/-- Order lifting, stated for any integer in the right class modulo 25. In particular
this is *not* an inference from the mere cyclicity of the ambient unit group. -/
theorem order_lift {a : ℤ} (ha : (a : ZMod 25) = 22) (n : ℕ) :
    orderOf (a : ZMod (5^(n+1))) = 4 * 5^n := by
  have h5 : (a : ZMod 5) = 2 := by
    have h := congrArg (ZMod.castHom (by decide : 5 ∣ 25) (ZMod 5)) ha
    simpa only [map_intCast, map_ofNat, show (22 : ZMod 5) = 2 by decide] using h
  have hd : 4 ∣ orderOf (a : ZMod (5^(n+1))) := by
    have h := orderOf_map_dvd (firstDigit n).toMonoidHom (a : ZMod (5^(n+1)))
    change orderOf (firstDigit n (a : ZMod (5^(n+1)))) ∣ orderOf (a : ZMod (5^(n+1))) at h
    rwa [map_intCast, h5, order_two_mod_five] at h
  have h25 : (25 : ℤ) ∣ a^4 - 6 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp
    push_cast; rw [ha]; decide
  obtain ⟨k,hk⟩ := h25
  have he : a^4 = 1 + 5*(1+5*k) := by linarith
  have hd' : ¬ (5 : ℤ) ∣ 1 + 5*k := by omega
  have hm : (a : ZMod (5^(n+1)))^4 = 1 + 5*((1+5*k : ℤ) : ZMod _) := by
    exact_mod_cast congrArg (Int.cast (R := ZMod (5^(n+1)))) he
  apply Nat.eq_mul_of_div_eq_right hd
  rw [← orderOf_pow_of_dvd (by decide : 4 ≠ 0) hd, hm]
  exact ZMod.orderOf_one_add_mul_prime (by decide : Nat.Prime 5) (by decide) _ hd' n

theorem order_wResidue (n : ℕ) : orderOf (wResidue (n+1)) = 4*5^n := by
  obtain ⟨a,ha⟩ := exists_int_rep (n+2) wUnit
  have h2 := (residue_eq_intCast_iff 2 (wUnit : B0) a).2 ((pow_dvd_pow _ (by omega : 2 ≤ n+2)).trans ha)
  have hn := (residue_eq_intCast_iff (n+1) (wUnit : B0) a).2 ((pow_dvd_pow _ (by omega : n+1 ≤ n+2)).trans ha)
  rw [← orderOf_units, wResidue_val, hn]; exact order_lift (h2.symm.trans w_mod_twentyfive) n

/-- The actual list of powers of `w` in one period, bijectively indexed without repetitions. -/
def unitOrbit (n : ℕ) : Fin (4*5^n) ≃ (ZMod (5^(n+1)))ˣ :=
  Equiv.ofBijective (fun j ↦ wResidue (n+1) ^ (j : ℕ)) <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨by
      intro i j hij; apply Fin.ext
      apply pow_injOn_Iio_orderOf _ _ hij
      · simp [order_wResidue]
      · simp [order_wResidue],
     by rw [Fintype.card_fin, ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ (by decide)]; omega⟩

lemma unitOrbit_apply (n : ℕ) (j : Fin (4*5^n)) : unitOrbit n j = wResidue (n+1)^j.val := rfl

/-- One exponent implements a given unit multiplier simultaneously on *all* cosets. -/
theorem realizes_unit (n : ℕ) (u : (ZMod (5^(n+1)))ˣ) : ∃ j : Fin (4*5^n),
    ∀ x : Bn (n+1), coord _ (mulBase ((wUnit : B0)^j.val) x) = u.val * coord _ x := by
  obtain ⟨j,rfl⟩ := (unitOrbit n).surjective u
  exact ⟨j, fun x ↦ by rw [coord_mulBase, map_pow]; rfl⟩

/-! ## Valuation and primitive shifts -/

lemma finiteMultiplicity_base {x : B0} (hx : x ≠ 0) : FiniteMultiplicity (base kappaG) x := by
  obtain ⟨m,a,ha⟩ := clear_den x
  have ha0 : a ≠ 0 := by
    intro e; rw [e, map_zero] at ha
    exact (mul_ne_zero hx (den_unit.pow m).ne_zero) ha
  have hn : ¬IsUnit kappaG := fun h ↦ (by decide : kappaG.norm.natAbs ≠ 1) (Zsqrtd.norm_eq_one_iff.mpr h)
  obtain ⟨k,hk⟩ := FiniteMultiplicity.of_not_isUnit hn ha0
  exact ⟨k, fun h ↦ hk ((base_dvd_iff _ a).1 (ha ▸ h.mul_right _))⟩

/-- Signed valuation, specified by a factorization with primitive base numerator. -/
def HasOrder (z : ℂ) (d : ℤ) : Prop := ∃ b : B0, ¬base kappaG ∣ b ∧ z = κ^d * b.val

theorem exists_order {z : ℂ} (hz : z ∈ B) (h0 : z ≠ 0) : ∃ d, HasOrder z d := by
  obtain ⟨m,hm⟩ := mem_B_iff.mp hz
  let a : B0 := ⟨κ^m*z, mem_Bn.mp hm⟩
  have ha : a ≠ 0 := fun he ↦ mul_ne_zero (pow_ne_zero _ kappa_ne_zero) h0 (congrArg Subtype.val he)
  let k := multiplicity (base kappaG) a
  obtain ⟨b,hb,hp⟩ := (finiteMultiplicity_base ha).exists_eq_pow_mul_and_not_dvd
  refine ⟨(k : ℤ)-m, b, hp, mul_left_cancel₀ (pow_ne_zero m kappa_ne_zero) ?_⟩
  have he : κ^m * κ^((k : ℤ)-m) = κ^k := by
    rw [← zpow_natCast κ m, ← zpow_add₀ kappa_ne_zero, show (m:ℤ)+(k-m) = k by omega, zpow_natCast]
  rw [← mul_assoc, he]; exact congrArg Subtype.val hb

lemma hasOrder_le {z : ℂ} {d e : ℤ} (hd : HasOrder z d) (he : HasOrder z e) : e ≤ d := by
  by_contra! hlt
  obtain ⟨b,hb,hz⟩ := hd
  obtain ⟨c,_,hz'⟩ := he
  let m := (e-d-1).toNat
  have hm : e = d + ((m+1 : ℕ) : ℤ) := by dsimp [m]; omega
  rw [hz, hm, zpow_add₀ kappa_ne_zero, zpow_natCast, mul_assoc] at hz'
  have hb' := mul_left_cancel₀ (zpow_ne_zero _ kappa_ne_zero) hz'
  exact hb ⟨base kappaG^m*c, Subtype.ext (by change b.val = κ*(κ^m*c.val); rw [hb',pow_succ',mul_assoc])⟩

theorem existsUnique_order {z : ℂ} (hz : z ∈ B) (h0 : z ≠ 0) : ∃! d, HasOrder z d := by
  obtain ⟨d,hd⟩ := exists_order hz h0
  exact ⟨d, hd, fun _ he ↦ le_antisymm (hasOrder_le hd he) (hasOrder_le he hd)⟩

/-- The κ-valuation of a nonzero physical frequency. -/
def kappaOrder (z : B) (hz : z ≠ 0) : ℤ :=
  (exists_order z.property (fun e ↦ hz (Subtype.ext e))).choose

lemma kappaOrder_spec (z : B) (hz : z ≠ 0) : HasOrder z.val (kappaOrder z hz) :=
  (exists_order z.property (fun e ↦ hz (Subtype.ext e))).choose_spec

lemma HasOrder.mul {z t : ℂ} {d e : ℤ} (hz : HasOrder z d) (ht : HasOrder t e) :
    HasOrder (z*t) (d+e) := by
  obtain ⟨a,ha,rfl⟩ := hz; obtain ⟨b,hb,rfl⟩ := ht
  have : Fact (Nat.Prime (5^1)) := ⟨by decide⟩
  have h (x : B0) : residue 1 x = 0 ↔ base kappaG ∣ x := by rw [residue_eq_zero_iff, pow_one]
  refine ⟨a*b, fun hab ↦ (mul_ne_zero ((h a).not.mpr ha) ((h b).not.mpr hb)) ?_, ?_⟩
  · rw [← map_mul]; exact (h _).mpr hab
  · rw [zpow_add₀ kappa_ne_zero]; change _ = _ * (a.val*b.val); ring

theorem kappaOrder_mul (z t : B) (hz : z ≠ 0) (ht : t ≠ 0) :
    kappaOrder (z*t) (mul_ne_zero hz ht) = kappaOrder z hz + kappaOrder t ht := by
  have h₁ := kappaOrder_spec (z*t) (mul_ne_zero hz ht)
  have h₂ := (kappaOrder_spec z hz).mul (kappaOrder_spec t ht)
  exact le_antisymm (hasOrder_le h₂ h₁) (hasOrder_le h₁ h₂)

/-- If `h + d = n`, clearing `v^n z` at level `h` leaves a π-unit times the primitive
numerator. Stating the positive height as `h+1` avoids truncated natural subtraction. -/
theorem shift_primitive {z : ℂ} {d : ℤ} (hz : HasOrder z d) (n h : ℕ)
    (height : (h : ℤ)+1+d = n) :
    ∃ hx : v^n*z ∈ Bn (h+1), IsUnit (coord (h+1) ⟨v^n*z,hx⟩) := by
  obtain ⟨b,hb,rfl⟩ := hz
  have hp : κ^(h+1)*κ^d = κ^n := by
    rw [← zpow_natCast κ (h+1), ← zpow_add₀ kappa_ne_zero, Nat.cast_add, Nat.cast_one, height, zpow_natCast]
  have he : κ^(h+1) * (v^n * (κ^d*b.val)) = π₅^n*b.val := by
    calc _ = (π₅^n*b.val) * ((κ^(h+1)*κ^d) / κ^n) := by rw [v, div_pow]; ring
         _ = _ := by rw [hp, div_self (pow_ne_zero _ kappa_ne_zero), mul_one]
  have hx := mem_Bn.mpr (he ▸ B0.mul_mem (B0.pow_mem pi_mem n) b.property)
  refine ⟨hx, ?_⟩
  change IsUnit (residue (h+1) (numerator (h+1) ⟨_,hx⟩))
  rw [show numerator (h+1) ⟨_,hx⟩ = base piG^n*b from Subtype.ext he,
    isUnit_iff_firstDigit, firstDigit_residue, Ne, residue_eq_zero_iff, pow_one]
  have hu : IsUnit (base piG) := isUnit_iff_exists_inv.mpr
    ⟨⟨π₅⁻¹,pi_inv_mem⟩, Subtype.ext (mul_inv_cancel₀ pi_ne_zero)⟩
  exact hb ∘ (hu.pow n).dvd_mul_left.mp

/-- In particular, for every natural shift strictly greater than the signed order, the
class of the shifted point has the full additive order at height `n - d`. -/
theorem shifted_order (z : B) (hz : z ≠ 0) (n : ℕ) (hn : kappaOrder z hz < n) :
    let H := ((n : ℤ) - kappaOrder z hz).toNat
    ∃ hx : v^n*z.val ∈ Bn H,
      addOrderOf (QuotientAddGroup.mk (s := baseLevel H) ⟨v^n*z.val,hx⟩) = 5^H := by
  let h := ((n : ℤ)-kappaOrder z hz-1).toNat
  have hh : (h : ℤ)+1+kappaOrder z hz = n := by dsimp [h]; omega
  obtain ⟨hx,hu⟩ := shift_primitive (kappaOrder_spec z hz) n h hh
  dsimp only
  rw [show ((n : ℤ)-kappaOrder z hz).toNat = h+1 by dsimp [h]; omega]
  exact ⟨hx, primitive_order _ ((primitive_iff _).mp hu)⟩

/-! ## Primitive character sums and descent -/

/-- Translation by an element with zero first digit permutes the units. Thus a nontrivial
phase on such a translation forces the complete sum over primitive residues to vanish. -/
theorem unitSum_eq_zero (n : ℕ) (χ : AddChar (ZMod (5^(n+1))) ℂ) {a : ZMod (5^(n+1))}
    (ha : firstDigit n a = 0) (hn : χ a ≠ 1) : ∑ u : (ZMod (5^(n+1)))ˣ, χ u = 0 := by
  let U := (ZMod (5^(n+1)))ˣ
  have hu (u : U) : IsUnit (u.val+a) := (isUnit_iff_firstDigit ..).2 (by
    rw [map_add, ha, add_zero]; exact (isUnit_iff_firstDigit ..).1 u.isUnit)
  let f (u : U) : U := (hu u).unit
  have hf (u : U) : (f u).val = u.val+a := (hu u).unit_spec
  have hi : Function.Injective f := by
    intro x y h; exact Units.ext (add_right_cancel (by simpa only [hf] using congrArg Units.val h))
  let e := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
  have he := Fintype.sum_equiv e (fun u ↦ χ (u.val+a)) (fun u ↦ χ u.val)
    (fun u ↦ congrArg χ (hf u).symm)
  simp_rw [χ.map_add_eq_mul] at he
  rw [← Finset.sum_mul] at he
  exact (mul_eq_zero.mp (show (∑ u : U, χ u.val) * (χ a - 1) = 0 by linear_combination he)).resolve_right
    (sub_ne_zero.mpr hn)

/-- Descend a character trivial on the base through the *physical* level quotient. -/
def descend {n : ℕ} (χ : AddChar (Bn n) ℂ) (hχ : ∀ x : Bn n, x.val ∈ B0 → χ x = 1) :
    AddChar (ZMod (5^n)) ℂ :=
  AddChar.toAddMonoidHomEquiv.symm <| (QuotientAddGroup.lift (baseLevel n) χ.toAddMonoidHom
    (fun x hx ↦ show χ x = 1 from hχ x hx)).comp (levelEquiv n).symm.toAddMonoidHom

@[simp] lemma descend_coord {n : ℕ} (χ : AddChar (Bn n) ℂ) (hχ) (x : Bn n) :
    descend χ hχ (coord n x) = χ x := by
  let f := QuotientAddGroup.lift (baseLevel n) χ.toAddMonoidHom
    (fun x hx ↦ show χ x = 1 from hχ x hx)
  change (f ((levelEquiv n).symm (coord n x))).toMul = χ x
  rw [← levelEquiv_mk, AddEquiv.symm_apply_apply]; rfl

/-- The list of actual rotated points is the complete list of primitive residues, for
purposes of summing *any* descended character. -/
theorem primitive_orbit_sum {n : ℕ} (χ : AddChar (Bn (n+1)) ℂ)
    (hχ : ∀ x : Bn (n+1), x.val ∈ B0 → χ x = 1) (x : Bn (n+1)) (hx : IsUnit (coord _ x)) :
    ∑ j : Fin (4*5^n), χ (mulBase ((wUnit : B0)^j.val) x) =
      ∑ u : (ZMod (5^(n+1)))ˣ, descend χ hχ u := by
  let e := (unitOrbit n).trans (Equiv.mulRight hx.unit)
  apply Fintype.sum_equiv e
  intro j; rw [← descend_coord χ hχ, coord_mulBase, map_pow]
  congr 1

/-- Vanishing whenever the difference character does not annihilate the preceding level. -/
theorem primitive_cancellation {n : ℕ} (χ : AddChar (Bn (n+1)) ℂ)
    (hχ : ∀ x : Bn (n+1), x.val ∈ B0 → χ x = 1) (x : Bn (n+1)) (hx : IsUnit (coord _ x))
    (hprev : ∃ y : Bn (n+1), y.val ∈ Bn n ∧ χ y ≠ 1) :
    ∑ j : Fin (4*5^n), χ (mulBase ((wUnit : B0)^j.val) x) = 0 := by
  obtain ⟨y,hy,hy'⟩ := hprev
  rw [primitive_orbit_sum χ hχ x hx]
  apply unitSum_eq_zero n _ (a := coord _ y)
  · by_contra h
    exact (primitive_iff y).1 ((isUnit_iff_firstDigit ..).2 h) hy
  · simpa using hy'

/-- Inclusion of a denominator level into the ambient ring, as an additive homomorphism. -/
def intoB (n : ℕ) : Bn n →+ B := (Bn n).subtype.codRestrict B.toAddSubgroup
  (fun x ↦ mem_B_iff.mpr ⟨n,x.property⟩)

lemma v_mem_B : v ∈ B := by
  rw [v, div_eq_mul_inv]; exact B.mul_mem (B0_le_B pi_mem) kappa_inv_mem_B

/-- Physical multipliers as additive automorphisms of the ambient group. -/
private def mulAut (u : ℂ) (hu : u ∈ B) (hi : u⁻¹ ∈ B) (h : u ≠ 0) : B ≃+ B where
  toFun b := ⟨u*b.val, B.mul_mem hu b.property⟩
  invFun b := ⟨u⁻¹*b.val, B.mul_mem hi b.property⟩
  left_inv _ := Subtype.ext (inv_mul_cancel_left₀ h _)
  right_inv _ := Subtype.ext (mul_inv_cancel_left₀ h _)
  map_add' _ _ := Subtype.ext (mul_add ..)

def vAut : B ≃+ B := mulAut v v_mem_B
  (by rw [v,inv_div,div_eq_mul_inv]; exact B0_le_B (B0.mul_mem kappa_mem pi_inv_mem)) v_ne_zero

def wAut : B ≃+ B := mulAut w (B0_le_B w_mem) (B0_le_B w_inv_mem) w_ne_zero

@[simp] lemma coe_vAut (z : B) : (vAut z : ℂ) = v*z.val := rfl
@[simp] lemma coe_wAut (z : B) : (wAut z : ℂ) = w*z.val := rfl

/-- Physical frequency used in the Fourier average. -/
def rotate (n j : ℕ) (z : B) : B :=
  (⟨w,B0_le_B w_mem⟩ : B)^j * ((⟨v,v_mem_B⟩ : B)^n*z)

@[simp] lemma coe_rotate (n j : ℕ) (z : B) : ((rotate n j z : B) : ℂ) = w^j * (v^n*z.val) := rfl

/-- Two characters in the same base fiber. No assumption outside `B₀` is made. -/
def SameBase (χ ψ : AddChar B ℂ) : Prop := ∀ b : B, b.val ∈ B0 → χ b = ψ b

/-- The finite cancellation directly on `B`: the summands are the character differences
at `w^j v^n z`, with no quotient representatives in the statement. -/
theorem difference_cancellation (χ ψ : AddChar B ℂ) (hs : SameBase χ ψ)
    (z : B) {d : ℤ} (hz : HasOrder z.val d) (n h : ℕ) (height : (h : ℤ)+1+d = n)
    (hdiff : ∃ y : B, y.val ∈ Bn h ∧ χ y ≠ ψ y) :
    ∑ j : Fin (4*5^h), χ (rotate n j.val z) / ψ (rotate n j.val z) = 0 := by
  let θ := (χ / ψ).compAddMonoidHom (intoB (h+1))
  have hθ (b : Bn (h+1)) (hb : b.val ∈ B0) : θ b = 1 := by
    change (χ / ψ) _ = 1
    rw [AddChar.div_apply', hs _ hb, div_self (ψ.val_isUnit _).ne_zero]
  obtain ⟨y,hy,hne⟩ := hdiff
  let y' : Bn (h+1) := ⟨y.val, Bn_mono (Nat.le_succ h) hy⟩
  have hθy : θ y' ≠ 1 := by
    change (χ / ψ) y ≠ 1
    rwa [AddChar.div_apply', Ne, div_eq_one_iff_eq (ψ.val_isUnit y).ne_zero]
  obtain ⟨hx,hprim⟩ := shift_primitive hz n h height
  let x : Bn (h+1) := ⟨v^n*z.val,hx⟩
  calc _ = ∑ j : Fin (4*5^h), θ (mulBase ((wUnit : B0)^j.val) x) := by
         apply Finset.sum_congr rfl; intro j _
         exact (AddChar.div_apply' χ ψ (rotate n j.val z)).symm
       _ = 0 := primitive_cancellation θ hθ x hprim ⟨y',hy,hθy⟩

/-- For fixed nonzero `z`, each distinct pair in the same fiber eventually contributes
**exactly zero** to the unit average. This is pointwise in the pair, not uniform in the fiber. -/
theorem eventually_difference_cancellation_of_order (χ ψ : AddChar B ℂ) (hs : SameBase χ ψ) (hne : χ ≠ ψ)
    (z : B) {d : ℤ} (hd : HasOrder z.val d) :
    ∃ N : ℕ, ∀ n ≥ N, ∑ j : Fin (4*5^((n : ℤ)-d-1).toNat),
      χ (rotate n j.val z) / ψ (rotate n j.val z) = 0 := by
  obtain ⟨y,hy⟩ := DFunLike.ne_iff.mp hne
  obtain ⟨m,hm⟩ := mem_B_iff.mp y.property
  refine ⟨m+d.toNat+1, fun n hn ↦ difference_cancellation χ ψ hs z hd n _ (by omega) ?_⟩
  exact ⟨y, Bn_mono (by omega) hm, hy⟩

/-- Version with the valuation computed from `z`; there are no split-tower or primitivity
hypotheses left to discharge. -/
theorem eventually_difference_cancellation (χ ψ : AddChar B ℂ) (hs : SameBase χ ψ) (hne : χ ≠ ψ)
    (z : B) (hz : z ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∑ j : Fin (4*5^((n : ℤ)-kappaOrder z hz-1).toNat),
      χ (rotate n j.val z) / ψ (rotate n j.val z) = 0 :=
  eventually_difference_cancellation_of_order χ ψ hs hne z (kappaOrder_spec z hz)

private lemma norm_finite_phase {N : ℕ} [NeZero N] (χ : AddChar (ZMod N) ℂ) (a : ZMod N) : ‖χ a‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := N) _ (NeZero.ne N)
  rw [← χ.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, χ.map_zero_eq_one]

/-- Uniform domination of the finite average, even when the characters on the original
discrete group are only presented as `ℂ`-valued additive characters. -/
theorem norm_primitive_average_le {n : ℕ} (χ : AddChar (Bn (n+1)) ℂ)
    (hχ : ∀ x : Bn (n+1), x.val ∈ B0 → χ x = 1) (x : Bn (n+1)) (hx : IsUnit (coord _ x)) :
    ‖(∑ j : Fin (4*5^n), χ (mulBase ((wUnit : B0)^j.val) x)) / (4*5^n : ℂ)‖ ≤ 1 := by
  rw [primitive_orbit_sum χ hχ x hx, norm_div]
  have h : ‖(4*5^n : ℂ)‖ = (4*5^n : ℝ) := by norm_num [norm_mul, norm_pow]
  rw [h, div_le_one (by positivity)]
  calc _ ≤ ∑ u : (ZMod (5^(n+1)))ˣ, ‖descend χ hχ u‖ := norm_sum_le _ _
       _ = _ := by
         simp_rw [norm_finite_phase]
         simp [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]; ring

/-! ## Interface for the circle-valued characters in §1 -/

/-- `e(s)` for the additive torus `ℝ/ℤ`, taking values in `ℂ`. -/
def circlePhase : AddChar (AddCircle (1 : ℝ)) ℂ := Circle.coeHom.compAddChar AddCircle.toCircle_addChar

private lemma circlePhase_injective : Function.Injective circlePhase := fun _ _ h ↦
  AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

/-- The exact normalized average on a pair of points of the discrete dual. -/
def pairAverage (x y : B →+ AddCircle (1 : ℝ)) (z : B) (n h : ℕ) : ℂ :=
  (∑ j : Fin (4*5^h), circlePhase (x (rotate n j.val z) - y (rotate n j.val z))) / (4*5^h : ℂ)

theorem norm_pairAverage_le_one (x y : B →+ AddCircle (1 : ℝ)) (z : B) (n h : ℕ) :
    ‖pairAverage x y z n h‖ ≤ 1 := by
  unfold pairAverage; rw [norm_div]
  have hc : ‖(4*5^h : ℂ)‖ = (4*5^h : ℝ) := by norm_num [norm_mul, norm_pow]
  rw [hc, div_le_one (by positivity)]
  apply (norm_sum_le _ _).trans
  have hnorm (s) : ‖circlePhase s‖ = 1 := Circle.norm_coe _
  simp only [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_cast

/-- The bounded-convergence input: for each distinct pair in the same `B₀`-restriction
fiber, the normalized average at a fixed nonzero frequency is eventually identically zero. -/
theorem eventually_pairAverage_zero (x y : B →+ AddCircle (1 : ℝ))
    (hbase : ∀ b : B, b.val ∈ B0 → x b = y b) (hne : x ≠ y) (z : B) (hz : z ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop, pairAverage x y z n ((n : ℤ)-kappaOrder z hz-1).toNat = 0 := by
  let χ := circlePhase.compAddMonoidHom x
  let ψ := circlePhase.compAddMonoidHom y
  have hs : SameBase χ ψ := fun b hb ↦ congrArg circlePhase (hbase b hb)
  have hχ : χ ≠ ψ := fun e ↦ hne (AddMonoidHom.ext fun b ↦ circlePhase_injective (DFunLike.congr_fun e b))
  obtain ⟨N,hN⟩ := eventually_difference_cancellation χ ψ hs hχ z hz
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  unfold pairAverage; simp_rw [circlePhase.map_sub_eq_div]
  change (∑ j : Fin _, χ (rotate n j.val z) / ψ (rotate n j.val z)) / _ = 0
  rw [hN n hn, zero_div]


end

#print axioms B_eq_iUnion
#print axioms v_image_Bn
#print axioms w_image_Bn
#print axioms gaussianQuotEquiv
#print axioms levelEquiv
#print axioms stepEquiv
#print axioms level_card
#print axioms w_four_exact
#print axioms order_wResidue
#print axioms realizes_unit
#print axioms shifted_order
#print axioms difference_cancellation
#print axioms norm_pairAverage_le_one
#print axioms eventually_pairAverage_zero

end HNWork.GaussianTower
