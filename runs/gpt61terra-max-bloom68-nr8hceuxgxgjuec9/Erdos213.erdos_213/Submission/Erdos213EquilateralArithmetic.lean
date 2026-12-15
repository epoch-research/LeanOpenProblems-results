import Submission.Erdos213EquilateralGeometry

/-!
Arithmetic for an equilateral triangle with power-of-two side.  In particular,
the case of two odd distances differing by half the side is rigid.
-/
namespace Erdos213EquilateralArithmetic
open Erdos213ParityResearch Erdos213CharacteristicGap Erdos213InertPrime
  Erdos213EquilateralTwoAdic Erdos213EquilateralGeometry
open scoped EuclideanGeometry

lemma positive_odd_dvd_two_pow (u : ℤ) (j : ℕ) (hu : 0 < u) (ho : Odd u)
    (hd : u ∣ (2 : ℤ)^j) : u = 1 := by
  have hc : IsCoprime u ((2 : ℤ)^j) := ((Int.isCoprime_two_left.mpr ho).pow_left).symm
  rcases Int.isUnit_iff.mp (hc.isUnit_of_dvd hd) with he | he
  · exact he
  · omega

/-- Classification of the odd distances in the critical half-side case. -/
theorem half_side_triangle_classification (j : ℕ) (hj : 1 ≤ j) (c w : ℤ)
    (hc : Odd c) (hstrict : (2 : ℤ)^j < c)
    (hchar : 3*heronSq ((4*(2 : ℤ)^j)^2)
      ((c+2*(2 : ℤ)^j)^2) (c^2) = w^2) :
    c = ((2 : ℤ)^j)^2 - (2 : ℤ)^j + 1 := by
  let s : ℤ := (2 : ℤ)^j
  have hspos : 0 < s := by dsimp [s]; positivity
  have hsne : s ≠ 0 := ne_of_gt hspos
  have hseven : Even s := by
    apply even_iff_two_dvd.mpr
    dsimp [s]
    exact dvd_pow_self 2 (by omega)
  have hid : 3*heronSq ((4*s)^2) ((c+2*s)^2) (c^2) =
      (12*s)^2 * ((c+3*s)*(c-s)) := by
    simp only [heronSq]
    ring
  change 3*heronSq ((4*s)^2) ((c+2*s)^2) (c^2) = w^2 at hchar
  rw [hid] at hchar
  obtain ⟨v,hv⟩ := square_after_cancel_square_factor (12*s) ((c+3*s)*(c-s)) w
    (mul_ne_zero (by norm_num) hsne) hchar
  let U := c+s
  let V := |v|
  have hUodd : Odd U := hc.add_even hseven
  have hprododd : Odd ((c+3*s)*(c-s)) := by
    have he3 : Even (3*s) := hseven.mul_left 3
    exact (hc.add_even he3).mul (hc.sub_even hseven)
  have hVsq : V^2 = (c+3*s)*(c-s) := by
    dsimp [V]
    rw [sq_abs]
    exact hv.symm
  have hVodd : Odd V := by
    apply Int.not_even_iff_odd.mp
    intro he
    have he2 : (2 : ℤ) ∣ V := even_iff_two_dvd.mp he
    have heprod : Even ((c+3*s)*(c-s)) := by
      apply even_iff_two_dvd.mpr
      rw [←hVsq, pow_two]
      exact dvd_mul_of_dvd_left he2 _
    exact (Int.not_even_iff_odd.mpr hprododd) heprod
  have hVnonneg : 0 ≤ V := abs_nonneg v
  have hprodpos : 0 < (c+3*s)*(c-s) := by
    apply mul_pos <;> linarith
  have hVpos : 0 < V := by
    have hsquare : 0 < V^2 := by rw [hVsq]; exact hprodpos
    have : V ≠ 0 := by intro hh; rw [hh] at hsquare; norm_num at hsquare
    omega
  have hUpos : 0 < U := by dsimp [U]; linarith
  have hUV : U^2-V^2 = (2*s)^2 := by
    rw [hVsq]
    dsimp [U]
    ring
  have hVlt : V < U := by
    have hss : 0 < (2*s)^2 := sq_pos_of_pos (by linarith)
    nlinarith [sq_nonneg (U+V)]
  obtain ⟨u,hu⟩ := hUodd.sub_odd hVodd
  obtain ⟨r,hr⟩ := hUodd.add_odd hVodd
  have hupos : 0 < u := by omega
  have hrpos : 0 < r := by omega
  have hult : u < r := by omega
  have hsum : u+r=U := by omega
  have hmul : u*r=s^2 := by
    have hh : (U-V)*(U+V) = (2*s)^2 := by nlinarith only [hUV]
    rw [hu,hr] at hh
    nlinarith only [hh]
  have hs2 : s^2 = (2 : ℤ)^(j*2) := by dsimp [s]; rw [pow_mul]
  have hudiv : u ∣ (2 : ℤ)^(j*2) := by
    rw [←hs2, ←hmul]
    exact dvd_mul_right _ _
  have hrdiv : r ∣ (2 : ℤ)^(j*2) := by
    rw [←hs2, ←hmul]
    exact dvd_mul_left _ _
  have huodd : Odd u := by
    by_contra hno
    have hueven : Even u := Int.not_odd_iff_even.mp hno
    have hrodd : Odd r := by
      obtain ⟨x,hx⟩ := hueven
      obtain ⟨y,hy⟩ := hUodd
      refine ⟨y-x,?_⟩
      omega
    have hrone := positive_odd_dvd_two_pow r (j*2) hrpos hrodd hrdiv
    omega
  have huone := positive_odd_dvd_two_pow u (j*2) hupos huodd hudiv
  have hrval : r = s^2 := by rw [huone,one_mul] at hmul; exact hmul
  change c = s^2-s+1
  dsimp [U] at hsum
  omega

def lowerQuartic (s : ℤ) : ℤ := s^4-6*s^3+11*s^2+6*s+1

def upperQuartic (s : ℤ) : ℤ := s^4+6*s^3+11*s^2-6*s+1

lemma no_square_between_consecutive (x d : ℤ) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (hl : x^2 < d^2) (hh : d^2 < (x+1)^2) : False := by
  have h1 : x < d := (sq_lt_sq₀ hx hd).mp hl
  have h2 : d < x+1 := (sq_lt_sq₀ hd (by omega)).mp hh
  omega

/-- The Gram equation after the half-side classification factors into two
explicit quartics. -/
theorem half_side_gram_factor (s d : ℤ) :
    reducedGram ((4*s)^2) ((4*s)^2) ((s^2+s+1)^2)
      ((4*s)^2) ((s^2-s+1)^2) (d^2) =
      -16*s^2*(d^2-lowerQuartic s)*(d^2-upperQuartic s) := by
  simp only [reducedGram,lowerQuartic,upperQuartic]
  ring

/-- Neither quartic can be a squared positive distance.  At the only small
square, the triangle inequality is an equality. -/
theorem half_side_quartics_impossible (j : ℕ) (hj : 1 ≤ j) (d : ℤ) (hd : 0 ≤ d)
    (hstrict : 4*(2 : ℤ)^j < ((2 : ℤ)^j)^2-(2 : ℤ)^j+1+d)
    (h : d^2 = lowerQuartic ((2 : ℤ)^j) ∨
      d^2 = upperQuartic ((2 : ℤ)^j)) : False := by
  by_cases h1 : j=1
  · subst j
    norm_num [lowerQuartic,upperQuartic] at h hstrict
    rcases h with hp | hq
    · nlinarith [sq_nonneg (d-5)]
    · exact no_square_between_consecutive 9 d (by norm_num) hd (by omega) (by omega)
  by_cases h2 : j=2
  · subst j
    norm_num [lowerQuartic,upperQuartic] at h
    rcases h with hp | hq
    · exact no_square_between_consecutive 8 d (by norm_num) hd (by omega) (by omega)
    · exact no_square_between_consecutive 28 d (by norm_num) hd (by omega) (by omega)
  by_cases h3 : j=3
  · subst j
    norm_num [lowerQuartic,upperQuartic] at h
    rcases h with hp | hq
    · exact no_square_between_consecutive 42 d (by norm_num) hd (by omega) (by omega)
    · exact no_square_between_consecutive 88 d (by norm_num) hd (by omega) (by omega)
  have hj4 : 4 ≤ j := by omega
  let s : ℤ := (2 : ℤ)^j
  have hs16 : 16 ≤ s := by
    dsimp [s]
    have hh := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) hj4
    norm_num at hh ⊢
    exact hh
  have hsnon : 0 ≤ s := by omega
  have hlarge : 16*s ≤ s^2 := by
    have hh := mul_nonneg hsnon (show 0 ≤ s-16 by omega)
    nlinarith only [hh]
  have hx : 0 ≤ s^2-3*s+1 := by nlinarith
  have hy : 0 ≤ s^2+3*s := by nlinarith
  have hP : lowerQuartic s = (s^2-3*s+1)^2+12*s := by
    simp only [lowerQuartic]
    ring
  have hQ : upperQuartic s = (s^2+3*s+1)^2-12*s := by
    simp only [upperQuartic]
    ring
  change d^2 = lowerQuartic s ∨ d^2 = upperQuartic s at h
  rcases h with hp | hq
  · apply no_square_between_consecutive (s^2-3*s+1) d hx hd
    · rw [hp,hP]
      nlinarith
    · rw [hp,hP]
      nlinarith [hlarge]
  · apply no_square_between_consecutive (s^2+3*s) d hy hd
    · rw [hq,hQ]
      nlinarith [hlarge]
    · rw [hq,hQ]
      nlinarith

/-- Arithmetic obstruction after choosing the two odd distances whose
difference is exactly half the equilateral side. -/
theorem half_side_odd_obstruction (j : ℕ) (hj : 1 ≤ j) (c d w : ℤ)
    (hc : Odd c) (hd : 0 ≤ d) (hsmall : (2 : ℤ)^j < c)
    (hstrict : 4*(2 : ℤ)^j < c+d)
    (hchar : 3*heronSq ((4*(2 : ℤ)^j)^2)
      ((c+2*(2 : ℤ)^j)^2) (c^2) = w^2)
    (hgram : reducedGram ((4*(2 : ℤ)^j)^2) ((4*(2 : ℤ)^j)^2)
      ((c+2*(2 : ℤ)^j)^2) ((4*(2 : ℤ)^j)^2) (c^2) (d^2) = 0) : False := by
  let s : ℤ := (2 : ℤ)^j
  have hsne : s ≠ 0 := by dsimp [s]; positivity
  have hcval := half_side_triangle_classification j hj c w hc hsmall hchar
  change c = s^2-s+1 at hcval
  have hbval : c+2*s = s^2+s+1 := by rw [hcval]; ring
  change reducedGram ((4*s)^2) ((4*s)^2) ((c+2*s)^2)
    ((4*s)^2) (c^2) (d^2) = 0 at hgram
  rw [hbval,hcval] at hgram
  rw [half_side_gram_factor, mul_assoc] at hgram
  have hzero : (d^2-lowerQuartic s)*(d^2-upperQuartic s) = 0 := by
    have hn : -16*s^2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hgram).resolve_left hn
  rcases mul_eq_zero.mp hzero with hl | hu
  · apply half_side_quartics_impossible j hj d hd
    · change 4*s < s^2-s+1+d
      rw [←hcval]
      exact hstrict
    · left
      change d^2 = lowerQuartic s
      linarith
  · apply half_side_quartics_impossible j hj d hd
    · change 4*s < s^2-s+1+d
      rw [←hcval]
      exact hstrict
    · right
      change d^2 = upperQuartic s
      linarith

/-- The integer-distance data of an equilateral triangle and a fourth
point, stated without coordinates so that division by two is exact. -/
structure EquilateralData (a : ℤ) (D : Fin 3 → ℤ) : Prop where
  pos : ∀ i, 0 < D i
  distinct : Function.Injective D
  diff : ∀ i j, i ≠ j → D i < a + D j
  sum : ∀ i j, i ≠ j → a < D i + D j
  characteristic : ∀ i j, i ≠ j → ∃ w : ℤ,
    3*heronSq (a^2) (D i ^ 2) (D j ^ 2) = w^2
  gram : reducedGram (a^2) (a^2) (D 0 ^ 2) (a^2) (D 1 ^ 2) (D 2 ^ 2) = 0

lemma equilateral_gram_permute (a : ℤ) (D : Fin 3 → ℤ) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : reducedGram (a^2) (a^2) (D 0 ^ 2) (a^2) (D 1 ^ 2) (D 2 ^ 2) = 0) :
    reducedGram (a^2) (a^2) (D i ^ 2) (a^2) (D j ^ 2) (D k ^ 2) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    <;> (convert h using 1 <;> simp only [reducedGram] <;> ring)

lemma fin_three_other (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩

lemma only_half_multiple (m x : ℤ) (hm : 0 < m) (hd : m ∣ x) (hn : x ≠ 0)
    (hl : -2*m < x) (hu : x < 2*m) : x=m ∨ x= -m := by
  obtain ⟨q,hq⟩ := hd
  have hqne : q ≠ 0 := by intro h0; rw [h0,mul_zero] at hq; exact hn hq
  by_cases hqpos : 0 < q
  · have hq1 : q = 1 := by
      by_contra hh
      have hq2 : 2 ≤ q := by omega
      have hh' := mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ q-2 by omega)
      nlinarith only [hq,hu,hh']
    left
    rw [hq,hq1,mul_one]
  · have hqm1 : q = -1 := by
      by_contra hh
      have hq2 : q ≤ -2 := by omega
      have hh' := mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ -q-2 by omega)
      nlinarith only [hq,hl,hh']
    right
    rw [hq,hqm1]
    ring

/-- If a pair of the three odd distances differs by half the side, the
classified Heron relation and the Gram factorization contradict strictness. -/
theorem EquilateralData.critical_pair {j : ℕ} (hj : 1 ≤ j) {D : Fin 3 → ℤ}
    (H : EquilateralData (4*(2 : ℤ)^j) D)
    (i l k : Fin 3) (hil : i ≠ l) (hik : i ≠ k) (hlk : l ≠ k)
    (hodd : Odd (D l)) (hhalf : D i - D l = 2*(2 : ℤ)^j) : False := by
  let s : ℤ := (2 : ℤ)^j
  have hspos : 0 < s := by dsimp [s]; positivity
  have hlarge : D i = D l + 2*s := by change D i - D l = 2*s at hhalf; omega
  have hsum := H.sum i l hil
  change 4*s < D i + D l at hsum
  have hsmall : s < D l := by rw [hlarge] at hsum; omega
  have hstrict := H.sum l k hlk
  obtain ⟨w,hw⟩ := H.characteristic i l hil
  have hg := equilateral_gram_permute (4*s) D i l k hil hik hlk H.gram
  rw [hlarge] at hw hg
  exact half_side_odd_obstruction j hj (D l) (D k) w hodd (le_of_lt (H.pos k))
    hsmall hstrict hw hg
/-- The odd-distance branch of the power-of-two equilateral obstruction. -/
theorem EquilateralData.odd_impossible {j : ℕ} (hj : 1 ≤ j) {D : Fin 3 → ℤ}
    (H : EquilateralData (4*(2 : ℤ)^j) D) (hodd : ∀ i, Odd (D i)) : False := by
  let s : ℤ := (2 : ℤ)^j
  let m : ℤ := (2 : ℤ)^(j+1)
  have hspos : 0 < s := by dsimp [s]; positivity
  have hmpos : 0 < m := by dsimp [m]; positivity
  have hm : m = 2*s := by
    dsimp [m,s]
    rw [pow_succ]
    ring
  have ha : (2 : ℤ)^(j+2) = 4*s := by
    dsimp [s]
    rw [pow_add]
    norm_num
    ring
  obtain ⟨w01,hw01⟩ := H.characteristic 0 1 (by decide)
  obtain ⟨w02,hw02⟩ := H.characteristic 0 2 (by decide)
  have hd01 : (2 : ℤ)^(j+2) ∣ D 0^2-D 1^2 := by
    apply two_power_dvd_square_difference (4*s) (D 0) (D 1) w01 hw01
    rw [ha]
  have hd02 : (2 : ℤ)^(j+2) ∣ D 0^2-D 2^2 := by
    apply two_power_dvd_square_difference (4*s) (D 0) (D 2) w02 hw02
    rw [ha]
  have hr01 := odd_square_roots_mod_two_power j (D 0) (D 1) (hodd 0) (hodd 1) hd01
  have hr02 := odd_square_roots_mod_two_power j (D 0) (D 2) (hodd 0) (hodd 2) hd02
  have hpair : ∃ i l : Fin 3, i ≠ l ∧ m ∣ D i-D l := by
    rcases hr01 with h01 | h01
    · exact ⟨0,1,by decide,h01⟩
    · rcases hr02 with h02 | h02
      · exact ⟨0,2,by decide,h02⟩
      · have hh := dvd_sub h01 h02
        have he : (D 0+D 1)-(D 0+D 2) = D 1-D 2 := by ring
        rw [he] at hh
        exact ⟨1,2,by decide,hh⟩
  obtain ⟨i,l,hil,hdiv⟩ := hpair
  obtain ⟨k,hik,hlk⟩ := fin_three_other i l hil
  have hn : D i-D l ≠ 0 := by
    intro he
    have hh : D i = D l := by omega
    exact hil (H.distinct hh)
  have hlo := H.diff l i hil.symm
  have hhi := H.diff i l hil
  have hlow : -2*m < D i-D l := by rw [hm]; change D l < 4*s+D i at hlo; omega
  have hhigh : D i-D l < 2*m := by rw [hm]; change D i < 4*s+D l at hhi; omega
  rcases only_half_multiple m (D i-D l) hmpos hdiv hn hlow hhigh with hp | hn
  · apply H.critical_pair hj i l k hil hik hlk (hodd l)
    rw [hm] at hp
    exact hp
  · apply H.critical_pair hj l i k hil.symm hlk hik (hodd i)
    rw [hm] at hn
    omega
/-- Common even scaling preserves all strict metric, Gram and characteristic
conditions. -/
theorem EquilateralData.divide_two (a : ℤ) {D : Fin 3 → ℤ}
    (H : EquilateralData (2*a) D) (heven : ∀ i, Even (D i)) :
    EquilateralData a (fun i => D i / 2) := by
  let E : Fin 3 → ℤ := fun i => D i/2
  have hrep (i : Fin 3) : D i = 2*E i := by
    dsimp [E]
    have hh := Int.ediv_mul_cancel (even_iff_two_dvd.mp (heven i))
    omega
  change EquilateralData a E
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i
    have hh := H.pos i
    rw [hrep i] at hh
    omega
  · intro i j hij
    apply H.distinct
    rw [hrep i,hrep j,hij]
  · intro i j hij
    have hh := H.diff i j hij
    rw [hrep i,hrep j] at hh
    omega
  · intro i j hij
    have hh := H.sum i j hij
    rw [hrep i,hrep j] at hh
    omega
  · intro i j hij
    obtain ⟨w,hw⟩ := H.characteristic i j hij
    rw [hrep i,hrep j] at hw
    have hid : 3*heronSq ((2*a)^2) ((2*E i)^2) ((2*E j)^2) =
        (4 : ℤ)^2*(3*heronSq (a^2) (E i ^ 2) (E j ^ 2)) := by
      simp only [heronSq]
      ring
    rw [hid] at hw
    exact square_after_cancel_square_factor 4 _ w (by norm_num) hw
  · have hh := H.gram
    rw [hrep 0,hrep 1,hrep 2] at hh
    have hid : reducedGram ((2*a)^2) ((2*a)^2) ((2*E 0)^2) ((2*a)^2)
        ((2*E 1)^2) ((2*E 2)^2) = 64 *
          reducedGram (a^2) (a^2) (E 0 ^ 2) (a^2) (E 1 ^ 2) (E 2 ^ 2) := by
      simp only [reducedGram]
      ring
    rw [hid] at hh
    nlinarith only [hh]

lemma even_of_square_congruent (b c : ℤ) (h : (2 : ℤ) ∣ b^2-c^2)
    (hb : Even b) : Even c := by
  have hb2 : (2 : ℤ) ∣ b^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp hb) _
  have hc2 : (2 : ℤ) ∣ c^2 := by
    have hh := dvd_sub hb2 h
    have hh' : b^2 - (b^2-c^2) = c^2 := by ring
    rwa [hh'] at hh
  exact even_iff_two_dvd.mpr (Int.prime_two.dvd_of_dvd_pow hc2)

lemma even_iff_of_square_congruent (b c : ℤ) (h : (2 : ℤ) ∣ b^2-c^2) :
    Even b ↔ Even c := by
  constructor
  · exact even_of_square_congruent b c h
  · intro hc
    apply even_of_square_congruent c b _ hc
    have hh := dvd_neg.mpr h
    have hh' : -(b^2-c^2) = c^2-b^2 := by ring
    rwa [hh'] at hh

/-- Three distinct odd integers cannot have pairwise differences below four. -/
lemma three_odd_close_impossible (b c d : ℤ) (hb : Odd b) (hc : Odd c) (hd : Odd d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : b < 4+c) (h2 : c < 4+b) (h3 : b < 4+d)
    (h4 : d < 4+b) (h5 : c < 4+d) (h6 : d < 4+c) : False := by
  have hb' := Int.odd_iff.mp hb
  have hc' := Int.odd_iff.mp hc
  have hd' := Int.odd_iff.mp hd
  omega

/-- No abstract four-point integer-distance certificate can have a
power-of-two equilateral triangle and the required strict inequalities. -/
theorem power_two_equilateral_arithmetic_impossible (k : ℕ) (D : Fin 3 → ℤ)
    (H : EquilateralData ((2 : ℤ)^k) D) : False := by
  induction k generalizing D with
  | zero =>
    have h01 : D 0 ≠ D 1 := by
      intro hh
      have he := H.distinct hh
      exact (by decide : (0 : Fin 3) ≠ 1) he
    have h1 := H.diff 0 1 (by decide)
    have h2 := H.diff 1 0 (by decide)
    norm_num at h1 h2
    omega
  | succ k ih =>
    have h2div : (2 : ℤ) ∣ (2 : ℤ)^(k+1) := dvd_pow_self 2 (by omega)
    have hequiv (i : Fin 3) : Even (D 0) ↔ Even (D i) := by
      by_cases hi : i = 0
      · subst i; rfl
      · obtain ⟨w,hw⟩ := H.characteristic 0 i (Ne.symm hi)
        have hh := two_power_dvd_square_difference ((2 : ℤ)^(k+1)) (D 0) (D i) w hw 1
          (by simpa using h2div)
        exact even_iff_of_square_congruent _ _ (by simpa using hh)
    by_cases he0 : Even (D 0)
    · have heall : ∀ i, Even (D i) := fun i => (hequiv i).mp he0
      have H' : EquilateralData (2*(2 : ℤ)^k) D := by
        simpa [pow_succ,mul_comm] using H
      exact ih (fun i => D i/2) (H'.divide_two ((2 : ℤ)^k) heall)
    · have hoall : ∀ i, Odd (D i) := by
        intro i
        apply Int.not_even_iff_odd.mp
        intro he
        exact he0 ((hequiv i).mpr he)
      by_cases hsmall : k ≤ 1
      · have ha4 : (2 : ℤ)^(k+1) ≤ 4 := by
          have hh := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
            (show k+1 ≤ 2 by omega)
          norm_num at hh
          exact hh
        have hd01 : D 0 ≠ D 1 := by
          intro hh; exact (by decide : (0 : Fin 3) ≠ 1) (H.distinct hh)
        have hd02 : D 0 ≠ D 2 := by
          intro hh; exact (by decide : (0 : Fin 3) ≠ 2) (H.distinct hh)
        have hd12 : D 1 ≠ D 2 := by
          intro hh; exact (by decide : (1 : Fin 3) ≠ 2) (H.distinct hh)
        have h1 := H.diff 0 1 (by decide)
        have h2 := H.diff 1 0 (by decide)
        have h3 := H.diff 0 2 (by decide)
        have h4 := H.diff 2 0 (by decide)
        have h5 := H.diff 1 2 (by decide)
        have h6 := H.diff 2 1 (by decide)
        exact three_odd_close_impossible (D 0) (D 1) (D 2) (hoall 0) (hoall 1) (hoall 2)
          hd01 hd02 hd12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · have hj : 1 ≤ k-1 := by omega
        have ha : (2 : ℤ)^(k+1) = 4*(2 : ℤ)^(k-1) := by
          have he : k+1 = (k-1)+2 := by omega
          rw [he,pow_add]
          norm_num
          ring
        have H' : EquilateralData (4*(2 : ℤ)^(k-1)) D := by rw [←ha]; exact H
        exact H'.odd_impossible hj hoall




#print axioms positive_odd_dvd_two_pow
#print axioms half_side_triangle_classification
#print axioms half_side_gram_factor
#print axioms half_side_quartics_impossible
#print axioms half_side_odd_obstruction
#print axioms equilateral_gram_permute
#print axioms EquilateralData.critical_pair
#print axioms EquilateralData.odd_impossible
#print axioms EquilateralData.divide_two
#print axioms power_two_equilateral_arithmetic_impossible
end Erdos213EquilateralArithmetic
