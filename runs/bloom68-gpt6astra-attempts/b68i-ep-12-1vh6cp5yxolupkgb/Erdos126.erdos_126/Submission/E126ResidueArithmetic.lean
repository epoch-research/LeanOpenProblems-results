import Submission.E126Basic
import Submission.Erdos126Baseline

/-! Natural primitive coordinates and prime-free normalization for the residue construction. -/
namespace E126Architecture
open Nat Finset

lemma natRatioSum_coprime_mul {x y g : ℕ} (_hx : 0 < x) (hy : 0 < y)
    (hg : 0 < g) (hxy : x.Coprime y) :
    natRatioSum (x*g) (y*g) = x+y := by
  have heq : ((x*g : ℕ) : ℚ) / (y*g : ℕ) = (x : ℚ) / y := by
    push_cast
    exact mul_div_mul_right _ _ (by exact_mod_cast hg.ne')
  have hcp : (x : ℤ).natAbs.Coprime (y : ℤ).natAbs := by simpa using hxy
  have hyp : (0 : ℤ) < y := by exact_mod_cast hy
  unfold natRatioSum Interfaces.ratioSum
  rw [heq]
  have hn := Rat.num_div_eq_of_coprime hyp hcp
  have hd := Rat.den_div_eq_of_coprime hyp hcp
  have hn' : ((x : ℚ) / y).num.natAbs = x := by simpa using congrArg Int.natAbs hn
  have hd' : ((x : ℚ) / y).den = y := Int.ofNat_inj.mp (by simpa only [Int.cast_natCast] using hd)
  rw [hn', hd']

lemma natRatioSum_eq_div_gcd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    natRatioSum a b = (a+b) / a.gcd b := by
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hx : 0 < x := by nlinarith
  have hy : 0 < y := by nlinarith
  rw [natRatioSum_coprime_mul hx hy hg hxy, Nat.gcd_mul_right, hxy.gcd_eq_one,
    one_mul, ← Nat.add_mul, Nat.mul_div_cancel _ hg]

lemma natRatioSum_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < natRatioSum a b := by
  rw [natRatioSum_eq_div_gcd ha hb]
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_add (Nat.gcd_dvd_left ..)
    (Nat.gcd_dvd_right ..))) (Nat.gcd_pos_of_pos_left b ha)

lemma natRatioSum_dvd_add {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    natRatioSum a b ∣ a+b := by
  rw [natRatioSum_eq_div_gcd ha hb]
  exact Nat.div_dvd_of_dvd (Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))

lemma flat_pos {c : ℕ} (hc : 0 < c) : 0 < flat c :=
  Nat.div_pos (Nat.gcd_le_right 2 hc) (Nat.gcd_pos_of_pos_right 2 hc)

/-- Equal valuations in primitive coordinates mean that both coordinates are units. -/
lemma coprime_factorization_eq_iff {x y p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x.Coprime y) :
    x.factorization p = y.factorization p ↔
      x.factorization p = 0 ∧ y.factorization p = 0 := by
  constructor
  · intro h
    have hd := congrArg (fun f : ℕ →₀ ℕ => f p) (Nat.factorization_gcd hx hy)
    have : min (x.factorization p) (y.factorization p) = 0 := by
      simpa [hxy.gcd_eq_one] using hd.symm
    omega
  · rintro ⟨h, h'⟩; rw [h, h']

lemma coprime_units_of_dvd_add {x y p : ℕ} (hp : p.Prime)
    (hxy : x.Coprime y) (hs : p ∣ x+y) : ¬p ∣ x ∧ ¬p ∣ y := by
  constructor
  · intro hx
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hxy hx ((Nat.dvd_add_iff_right hx).mpr hs))
  · intro hy
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hxy ((Nat.dvd_add_iff_left hy).mpr hs) hy)

lemma coprime_mul_valuation_eq_iff {x y g p : ℕ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hg : g ≠ 0) (hp : p.Prime) (hxy : x.Coprime y) :
    (x*g).factorization p = (y*g).factorization p ↔ ¬p ∣ x ∧ ¬p ∣ y := by
  simp only [Nat.factorization_mul hx hg, Nat.factorization_mul hy hg,
    Finsupp.add_apply, Nat.add_right_cancel_iff]
  rw [coprime_factorization_eq_iff hx hy hxy]
  simp [Nat.factorization_eq_zero_iff, hp, hx, hy]

lemma ordCompl_coprime_mul {x g p : ℕ} (hp : p.Prime) (hx : ¬p ∣ x) :
    ordCompl[p] (x*g) = x * ordCompl[p] g := by
  rw [Nat.ordCompl_mul, (Nat.ordCompl_eq_self_iff_zero_or_not_dvd x hp).mpr (Or.inr hx)]

lemma pow_dvd_ordCompl_mul_iff {p g k n : ℕ} (hp : p.Prime) (hg : g ≠ 0) :
    p^k ∣ n * ordCompl[p] g ↔ p^k ∣ n := by
  exact ((Nat.coprime_ordCompl hp hg).pow_left k).dvd_mul_right

lemma pow_dvd_natRatioSum_iff {a b p k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : p.Prime) (hk : 0 < k) :
    p^k ∣ natRatioSum a b ↔ a.factorization p = b.factorization p ∧
      p^k ∣ ordCompl[p] a + ordCompl[p] b := by
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hx : 0 < x := by nlinarith
  have hy : 0 < y := by nlinarith
  rw [natRatioSum_coprime_mul hx hy hg hxy,
    coprime_mul_valuation_eq_iff hx.ne' hy.ne' hg.ne' hp hxy]
  constructor
  · intro h
    have hu := coprime_units_of_dvd_add hp hxy ((dvd_pow_self p hk.ne').trans h)
    refine ⟨hu, ?_⟩
    rw [ordCompl_coprime_mul hp hu.1, ordCompl_coprime_mul hp hu.2, ← Nat.add_mul]
    exact dvd_mul_of_dvd_left h _
  · rintro ⟨hu, h⟩
    rw [ordCompl_coprime_mul hp hu.1, ordCompl_coprime_mul hp hu.2, ← Nat.add_mul,
      pow_dvd_ordCompl_mul_iff hp hg.ne'] at h
    exact h

/-- The absolute difference of the two primitive natural coordinates. -/
def natRatioDiff (a b : ℕ) : ℕ :=
  (((a / a.gcd b : ℕ) : ℤ) - (b / a.gcd b : ℕ)).natAbs

lemma natRatioDiff_coprime_mul {x y g : ℕ} (hg : 0 < g) (hxy : x.Coprime y) :
    natRatioDiff (x*g) (y*g) = ((x : ℤ)-y).natAbs := by
  simp [natRatioDiff, Nat.gcd_mul_right, hxy.gcd_eq_one, Nat.mul_div_cancel _ hg]

lemma natRatioDiff_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    0 < natRatioDiff a b := by
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  rw [natRatioDiff_coprime_mul hg hxy, Int.natAbs_pos, sub_ne_zero]
  intro h
  have hxy' : x = y := by exact_mod_cast h
  exact hab (by rw [hxy'])

lemma flat_abs_sub_le_sum (x y : ℕ) :
    flat ((x : ℤ)-y).natAbs ≤ flat (x+y) := by
  have hg : Nat.gcd 2 ((x : ℤ)-y).natAbs = Nat.gcd 2 (x+y) := by
    rw [Nat.gcd_rec 2, Nat.gcd_rec 2]
    congr 1
    rcases le_total x y with h | h
    · rw [Int.natAbs_natCast_sub_natCast_of_le h]; omega
    · rw [Int.natAbs_natCast_sub_natCast_of_ge h]; omega
  unfold flat
  rw [hg]
  apply Nat.div_le_div_right
  rcases le_total x y with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h]; omega
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h]; omega

lemma flat_natRatioDiff_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    flat (natRatioDiff a b) ≤ flat (natRatioSum a b) := by
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hx : 0 < x := by nlinarith
  have hy : 0 < y := by nlinarith
  rw [natRatioSum_coprime_mul hx hy hg hxy, natRatioDiff_coprime_mul hg hxy]
  exact flat_abs_sub_le_sum x y

lemma pow_dvd_natRatioDiff_of_eq {a b p k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : p.Prime) (he : a.factorization p = b.factorization p)
    (hd : p^k ∣ (((ordCompl[p] a : ℕ) : ℤ)-(ordCompl[p] b : ℕ)).natAbs) :
    p^k ∣ natRatioDiff a b := by
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hx : 0 < x := by nlinarith
  have hy : 0 < y := by nlinarith
  have hu := (coprime_mul_valuation_eq_iff hx.ne' hy.ne' hg.ne' hp hxy).mp he
  rw [ordCompl_coprime_mul hp hu.1, ordCompl_coprime_mul hp hu.2] at hd
  simp only [Nat.cast_mul, ← sub_mul, Int.natAbs_mul, Int.natAbs_natCast] at hd
  rw [natRatioDiff_coprime_mul hg hxy]
  exact (pow_dvd_ordCompl_mul_iff hp hg.ne').mp hd

/-- The extra exponent at two removes the common parity baseline. -/
def residueExponent (p h : ℕ) : ℕ := h + if p = 2 then 1 else 0

def residueModulus (p h : ℕ) : ℕ := p ^ residueExponent p h

lemma flat_factorization_threshold {c p h : ℕ} (hc : 0 < c) (hp : p.Prime)
    (hh : 0 < h) :
    h ≤ (flat c).factorization p ↔ residueModulus p h ∣ c := by
  by_cases hp2 : p = 2
  · subst p
    rw [flat_factorization_two_threshold hc.ne' hh]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hc.ne').symm
  · rw [flat_factorization_odd hc.ne' hp2]
    simpa [residueModulus, residueExponent, hp2] using
      (hp.pow_dvd_iff_le_factorization (k := h) hc.ne').symm

lemma residueModulus_mono (p : ℕ) {h h' : ℕ} (hh : h ≤ h') :
    residueModulus p h ∣ residueModulus p h' :=
  pow_dvd_pow p (Nat.add_le_add_right hh _)

lemma colorModulus_dvd_residueModulus (p : ℕ) {h : ℕ} (hh : 0 < h) :
    Erdos126Baseline.colorModulus p ∣ residueModulus p h := by
  by_cases hp : p = 2
  · subst p
    change 2^2 ∣ 2^(h+1)
    exact pow_dvd_pow 2 (by omega)
  · simpa [Erdos126Baseline.colorModulus, residueModulus, residueExponent, hp] using
      dvd_pow_self p (by omega : h ≠ 0)

end E126Architecture
