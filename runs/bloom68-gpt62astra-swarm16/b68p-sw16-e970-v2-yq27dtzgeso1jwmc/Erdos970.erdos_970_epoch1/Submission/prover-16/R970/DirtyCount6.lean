import Mathlib

/-!
# Global dirty prefixes (f167 / f185)

`cheap` tests only the denominator on the given row, not the location of the source.
For two distinct sources `x,y`, the prefix is a product of a positive integer at
most `E²` and a divisor of the nonzero integer `|(x-y).num|`. This actually uses
the *reduced* numerator of the difference, which divides the usual cross determinant.
No primality, squarefreeness, roughness, dyadic range or compatibility of labels at
different prefixes is required. The only input to the power-bound version beyond
finite arithmetic is a divisor estimate, supplied as an explicit hypothesis.
-/

namespace Erdos970.DirtyCount6

/-- The denominator of the rational in row coordinates; definitionally the denominator
of `SourceLift14.row B m (r m)`. No factor involving `|B|` is charged. -/
def cheap (r : ℕ → ℤ) (E : ℝ) (m : ℕ) (B : ℚ) : Prop :=
  (((B - (r m : ℚ)) / (m : ℚ)).den : ℝ) ≤ E

/-- Two distinct cheap sources from this one global dictionary. -/
def Bad (dict : Finset ℚ) (r : ℕ → ℤ) (E : ℝ) (m : ℕ) : Prop :=
  ∃ x ∈ dict, ∃ y ∈ dict, x ≠ y ∧ cheap r E m x ∧ cheap r E m y

/-- Usable directly as a uniqueness implication on any two candidate witnesses. -/
def Clean (dict : Finset ℚ) (r : ℕ → ℤ) (E : ℝ) (m : ℕ) : Prop :=
  ∀ x ∈ dict, cheap r E m x → ∀ y ∈ dict, cheap r E m y → x = y

theorem clean_iff_not_bad {dict : Finset ℚ} {r : ℕ → ℤ} {E : ℝ} {m : ℕ} :
    Clean dict r E m ↔ ¬ Bad dict r E m := by
  constructor
  · rintro h ⟨x, hx, y, hy, hne, hx', hy'⟩
    exact hne (h x hx hx' y hy hy')
  · intro h x hx hx' y hy hy'
    exact Classical.byContradiction fun hne => h ⟨x, hx, y, hy, hne, hx', hy'⟩

/-- Select a source satisfying any stronger witness predicate, e.g. actual economy.
On the second branch the selected source equals *every* cheap dictionary witness. -/
theorem clean_cases {dict : Finset ℚ} {r : ℕ → ℤ} {E : ℝ} {m : ℕ} {P : ℚ → Prop}
    (hc : Clean dict r E m) (hP : ∀ B ∈ dict, P B → cheap r E m B) :
    (∀ B ∈ dict, ¬ P B) ∨
      ∃ A ∈ dict, P A ∧ ∀ B ∈ dict, cheap r E m B → B = A := by
  by_cases h : ∃ B ∈ dict, P B
  · obtain ⟨A, hA, hA'⟩ := h
    exact Or.inr ⟨A, hA, hA', fun B hB hcB => hc B hB hcB A hA (hP A hA hA')⟩
  · exact Or.inl fun B hB hPB => h ⟨B, hB, hPB⟩

/-- The f167/f185 location-weighted economy test implies `cheap`, not conversely. -/
theorem cheap_of_economy {r : ℕ → ℤ} {E H : ℝ} {m : ℕ} {B : ℚ} (hH : 0 ≤ H)
    (h : (((B - (r m : ℚ)) / (m : ℚ)).den : ℝ) * (1 + |(B : ℝ)| / H) ≤ E) :
    cheap r E m B := by
  apply le_trans _ h
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [div_nonneg (abs_nonneg (B : ℝ)) hH])

/-- The dirty subset of an arbitrary finite set of prefixes. -/
noncomputable def badPrefixes (M : Finset ℕ) (dict : Finset ℚ) (r : ℕ → ℤ) (E : ℝ) : Finset ℕ :=
  by classical exact M.filter (Bad dict r E)

@[simp] theorem mem_badPrefixes {M : Finset ℕ} {dict : Finset ℚ} {r : ℕ → ℤ} {E : ℝ} {m : ℕ} :
    m ∈ badPrefixes M dict r E ↔ m ∈ M ∧ Bad dict r E m := by
  classical exact Finset.mem_filter

theorem clean_of_not_mem_badPrefixes {M : Finset ℕ} {dict : Finset ℚ} {r : ℕ → ℤ}
    {E : ℝ} {m : ℕ} (hm : m ∈ M) (h : m ∉ badPrefixes M dict r E) : Clean dict r E m :=
  clean_iff_not_bad.mpr fun hb => h (mem_badPrefixes.mpr ⟨hm, hb⟩)

/-- Subtract the two row coordinates to eliminate the residue. The two denominators
need only clear their difference; in particular this works at repeated prime powers. -/
theorem prefix_dvd_sub_num (x y : ℚ) {m : ℕ} (rm : ℤ) (hm : 0 < m) :
    m ∣ (((x - rm) / m).den * ((y - rm) / m).den) * (x - y).num.natAbs := by
  let a : ℚ := (x - rm) / m
  let b : ℚ := (y - rm) / m
  have he : (a - b) * (m : ℚ) = x - y := by
    dsimp [a, b]
    rw [← sub_div, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
    ring
  have hn := Rat.mul_num_den' (a - b) (m : ℚ)
  rw [he] at hn
  simp only [Rat.num_natCast, Rat.den_natCast, Nat.cast_one, mul_one] at hn
  have hd : (m : ℤ) ∣ (x - y).num * (a - b).den :=
    ⟨(a-b).num * (x-y).den, by rw [hn]; ring⟩
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hd'
  rw [mul_comm (_ * _)]
  exact hd'.trans (Nat.mul_dvd_mul_left _ (Rat.sub_den_dvd a b))

private theorem sub_num_dvd_cross (x y : ℚ) : (x - y).num ∣ x.num*y.den - y.num*x.den := by
  have hx : (x.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr x.den_nz
  have hy : (y.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr y.den_nz
  have h := Rat.divInt_sub_divInt x.num y.num hx hy
  rw [Rat.num_divInt_den, Rat.num_divInt_den] at h
  rw [h]
  exact Rat.num_dvd _ (mul_ne_zero hx hy)

/-- The determinant formulation, with `Pair14.crossDet`'s orientation. -/
theorem prefix_dvd_det (x y : ℚ) {m : ℕ} (rm : ℤ) (hm : 0 < m) :
    m ∣ (((x - rm) / m).den * ((y - rm) / m).den) * (x.num*y.den - y.num*x.den).natAbs :=
  (prefix_dvd_sub_num x y rm hm).trans
    (Nat.mul_dvd_mul_left _ (Int.natAbs_dvd_natAbs.mpr (sub_num_dvd_cross x y)))

/-- A finite cover for a *single pair*, independent of the row residues and of any
ambient prefix set. `Ioc 0` avoids a spurious `+1` in the cardinality estimate. -/
noncomputable def pairCover (E : ℝ) (x y : ℚ) : Finset ℕ :=
  ((Finset.Ioc 0 ⌊E^2⌋₊ ×ˢ (x-y).num.natAbs.divisors).image fun t => t.1*t.2)

theorem mem_pairCover {r : ℕ → ℤ} {m : ℕ} {x y : ℚ} {E : ℝ} (hm : 0 < m) (hne : x ≠ y)
    (hx : cheap r E m x) (hy : cheap r E m y) : m ∈ pairCover E x y := by
  let a : ℚ := (x - r m) / m
  let b : ℚ := (y - r m) / m
  have ha : (a.den : ℝ) ≤ E := hx
  have hb : (b.den : ℝ) ≤ E := hy
  have hsmall : ((a.den * b.den : ℕ) : ℝ) ≤ E^2 := by
    rw [Nat.cast_mul, sq]
    exact mul_le_mul ha hb (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha)
  obtain ⟨e, d, he, hd, hprod⟩ := Nat.dvd_mul.mp (prefix_dvd_sub_num x y (r m) hm)
  have he' : e ≤ a.den * b.den := Nat.le_of_dvd (Nat.mul_pos a.den_pos b.den_pos) he
  exact Finset.mem_image.mpr ⟨(e,d), Finset.mem_product.mpr
    ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos he (Nat.mul_pos a.den_pos b.den_pos),
      he'.trans (Nat.le_floor hsmall)⟩, Nat.mem_divisors.mpr
      ⟨hd, Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (sub_ne_zero.mpr hne))⟩⟩, hprod⟩

theorem pairCover_card_le (E : ℝ) (x y : ℚ) :
    (pairCover E x y).card ≤ ⌊E^2⌋₊ * (x-y).num.natAbs.divisors.card := by
  unfold pairCover
  exact Finset.card_image_le.trans (by rw [Finset.card_product, Nat.card_Ioc, Nat.sub_zero])

/-- Integral bound without any divisor-function hypothesis. The sum is over just the
ordered off-diagonal dictionary pairs, even when the dictionary has size zero or one. -/
theorem badPrefixes_card_le_sum (M : Finset ℕ) (dict : Finset ℚ) (r : ℕ → ℤ) (E : ℝ)
    (hpos : ∀ m ∈ M, 0 < m) :
    (badPrefixes M dict r E).card ≤
      ∑ p ∈ dict.offDiag, ⌊E^2⌋₊ * (p.1-p.2).num.natAbs.divisors.card := by
  let bins := fun p : ℚ × ℚ => pairCover E p.1 p.2
  have hsub : badPrefixes M dict r E ⊆ dict.offDiag.biUnion bins := by
    intro m hm
    obtain ⟨hmM, x, hx, y, hy, hne, hcx, hcy⟩ := mem_badPrefixes.mp hm
    exact Finset.mem_biUnion.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx, hy, hne⟩,
      mem_pairCover (hpos m hmM) hne hcx hcy⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun p _ => pairCover_card_le E p.1 p.2)

/-- Uniform global dirty-prefix count, in the scale variables used in f167/f185.
`V`, `E` are real bounds and `C,ε` come from any external divisor estimate.
The estimate is independent of the size, range and arithmetic structure of `M`. -/
theorem badPrefixes_card_le (M : Finset ℕ) (dict : Finset ℚ) (r : ℕ → ℤ) {E V ε C : ℝ}
    (hpos : ∀ m ∈ M, 0 < m)
    (hV : ∀ B ∈ dict, (B.num.natAbs : ℝ) ≤ V ∧ (B.den : ℝ) ≤ V)
    (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hτ : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ)^ε) :
    ((badPrefixes M dict r E).card : ℝ) ≤ (dict.card : ℝ)^2 * E^2 * C * (2*V^2)^ε := by
  let cap := E^2 * (C * (2*V^2)^ε)
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hterm (p : ℚ × ℚ) (hp : p ∈ dict.offDiag) :
      ((⌊E^2⌋₊ * (p.1-p.2).num.natAbs.divisors.card : ℕ) : ℝ) ≤ cap := by
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hxn, hxd⟩ := hV _ hx
    obtain ⟨hyn, hyd⟩ := hV _ hy
    have hV0 : 0 ≤ V := (Nat.cast_nonneg _).trans hxd
    have hne' := sub_ne_zero.mpr (Rat.eq_iff_mul_eq_mul.not.mp hne)
    have hk := Int.natAbs_le_of_dvd_ne_zero (sub_num_dvd_cross p.1 p.2) hne'
    have hnat := hk.trans (Int.natAbs_sub_le _ _)
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at hnat
    have hsize : ((p.1-p.2).num.natAbs : ℝ) ≤ 2*V^2 := calc
      _ ≤ (p.1.num.natAbs : ℝ)*p.2.den + (p.2.num.natAbs : ℝ)*p.1.den := by exact_mod_cast hnat
      _ ≤ V*V + V*V := add_le_add (mul_le_mul hxn hyd (Nat.cast_nonneg _) hV0)
        (mul_le_mul hyn hxd (Nat.cast_nonneg _) hV0)
      _ = _ := by ring
    have hcount := (hτ _ (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (sub_ne_zero.mpr hne)))).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize hε) hC)
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.floor_le (sq_nonneg E)) hcount (Nat.cast_nonneg _) (sq_nonneg E)
  have hpairs : (dict.offDiag.card : ℝ) ≤ (dict.card : ℝ)^2 := by
    exact_mod_cast (show dict.offDiag.card ≤ dict.card^2 by rw [Finset.offDiag_card, sq]; omega)
  calc
    _ ≤ ((∑ p ∈ dict.offDiag, ⌊E^2⌋₊ * (p.1-p.2).num.natAbs.divisors.card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (badPrefixes_card_le_sum M dict r E hpos)
    _ ≤ dict.offDiag.card * cap := by
      rw [Nat.cast_sum]
      simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ _ cap hterm
    _ ≤ (dict.card : ℝ)^2 * cap := mul_le_mul_of_nonneg_right hpairs hcap
    _ = _ := by dsimp only [cap]; ring

end Erdos970.DirtyCount6
