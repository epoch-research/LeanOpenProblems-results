import FormalConjecturesUtil

/-!
# Finite tables for affine integer-part profiles

For bounded integer abscissae, a real slope can be snapped into a rational
Farey cell with denominator quadratic in the abscissa bound. This is enough
to represent any integer-part word (including exact boundary cases) by a
table of only polynomially many profiles. No dependence on the number of
sample sites or the sizes of their fixed integer offsets enters the table.
-/

namespace Erdos138.LF

open Finset

/-- A word obtained by flooring an affine clock, with fixed offset at each sample. -/
noncomputable def floorTable {ι : Type*} (x : ι → ℕ) (z : ι → ℤ) (Q : ℕ)
    (β slope : ℝ) : ι → ℤ := fun i => ⌊(β + slope * x i + z i) / Q⌋

/-- Uniform denominator cap for rational realizations of bounded-clock slope types. -/
def floorDen (T : ℕ) : ℕ := (T + 2) * (T + 1)

/-- Move the slope into the interior of its Farey cell, without violating any
previously strict inequality with integer ordinate. -/
private theorem slope_snap (T : ℕ) (slope : ℝ) :
    ∃ (d : ℕ) (a : ℤ), 0 < d ∧ d ≤ floorDen T ∧
      ∀ j : ℕ, 0 < j → j ≤ T + 1 →
        d * ⌊(j : ℝ) * slope⌋ < (j : ℤ) * a ∧
        (j : ℤ) * a < d * (⌊(j : ℝ) * slope⌋ + 1) := by
  let J := Icc 1 (T+1)
  have hJ : J.Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let C (j : ℕ) := ⌊(j : ℝ) * slope⌋
  obtain ⟨q, hq, hmax⟩ := J.exists_max_image (fun j : ℕ => (C j : ℝ) / j) hJ
  have ⟨hq1,hqT⟩ := mem_Icc.mp hq
  have hrq : (0 : ℝ) < q := by exact_mod_cast hq1
  have hlow : (C q : ℝ) / q ≤ slope := (div_le_iff₀ hrq).2 (by simpa [C,mul_comm] using Int.floor_le ((q : ℝ)*slope))
  refine ⟨(T+2)*q, (T+2 : ℕ)*(C q) + 1, by positivity, Nat.mul_le_mul_left _ hqT, ?_⟩
  intro j hj hjT
  have hrj : (0 : ℝ) < j := by exact_mod_cast hj
  have hlo : C j * (q:ℤ) ≤ C q * j := by
    exact_mod_cast (div_le_div_iff₀ hrj hrq).1 (hmax j (mem_Icc.mpr ⟨hj,hjT⟩))
  have hhi : C q * (j:ℤ) < (C j + 1) * q := by
    have h := hlow.trans_lt (show slope < ((C j : ℝ) + 1) / j by
      apply (lt_div_iff₀ hrj).mpr
      simp [C, mul_comm, Int.lt_floor_add_one])
    exact_mod_cast (div_lt_div_iff₀ hrq hrj).mp h
  change _ * (C j) < _ ∧ _ < _ * (C j + 1)
  push_cast
  have hlow' := mul_le_mul_of_nonneg_left hlo (by positivity : (0:ℤ) ≤ (T:ℤ)+2)
  have hhi' := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr hhi) (by positivity : (0:ℤ) ≤ (T:ℤ)+2)
  have hJZ : (j:ℤ) ≤ T+1 := by exact_mod_cast hjT
  have hJpos : (0:ℤ) < j := by exact_mod_cast hj
  constructor <;> linarith only [hlow', hhi', hJZ,hJpos]

/-- The rationalized slope preserves strict order of every lower bound
relative to every upper bound. -/
private theorem snap_pair {T d : ℕ} {a : ℤ} {slope : ℝ}
    (hd : 0 < d)
    (hsnap : ∀ j : ℕ, 0 < j → j ≤ T + 1 →
      d * ⌊(j:ℝ) * slope⌋ < (j:ℤ) * a ∧ (j:ℤ) * a < d * (⌊(j:ℝ) * slope⌋ + 1))
    {i j : ℕ} (hi : i ≤ T) (hj : j ≤ T) (l u : ℤ)
    (h : (l:ℝ) - i * slope < u - j * slope) :
    (d:ℤ)*l - i*a < d*u - j*a := by
  have hdz : (0:ℤ) < d := by exact_mod_cast hd
  rcases lt_trichotomy i j with hij | rfl | hji
  · set q := j - i with hq
    have hq' : j = i + q := by omega
    have hS := (hsnap q (by omega) (by omega)).2
    rw [hq'] at h ⊢
    push_cast at h ⊢
    have hx : (q:ℝ)*slope < ((u-l:ℤ):ℝ) := by push_cast; linarith
    have hfl := mul_le_mul_of_nonneg_left (Int.add_one_le_iff.mpr (Int.floor_lt.mpr hx)) hdz.le
    linarith
  · have h' : l < u := by exact_mod_cast (by linarith : (l:ℝ) < u)
    linarith only [mul_lt_mul_of_pos_left h' hdz]
  · set q := i - j with hq
    have hq' : i = j + q := by omega
    have hS := (hsnap q (by omega) (by omega)).1
    rw [hq'] at h ⊢
    push_cast at h ⊢
    have hx : ((l-u:ℤ):ℝ) ≤ (q:ℝ)*slope := by push_cast; linarith
    have hfl := mul_le_mul_of_nonneg_left (Int.le_floor.mpr hx) hdz.le
    linarith

/-- A finite list of integer-valued abscissae admits a small-denominator slope
and intercept preserving *every* sampled floor, at any common positive scale. -/
theorem floorTable_witness {ι : Type*} [Fintype ι] (x : ι → ℕ) (z : ι → ℤ)
    {Q T B A : ℕ} (hQ : 0 < Q) (hx : ∀ i, x i ≤ T) {β slope : ℝ}
    (hβ : |β| ≤ B) (hs : |slope| ≤ A) :
    ∃ (d : ℕ) (a b : ℤ), 0 < d ∧ d ≤ floorDen T ∧
      |a| ≤ (floorDen T : ℤ) * (A+1) ∧ |b| ≤ (floorDen T : ℤ) * (B+1) ∧
      floorTable x z Q (b / (d:ℝ)) (a / (d:ℝ)) = floorTable x z Q β slope := by
  classical
  obtain ⟨d, a, hd, hdT, hsnap⟩ := slope_snap T slope
  have hdZ : (0:ℤ) < d := by exact_mod_cast hd
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hQR : (0:ℝ) < Q := by exact_mod_cast hQ
  let w := floorTable x z Q β slope
  have hw (i) : (Q:ℝ) * w i ≤ β + slope * x i + z i ∧
        β + slope * x i + z i < (Q:ℝ) * ((w i:ℝ) + 1) := by
    obtain ⟨hl,hu⟩ := Int.floor_eq_iff.mp (Eq.refl (w i))
    constructor
    · simpa [mul_comm] using (le_div_iff₀ hQR).mp hl
    · simpa [mul_comm] using (div_lt_iff₀ hQR).mp hu
  let X : Option ι → ℕ := fun o => o.elim 0 x
  let L : Option ι → ℤ := fun o => o.elim (-(B:ℤ)) (fun i => (Q:ℤ)*w i-z i)
  let U : Option ι → ℤ := fun o => o.elim ((B:ℤ)+1) (fun i => (Q:ℤ)*(w i+1)-z i)
  have hX : ∀ i, X i ≤ T := by rintro (_|i); exact Nat.zero_le _; exact hx i
  have hL : ∀ i, (L i : ℝ) - X i * slope ≤ β := by
    rintro (_|i)
    · simpa [L,X] using (abs_le.mp hβ).1
    · simpa only [L,X,Option.elim_some,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
        (show ((Q:ℝ) * w i - z i) - x i * slope ≤ β by linarith [(hw i).1])
  have hU : ∀ i, β < (U i : ℝ) - X i * slope := by
    rintro (_|i)
    · simp only [U,X,Option.elim_none,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_zero,zero_mul,sub_zero]
      linarith [(abs_le.mp hβ).2]
    · simpa only [U,X,Option.elim_some, Int.cast_sub,Int.cast_add,Int.cast_one,Int.cast_mul,Int.cast_natCast] using
        (show β < (Q:ℝ) * ((w i:ℝ)+1) - z i - x i * slope by linarith [(hw i).2])
  let G (j : Option ι) : ℤ := d * L j - X j * a
  obtain ⟨j, -, hj⟩ := exists_max_image univ G Finset.univ_nonempty
  let b := G j
  have bounds (i : Option ι) : d * L i ≤ b + X i * a ∧ b + X i * a < d * U i := by
    have hl := hj i (mem_univ i)
    have hu := snap_pair hd hsnap (hX j) (hX i) (L j) (U i) ((hL j).trans_lt (hU i))
    dsimp [b,G] at *
    omega
  have hdas (i : ℕ) : (d:ℤ)*(i+1) ≤ (floorDen T:ℤ)*(i+1) := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdT) (by positivity)
  refine ⟨d, a, b, hd, hdT, ?_, ?_, ?_⟩
  · apply le_trans _ (hdas A)
    apply abs_le.mpr
    have h1 := hsnap 1 (by omega) (by omega)
    simp only [Nat.cast_one, one_mul] at h1
    have hfL : -(A:ℤ) ≤ ⌊slope⌋ := Int.le_floor.mpr (by simpa using (abs_le.mp hs).1)
    have hfU : ⌊slope⌋ ≤ (A:ℤ) := Int.floor_le_floor (abs_le.mp hs).2 |>.trans (by simp)
    have hm1 := mul_le_mul_of_nonneg_left hfL hdZ.le
    have hm2 := mul_le_mul_of_nonneg_left hfU hdZ.le
    constructor <;> linarith
  · apply le_trans _ (hdas B)
    have h0 := bounds none
    simp only [L,U,X,Option.elim_none,Nat.cast_zero,zero_mul,add_zero,mul_neg] at h0
    exact abs_le.mpr ⟨by linarith [h0.1],h0.2.le⟩
  · funext i
    change ⌊(_ / _ + _ / _ * _ + _) / _⌋ = w i
    rw [Int.floor_eq_iff, le_div_iff₀ hQR, div_lt_iff₀ hQR]
    obtain ⟨hl,hu⟩ := bounds (.some i)
    change (d:ℤ)*(Q*w i-z i) ≤ b+(x i:ℤ)*a at hl
    change b+(x i:ℤ)*a < (d:ℤ)*(Q*(w i+1)-z i) at hu
    have hlR : (d:ℝ)*(Q*w i-z i) ≤ b+(x i:ℝ)*a := by exact_mod_cast hl
    have huR : (b:ℝ)+(x i:ℝ)*a < (d:ℝ)*(Q*((w i:ℝ)+1)-z i) := by exact_mod_cast hu
    constructor <;> field_simp <;> linarith

/-- A table of integers with absolute value at most `R`. -/
private def floorInts (R : ℕ) : Finset ℤ := Icc (-(R:ℤ)) (R:ℤ)

private theorem card_floorInts (R : ℕ) : (floorInts R).card = 2*R+1 := by
  rw [floorInts, Int.card_Icc]
  omega

/-- The catalogue of all floor profiles at these fixed integer abscissae and
offsets, including profiles from bounded real slopes and intercepts. -/
noncomputable def floorTables {ι : Type*} (x : ι → ℕ) (z : ι → ℤ) (Q T B A : ℕ) :
    Finset (ι → ℤ) := by
  classical
  let caps := floorDen T
  exact (((range (caps+1)) ×ˢ (floorInts (caps*(A+1)))) ×ˢ (floorInts (caps*(B+1)))).image
    fun ((d,a),b) => floorTable x z Q (b / (d:ℝ)) (a / (d:ℝ))

/-- Inclusion of the full real-profile family in the catalogue. -/
theorem floorTable_mem_floorTables {ι : Type*} [Fintype ι] {x : ι → ℕ} {z : ι → ℤ}
    {Q T B A : ℕ} (hQ : 0 < Q) (hx : ∀ i, x i ≤ T) {β slope : ℝ}
    (hβ : |β| ≤ B) (hs : |slope| ≤ A) :
    floorTable x z Q β slope ∈ floorTables x z Q T B A := by
  classical
  obtain ⟨d,a,b,_,hdT,ha,hb,e⟩ := floorTable_witness x z hQ hx hβ hs
  simp only [floorTables, mem_image, mem_product, mem_range]
  refine ⟨((d,a),b), ⟨⟨Nat.lt_succ_of_le hdT, ?_⟩, ?_⟩, e⟩
  · simpa [floorInts,abs_le] using ha
  · simpa [floorInts,abs_le] using hb

/-- Polynomial bound for the number of floor profiles; independent of the
number of samples and of the values of the (fixed) offsets. -/
theorem card_floorTables_le {ι : Type*} (x : ι → ℕ) (z : ι → ℤ) (Q T B A : ℕ) :
    (floorTables x z Q T B A).card ≤
        (floorDen T+1) * (2*(floorDen T*(A+1))+1) * (2*(floorDen T*(B+1))+1) := by
  classical
  calc
    _ ≤ (((range (floorDen T+1)) ×ˢ (floorInts (floorDen T*(A+1)))) ×ˢ (floorInts (floorDen T*(B+1)))).card := card_image_le
    _ = _ := by simp [card_floorInts]


/-- A polynomial-size universal catalogue for the carry words of length `k`,
independent of the choice and size of the radix. -/
noncomputable def carryWords (k : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (floorTables (fun t : Fin k => t.val) (fun _ => 0) 1 k 1 1).image
    (fun w t => (w t).toNat)

theorem natCarry_mem_carryWords {k Q a d : ℕ} (ha : a < Q) (hd : d < Q) :
    (fun t : Fin k => (a+t.val*d)/Q) ∈ carryWords k := by
  classical
  have hQr : (0:ℝ) < Q := by exact_mod_cast Nat.zero_lt_of_lt ha
  have hab : |(a:ℝ) / Q| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_le_one hQr]; exact_mod_cast ha.le
  have hdb : |(d:ℝ) / Q| ≤ 1 := by
    rw [abs_of_nonneg (by positivity),div_le_one hQr]; exact_mod_cast hd.le
  simp only [carryWords, mem_image]
  refine ⟨floorTable (fun t : Fin k => t.val) (fun _ => 0) 1 (a / (Q:ℝ)) (d / (Q:ℝ)),
    floorTable_mem_floorTables (by decide) (fun t => t.isLt.le) (by simpa using hab) (by simpa using hdb), ?_⟩
  funext t
  simp only [floorTable, Int.cast_zero, add_zero, Nat.cast_one, div_one]
  have hr : (a:ℝ)/Q + (d:ℝ)/Q * t.val = ((a+t.val*d : ℕ):ℝ)/Q := by
    push_cast; ring
  rw [hr, Int.floor_div_natCast, Int.floor_natCast, Int.ofNat_ediv_ofNat]
  rfl

theorem card_carryWords_le (k : ℕ) : (carryWords k).card ≤ (k+2)^12 := by
  have hc := card_floorTables_le (fun t : Fin k => t.val) (fun _ => 0) 1 k 1 1
  refine (Finset.card_image_le.trans hc).trans ?_
  dsimp [floorDen]
  nlinarith [Nat.zero_le (k^12), Nat.zero_le (k^11), Nat.zero_le (k^10), Nat.zero_le (k^9), Nat.zero_le (k^8), Nat.zero_le (k^7), Nat.zero_le (k^6), Nat.zero_le (k^5), Nat.zero_le (k^4), Nat.zero_le (k^3), Nat.zero_le (k^2), Nat.zero_le k]

end Erdos138.LF
