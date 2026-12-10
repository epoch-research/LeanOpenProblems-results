import Submission.Proof.LinePack125Cover

/-! # Height and physical pullback on a rich integer line

A single positive denominator controls every abscissa gap. We count its
multiples between the extreme owners, not all candidate pairs of owners.
Height in Common (15) means absolute value of the rational, not just a bound
on an unreduced lattice presentation. All bounds below use reduced denominators.
-/

namespace Erdos970.Research.LinePack125
open Finset

/-- The physical rational, with the common physical origin put back in. -/
def Line.physical (L : Line) (m : ℕ) (r : ℤ) : ℚ := (r : ℚ) + m * L.beta

theorem Line.den_dvd_diff {L : Line} {a : ℕ → ℤ} {p t : ℕ}
    (hp : L.On a p) (ht : L.On a t) (hle : p ≤ t) : L.slope.den ∣ t-p := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hn : (t : ℚ) - p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  have he : L.slope = (((a t - a p : ℤ) : ℚ) / ((t - p : ℕ) : ℚ)) := by
    rw [Nat.cast_sub hle, eq_div_iff hn, Int.cast_sub]; unfold Line.On at *
    linear_combination hp - ht
  have h := Rat.den_dvd (a t - a p) ((t-p : ℕ) : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast, ← he] at h
  exact Int.natCast_dvd_natCast.mp h

theorem Line.beta_den_dvd {L : Line} {a : ℕ → ℤ} {p : ℕ} (hp : L.On a p) :
    L.beta.den ∣ L.slope.den := by
  have he : L.beta = (a p : ℚ) - L.slope * p := by unfold Line.On at hp; linarith
  rw [he, Rat.intCast_sub_den]; simpa using Rat.mul_den_dvd L.slope (p : ℚ)

theorem Line.physical_den_dvd (L : Line) (m : ℕ) (r : ℤ) :
    (L.physical m r).den ∣ L.beta.den := by
  rw [Line.physical, Rat.intCast_add_den]; simpa using Rat.mul_den_dvd (m : ℚ) L.beta

/-- Packing integer abscissas in a single residue class, including `|J|=1`. -/
theorem span_bound {J : Finset ℕ} {lo hi d : ℕ} (hd : 0 < d) (h : ∀ p ∈ J, lo ≤ p ∧ p ≤ hi ∧ d ∣ p-lo) :
    (J.card-1)*d ≤ hi-lo := by
  let f := fun p => (p-lo)/d
  have hk : J.card ≤ (range ((hi-lo)/d + 1)).card := by
    apply card_le_card_of_injOn f
    · intro p hp; apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (h _ hp).2.1 _))
    · intro p hp t ht he
      have he' := congrArg (· * d) he
      dsimp [f] at he'
      rw [Nat.div_mul_cancel (h _ hp).2.2, Nat.div_mul_cancel (h _ ht).2.2] at he'
      have := (h _ hp).1
      have := (h _ ht).1
      omega
  rw [card_range] at hk
  have gap : J.card-1 ≤ (hi-lo)/d := by simpa using Nat.sub_le_sub_right hk 1
  exact (Nat.le_div_iff_mul_le hd).mp gap

/-- All bounds apply simultaneously to the same rational line. `gap = |J|-1`
uses natural subtraction; here it is strictly positive. -/
structure HeightBounds (X : OwnerBox) (J : Finset ℕ) (L : Line) (m : ℕ) (r : ℤ) : Prop where
  slope_den : (J.card-1)*L.slope.den < X.P
  beta_den : L.beta.den ∣ L.slope.den
  physical_den : (L.physical m r).den ∣ L.beta.den
  slope_abs : |L.slope| ≤ 2*(X.P : ℚ)/(J.card-1 : ℕ)
  beta_abs : |L.beta| ≤ 2*(X.P : ℚ) + 4*(X.P : ℚ)^2/(J.card-1 : ℕ)
  physical_abs : |L.physical m r| ≤ (m : ℚ) * (1 + 2*(X.P : ℚ) + 4*(X.P : ℚ)^2/(J.card-1 : ℕ))

theorem height_bounds {X : OwnerBox} {J : Finset ℕ} {L : Line} {m : ℕ} {r : ℤ}
    (hJ : J ⊆ X.H) (rich : 2 ≤ J.card) (onLine : ∀ p ∈ J, L.On X.a p)
    (hr : 0 ≤ r ∧ r < (m : ℤ)) : HeightBounds X J L m r := by
  have ne : J.Nonempty := card_pos.mp (by omega)
  let x := J.min' ne
  let y := J.max' ne
  have hx : x ∈ J := J.min'_mem ne
  have hy : y ∈ J := J.max'_mem ne
  have rangeJ (p) (hp : p ∈ J) : x ≤ p ∧ p ≤ y := ⟨J.min'_le _ hp, J.le_max' _ hp⟩
  have hd := span_bound L.slope.den_pos (fun p hp => ⟨(rangeJ p hp).1, (rangeJ p hp).2,
    Line.den_dvd_diff (onLine _ hx) (onLine _ hp) (rangeJ p hp).1⟩)
  have hgp : 0 < J.card - 1 := by omega
  have hspan : J.card-1 ≤ y-x := le_trans (Nat.le_mul_of_pos_right _ L.slope.den_pos) hd
  obtain ⟨hPx, hxP, hax0, hax⟩ := X.box _ (hJ hx)
  obtain ⟨_, hyP, hay0, hay⟩ := X.box _ (hJ hy)
  have dP : (J.card-1)*L.slope.den < X.P := hd.trans_lt (by omega)
  have xon := onLine x hx
  have yon := onLine y hy
  have hgapQ : (0 : ℚ) < (J.card-1 : ℕ) := by exact_mod_cast hgp
  have hspanQ : ((J.card-1 : ℕ) : ℚ) ≤ (y : ℚ)-x := by
    have := Nat.cast_le (α := ℚ).mpr hspan
    simpa only [Nat.cast_sub (rangeJ x hx).2] using this
  have hxy : (0 : ℚ) ≤ (y : ℚ) - x := hgapQ.le.trans hspanQ
  have absa (p) (hp : p ∈ J) : |(X.a p : ℚ)| ≤ 2*X.P := by
    obtain ⟨_, hh, h0, ha⟩ := X.box _ (hJ hp)
    rw [abs_of_nonneg (by exact_mod_cast h0)]
    exact_mod_cast (show X.a p ≤ 2*(X.P : ℤ) by omega)
  have he : L.slope * ((y : ℚ)-x) = (X.a y : ℚ) - X.a x := by
    unfold Line.On at xon yon; linear_combination xon - yon
  have hdya : |(X.a y : ℚ) - X.a x| ≤ 2*(X.P : ℚ) := by
    exact_mod_cast (show |X.a y-X.a x| ≤ 2*(X.P : ℤ) from abs_le.mpr ⟨by omega, by omega⟩)
  have hv : |L.slope| ≤ 2*(X.P : ℚ)/(J.card-1 : ℕ) := by
    apply (le_div_iff₀ hgapQ).mpr
    calc
      _ ≤ |L.slope| * ((y : ℚ)-x) := mul_le_mul_of_nonneg_left hspanQ (abs_nonneg _)
      _ = |(X.a y : ℚ)-X.a x| := by rw [← he, abs_mul, abs_of_nonneg hxy]
      _ ≤ _ := hdya
  have heβ : L.beta = (X.a x : ℚ) - L.slope*x := by unfold Line.On at xon; linarith
  have hb : |L.beta| ≤ 2*(X.P : ℚ) + 4*(X.P : ℚ)^2/(J.card-1 : ℕ) := calc
    |L.beta| ≤ |(X.a x : ℚ)| + |L.slope| * x := by
      rw [heβ]
      simpa only [abs_mul, Nat.abs_cast] using abs_sub (X.a x : ℚ) (L.slope*x)
    _ ≤ 2*X.P + (2*(X.P : ℚ)/(J.card-1 : ℕ)) * (2*X.P) := by
      apply add_le_add (absa _ hx)
      exact mul_le_mul hv (by exact_mod_cast hxP.le) (by positivity) (by positivity)
    _ = _ := by ring
  refine ⟨dP, Line.beta_den_dvd xon, L.physical_den_dvd m r, hv, hb, ?_⟩
  calc |L.physical m r| ≤ |(r : ℚ)| + (m : ℚ) * |L.beta| := by
         simpa [Line.physical, abs_mul] using abs_add_le (r : ℚ) (m*L.beta)
       _ ≤ (m : ℚ) + m * (2*(X.P : ℚ) + 4*(X.P : ℚ)^2/(J.card-1 : ℕ)) := by
         apply add_le_add _ (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
         rw [abs_of_nonneg (by exact_mod_cast hr.1)]
         exact_mod_cast hr.2.le
       _ = _ := by ring

/-- The EX match test, in reduced terms; no global map `ℚ →+* ZMod p`
is used. A denominator prime cannot pass the test. -/
def Matches (F : ℚ) (p : ℕ) (rp : ZMod p) : Prop :=
  IsUnit (F.den : ZMod p) ∧ (F.den : ZMod p) * rp = (F.num : ZMod p)

/-- Reducing the exact point equation, not extrapolating modular menu hits.
The origin `r` need not be small for this identity. -/
theorem Line.physical_match {L : Line} {a : ℕ → ℤ} {p m : ℕ} {r : ℤ} {rp : ZMod p}
    (onLine : L.On a p) (prime : p.Prime) (small : L.slope.den < p)
    (digit : rp = (r : ZMod p) + m * (a p : ZMod p)) : Matches (L.physical m r) p rp := by
  let : Fact p.Prime := ⟨prime⟩
  let F := L.physical m r
  have hdiv := (L.physical_den_dvd m r).trans (Line.beta_den_dvd onLine)
  have hF : F.den < p := (Nat.le_of_dvd L.slope.den_pos hdiv).trans_lt small
  have unit {d : ℕ} (hd : 0 < d) (hlt : d < p) : IsUnit (d : ZMod p) := by
    apply isUnit_iff_ne_zero.mpr
    exact mt (ZMod.natCast_eq_zero_iff d p).mp (Nat.not_dvd_of_pos_of_lt hd hlt)
  refine ⟨unit F.den_pos hF, ?_⟩
  have rat : (F.den : ℚ) * L.slope.den * ((r : ℚ) + m * (a p : ℚ)) =
      (L.slope.den : ℚ) * F.num + (F.den : ℚ) * m * L.slope.num * p := by
    rw [← Rat.den_mul_eq_num F, ← Rat.den_mul_eq_num L.slope]
    dsimp only [F, Line.physical]
    rw [show (a p : ℚ) = L.beta + L.slope * p from onLine]
    ring
  have intEq : (F.den : ℤ) * L.slope.den * (r + m * a p) =
      (L.slope.den : ℤ) * F.num + (F.den : ℤ) * m * L.slope.num * p := by exact_mod_cast rat
  have eqp := congrArg (fun n : ℤ => (n : ZMod p)) intEq
  push_cast at eqp
  rw [ZMod.natCast_self, mul_zero, add_zero, ← digit] at eqp
  apply (unit L.slope.den_pos small).mul_left_cancel
  change (L.slope.den : ZMod p) * (F.den * rp) = L.slope.den * F.num
  linear_combination eqp

/-- At two or more distinct owners the strict upper edge of `[P,2P)`
already puts every owner above the slope denominator. -/
theorem HeightBounds.match_all {X : OwnerBox} {J : Finset ℕ} {L : Line} {m : ℕ} {r : ℤ}
    (h : HeightBounds X J L m r) (rich : 2 ≤ J.card) (hJ : J ⊆ X.H)
    (onLine : ∀ p ∈ J, L.On X.a p) (prime : ∀ p ∈ J, p.Prime) {rp : (p : ℕ) → ZMod p}
    (digit : ∀ p ∈ J, rp p = (r : ZMod p) + m * (X.a p : ZMod p)) :
    ∀ p ∈ J, Matches (L.physical m r) p (rp p) := by
  intro p hp
  have h1 : 1 ≤ J.card-1 := by omega
  have hs : L.slope.den ≤ (J.card-1)*L.slope.den := by
    simpa using Nat.mul_le_mul_right L.slope.den h1
  exact Line.physical_match (onLine _ hp) (prime _ hp)
    ((hs.trans_lt h.slope_den).trans_le (X.box p (hJ hp)).1) (digit _ hp)

end Erdos970.Research.LinePack125
