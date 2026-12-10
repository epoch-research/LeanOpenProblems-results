import Submission.Proof.Focus127Physical
import Submission.Proof.Focus127Moment

/-! # A rich line must explain targets of the same restricted prime dyad -/
namespace Erdos970.Research.Focus127
open Finset LinePack125 Group127 Real
open scoped BigOperators Classical
noncomputable section

/-- In a uniform bank fits count distinct targets, not tuples or symbols. -/
theorem fit_count {T : Finset ℕ} {ne : T.Nonempty} {pr : ∀ q ∈ T, q.Prime} {g : Glyph} {menu : Menu}
    {τ : ℚ} {p : ℕ} (h : Fits (Bank.uniform T ne pr) g menu τ p) :
    (τ:ℝ)*T.card ≤ ((T.filter fun q => g q p ∈ menu q).card:ℝ) := by
  have e : τ ≤ ((T.filter fun q => g q p ∈ menu q).card : ℚ)/T.card := by
    simpa only [Fits,Bank.uniform,← sum_filter,sum_const,nsmul_eq_mul,mul_one_div] using h
  exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr ne.card_pos)).mp e

/-- All hits except true physical matches and slope-denominator primes
force an actual common short-list hit of the abscissa. -/
theorem line_hits {T : Finset ℕ} {ne : T.Nonempty} {pr : ∀ q ∈ T, q.Prime} {l : Line}
    {P Y p m R : ℕ} {menu : Menu} {τ : ℚ} (hy : 1<Y) (lo : ∀ q ∈ T, Y≤q) (den : l.slope.den ≤ P)
    (hon : l.On (ordinate m R) p) (fits : Fits (Bank.uniform T ne pr) (glyph m R) menu τ p) :
    (τ:ℝ)*T.card ≤ (hits T (abscissas l m R menu) p).card +
      ((matchesIn T R (l.physical m (R%m:ℕ))).card : ℝ) + Nat.log Y P := by
  let A := hits T (abscissas l m R menu) p
  let B := matchesIn T R (l.physical m (R%m:ℕ))
  let D := T.filter fun q => q ∣ l.slope.den
  have bad := (prime_receipts (D:=(l.slope.den:ℤ)) (R:=D) hy (Int.natCast_ne_zero.mpr l.slope.den_ne_zero) (by
    intro q h; obtain ⟨hq,hd⟩ := mem_filter.mp h; exact ⟨pr q hq,lo q hq,by exact_mod_cast hd⟩)).2
  have bad' : D.card ≤ Nat.log Y P := (by simpa using bad : D.card ≤ Nat.log Y l.slope.den).trans (Nat.log_mono_right den)
  have sub : T.filter (fun q => glyph m R q p ∈ menu q) ⊆ (A ∪ B) ∪ D := by
    intro q h; obtain ⟨hq,hit⟩ := mem_filter.mp h
    by_cases hd : q ∣ l.slope.den
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,hd⟩)
    by_cases hm : Matches (l.physical m (R%m:ℕ)) q (R:ZMod q)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hq,hm⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hq,abscissa_hit hon (pr q hq) hd hm hit⟩))
  apply (fit_count fits).trans; exact_mod_cast calc _ ≤ _ := card_le_card sub
    _ ≤ (A ∪ B).card + D.card := card_union_le ..
    _ ≤ A.card+B.card+Nat.log Y P := Nat.add_le_add (card_union_le ..) bad'

/-- Finite restricted target criterion. `j` is the abscissa moment order,
not the fixed Egyptian-fraction moment order used in making the menu. -/
theorem target_forcing {T J : Finset ℕ} {ne : T.Nonempty} {pr : ∀ q ∈ T, q.Prime}
    {l : Line} {P Y m R S j : ℕ} {menu : Menu} {τ : ℚ} {δ : ℝ} (dt : 0<δ) (threshold : δ ≤ τ)
    (box : ∀ p ∈ J, P≤p ∧ p<2*P) (hy : 1<Y) (lo : ∀ q ∈ T, Y≤q) (hi : ∀ q ∈ T, q≤2*Y)
    (width : ∀ q ∈ T, (menu q).card ≤ S) (den : l.slope.den ≤ P)
    (hon : ∀ p ∈ J, l.On (ordinate m R) p) (fit : ∀ p ∈ J, Fits (Bank.uniform T ne pr) (glyph m R) menu τ p)
    (room : (2*Y)^j ≤ P) (loss : sqrt Y + Nat.log Y P + j ≤ (δ/2)*T.card)
    (big : 2*P*((S:ℝ)/((δ/2)*Y))^j < (J.card:ℝ)) :
    sqrt Y < ((matchesIn T R (l.physical m (R%m:ℕ))).card:ℝ) := by
  by_contra! few
  have small := abscissa_sieve (j:=j) (abscissas l m R menu) box (by omega) ne pr lo hi
    (fun q hq => card_image_le.trans (width q hq)) room (half_pos dt) (fun p hp => by
      have h := line_hits hy lo den (hon p hp) (fit p hp)
      have t := mul_le_mul_of_nonneg_right threshold (Nat.cast_nonneg (α:=ℝ) T.card)
      linarith only [h,t,loss,few])
  exact big.not_ge small

end
end Erdos970.Research.Focus127
