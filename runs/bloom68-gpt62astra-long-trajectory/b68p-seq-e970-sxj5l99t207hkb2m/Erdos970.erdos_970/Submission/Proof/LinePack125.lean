import Submission.Proof.LinePack125Banks
import Submission.Proof.LinePack125Catalogue
import Submission.Proof.LinePack125Height

/-! # The finite geometric line/weak-list step of Common (13)–(15)

`physical_line` is the end-to-end interface. `X.H` is the actual owner family
to be explained, e.g. the individually sharp owners from a previous step, not
an alphabet of anonymous words. Use `Bank.uniform_window` in a target dyad, or
`Bank.reciprocal_window` for a normalized prime-reciprocal bank. The finite
smallness test is `Packing.gap`; no asymptotic, prime-density or inverse-sieve
input is bundled into this theorem.

The rich line is in an executable cover and keeps one menu label. Its exact
support is computed by `support`; it consists solely of original fits. The
physical rational is `r + m*L.beta`, in reduced terms for the output match.
-/

namespace Erdos970.Research.LinePack125
open Finset

/-- Height envelope using the *input* fit and menu counts instead of the
output support size. There is no factor exponential in the number of owners. -/
theorem HeightBounds.of_counts {X : OwnerBox} {J : Finset ℕ} {L : Line} {m K : ℕ} {r : ℤ}
    (bounds : HeightBounds X J L m r) (rich : 2 ≤ J.card) (owners : X.H.Nonempty)
    (count : X.H.card ≤ K * J.card) :
    X.H.card * (L.physical m r).den < 2*K*X.P ∧
      |L.physical m r| ≤ (m : ℚ) * (1 + 2*(X.P : ℚ) + 8*(X.P : ℚ)^2*K/X.H.card) := by
  let G := J.card-1
  have j2 : J.card ≤ 2*G := by dsimp [G]; omega
  have cG : X.H.card ≤ (2*K)*G := calc
    _ ≤ _ := count
    _ ≤ K*(2*G) := Nat.mul_le_mul_left _ j2
    _ = _ := by ring
  have hH := owners.card_pos
  have hK : 0 < K := by
    by_contra! hn
    have hz : K = 0 := by omega
    rw [hz, zero_mul] at count
    omega
  have d := Nat.le_of_dvd L.slope.den_pos (bounds.physical_den.trans bounds.beta_den)
  have hd : X.H.card * (L.physical m r).den < 2*K*X.P := calc
    _ ≤ (2*K*G) * L.slope.den := Nat.mul_le_mul cG d
    _ = (2*K) * (G*L.slope.den) := Nat.mul_assoc ..
    _ < _ := Nat.mul_lt_mul_of_pos_left bounds.slope_den (by positivity)
  refine ⟨hd, ?_⟩
  have hH' : (0 : ℚ) < X.H.card := by exact_mod_cast hH
  have hG : (0 : ℚ) < G := by exact_mod_cast (show 0 < G by dsimp [G]; omega)
  have hCG : (X.H.card : ℚ) ≤ (2*K)*G := by exact_mod_cast cG
  have div : 4*(X.P : ℚ)^2/G ≤ 8*(X.P : ℚ)^2*K/X.H.card := by
    rw [div_le_div_iff₀ hG hH']
    linarith only [mul_le_mul_of_nonneg_left hCG (by positivity : (0 : ℚ) ≤ 4*(X.P : ℚ)^2)]
  exact bounds.physical_abs.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl div) (Nat.cast_nonneg _))

/-- Exact finite certificate returned on the selected pair (see (14)–(15)). -/
def Certified (X : OwnerBox) (B : Bank) (g : Glyph) (M : Menu) (ρ : ℚ) (K m : ℕ)
    (r : ℤ) (rp : (p : ℕ) → ZMod p) (L : Line) : Prop :=
  let J := support X B g M ρ L
  let F := L.physical m r
  2 ≤ J.card ∧ X.H.card ≤ K*J.card ∧ HeightBounds X J L m r ∧
    X.H.card * F.den < 2*K*X.P ∧
    |F| ≤ (m : ℚ) * (1 + 2*(X.P : ℚ) + 8*(X.P : ℚ)^2*K/X.H.card) ∧
    ∀ p ∈ J, Matches F p (rp p)

theorem certified_of_count {X : OwnerBox} {B : Bank} {g : Glyph} {M : Menu} {L : Line}
    {ρ : ℚ} {K m : ℕ} {r : ℤ} {rp : (p : ℕ) → ZMod p}
    (count : X.H.card ≤ K * (support X B g M ρ L).card) (large : K < X.H.card)
    (hr : 0 ≤ r ∧ r < (m : ℤ)) (prime : ∀ p ∈ X.H, p.Prime)
    (digit : ∀ p ∈ X.H, rp p = (r : ZMod p) + m * (X.a p : ZMod p)) :
    Certified X B g M ρ K m r rp L := by
  have owners := card_pos.mp ((Nat.zero_le _).trans_lt large)
  let J := support X B g M ρ L
  have rich : 2 ≤ J.card := by
    by_contra! hsmall
    have : K * J.card ≤ K * 1 := Nat.mul_le_mul_left _ (by omega)
    change X.H.card ≤ K*J.card at count
    omega
  have sub : J ⊆ X.H := filter_subset _ _
  have onLine (p) (hp : p ∈ J) : L.On X.a p := (mem_filter.mp hp).2.2
  have bounds := height_bounds sub rich onLine hr
  obtain ⟨den, abs⟩ := bounds.of_counts rich owners count
  exact ⟨rich, count, bounds, den, abs, bounds.match_all rich sub onLine
    (fun p hp => prime p (sub hp)) (fun p hp => digit p (sub hp))⟩

/-- One sufficiently populated catalogue gives ONE physical intercept, with
both the support-dependent bounds of Common and explicit input-count bounds.
`large` is precisely the strict pigeonhole threshold that forces two points. -/
theorem physical_line {ι : Type*} {X : OwnerBox} {B : Bank} {g : Glyph} {b : (q : ℕ) → ZMod q}
    {I : Finset ι} {M : MenuFamily ι} {S Y m : ℕ} {ρ W : ℚ} {r : ℤ} {rp : (p : ℕ) → ZMod p}
    (h : Packing X B S ρ Y W) (hw : ∀ i ∈ I, Width B (M i) S)
    (hc : ∀ i ∈ I, Compatible X B g b (M i)) (fits : ∀ p ∈ X.H, ∃ i ∈ I, Fits B g (M i) ρ p)
    (large : I.card * lineBudget S ρ < X.H.card) (hr : 0 ≤ r ∧ r < (m : ℤ))
    (prime : ∀ p ∈ X.H, p.Prime) (digit : ∀ p ∈ X.H, rp p = (r : ZMod p) + m * (X.a p : ZMod p)) :
    ∃ i ∈ I, ∃ L ∈ lineCover X B g (M i) ρ,
      Certified X B g (M i) ρ (I.card * lineBudget S ρ) m r rp L := by
  have owners := card_pos.mp ((Nat.zero_le _).trans_lt large)
  obtain ⟨i, hi, L, hL, count⟩ := rich_line h hw hc fits owners
  exact ⟨i, hi, L, hL, certified_of_count count large hr prime digit⟩

end Erdos970.Research.LinePack125
