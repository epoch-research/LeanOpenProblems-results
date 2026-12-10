import Submission.Proof.MesoPackTable
import Submission.Proof.HeightCalibrateSeed
import Submission.Proof.MixedMinorConic

/-! # The only physical incidence input
Both walls are arbitrary real Cartesian polynomials at the **same ordinary
reading**. Only the two specified marks are tested. No rank, motion, diffuse
marginal, or rectangle estimate is an input. -/
namespace MinorExtract
noncomputable section
open MixedMinor Finset HeightCalibrate MesoPack
open scoped Classical

abbrev cart (z : ℂ) : Pt ℝ := (z.re,z.im)
def OnWall (W : Plane ℝ) (z : ℂ) := atPt (cart z) W = 0

def Carried {I : Type*} (pos : I → ℂ) (d : ℕ) (A : Finset I) :=
  ∃ W : Plane ℝ, W ≠ 0 ∧ W.totalDegree ≤ d ∧ ∀ i ∈ A, OnWall W (pos i)

def hits (T : MesoPack.Table) (i j : Fin 3) (P Q : Plane ℝ) :=
  T.sites.filter fun h => OnWall P (T.w h i) ∧ OnWall Q (T.w h j)

/-- A bound on actual site keys (not the product of two marginal counts). -/
def PoorAt (d L n : ℕ) (T : MesoPack.Table) := ∀ i j : Fin 3, i ≠ j → ∀ P Q : Plane ℝ,
  P ≠ 0 → P.totalDegree ≤ d → Q ≠ 0 → Q.totalDegree ≤ d → L*(hits T i j P Q).card ≤ n^2

def PoorCarriers (d : ℕ) := ∀ L : ℕ, 0 < L → ∃ N : ℕ, ∀ T : MesoPack.Table,
  N ≤ T.pins.card → PoorAt d L T.pins.card T

/-- Small numerical tables may have been padded by unused labels. No
monotonicity or rate for the static estimate is required. -/
theorem PoorCarriers.padded {d : ℕ} (poor : PoorCarriers d) (L : ℕ) (pos : 0 < L) :
    ∃ N, ∀ n ≥ N, ∀ T : MesoPack.Table, T.pins.card ≤ n → PoorAt d L n T := by
  obtain ⟨m,hm⟩ := poor L pos; refine ⟨(L+1)*(m+1),?_⟩
  intro n hn T sub i j ne P Q hp dp hq dq
  by_cases h : m ≤ T.pins.card
  · exact (hm _ h i j ne P Q hp dp hq dq).trans (Nat.pow_le_pow_left sub 2)
  · have a : L*T.pins.card ≤ n := (Nat.mul_le_mul_left L (le_of_not_ge h)).trans (by nlinarith only [hn])
    have c := (card_filter_le .. : (hits T i j P Q).card ≤ T.sites.card).trans T.sites_le
    exact (Nat.mul_le_mul_left L c).trans (by simpa only [sq,← mul_assoc] using Nat.mul_le_mul a sub)

/-- Static adapter: a theorem pricing **whole numerical tables whose marks
all hit** two walls suffices. Restrict to the hits, reprice the child at its
own pin count, and absorb children below the static cutoff. -/
theorem PoorCarriers.of_static {d : ℕ}
    (static : ∀ L : ℕ, 0 < L → ∃ m, ∀ T : MesoPack.Table, m ≤ T.pins.card →
      ∀ i j : Fin 3, i ≠ j → ∀ P Q : Plane ℝ, P ≠ 0 → P.totalDegree ≤ d → Q ≠ 0 → Q.totalDegree ≤ d →
      (∀ h ∈ T.sites, OnWall P (T.w h i) ∧ OnWall Q (T.w h j)) → L*T.sites.card ≤ T.pins.card^2) :
    PoorCarriers d := by
  intro L hl; obtain ⟨m,hm⟩ := static L hl; refine ⟨(L+1)*(m+1),?_⟩
  intro T hn i j ne P Q hp dp hq dq
  let S := hits T i j P Q; let U := T.restrict S (filter_subset ..)
  have cap : U.pins.card ≤ T.pins.card := card_le_card (T.used_subset (filter_subset ..))
  change L*U.sites.card ≤ _
  by_cases h : m ≤ U.pins.card
  · exact (hm U h i j ne P Q hp dp hq dq fun _ hh => (mem_filter.mp hh).2).trans (Nat.pow_le_pow_left cap 2)
  · have a : L*U.pins.card ≤ T.pins.card := (Nat.mul_le_mul_left L (le_of_not_ge h)).trans (by nlinarith only [hn])
    exact (Nat.mul_le_mul_left L U.sites_le).trans (by simpa only [sq,← mul_assoc] using Nat.mul_le_mul a cap)

/-- Read any labelled side sublist against the same two walls in the numerical
parent. Only site-key injectivity (not possible-circle multiplicity) is used. -/
theorem wallPrice_of_keys {E I : Type*} (M : Finset E) (pos : I → ℂ) (key : E → ℂ)
    (row col : E → I) (T : MesoPack.Table) (i j : Fin 3) (ne : i ≠ j)
    (inj : Set.InjOn key ↑M) (ok : ∀ e ∈ M, key e ∈ T.sites ∧ T.w (key e) i = pos (row e) ∧ T.w (key e) j = pos (col e))
    {d L n : ℕ} (lp : 0 < L) (h : PoorAt d L n T) : WallPrice (Carried pos d) row col M (n^2/L) := by
  rintro A B ⟨P,hp,dp,wa⟩ ⟨Q,hq,dq,wb⟩; apply (Nat.le_div_iff_mul_le lp).mpr
  have sub : (M.filter fun e => row e ∈ A ∧ col e ∈ B).card ≤ (hits T i j P Q).card := by
    apply card_le_card_of_injOn key _ (inj.mono (filter_subset ..))
    intro e he; obtain ⟨hm,ha,hb⟩ := mem_filter.mp he; obtain ⟨hs,er,ec⟩ := ok e hm
    exact mem_filter.mpr ⟨hs,er ▸ wa _ ha,ec ▸ wb _ hb⟩
  exact (Nat.mul_le_mul_right L sub).trans ((Nat.mul_comm ..).trans_le (h i j ne P Q hp dp hq dq))

end
end MinorExtract
