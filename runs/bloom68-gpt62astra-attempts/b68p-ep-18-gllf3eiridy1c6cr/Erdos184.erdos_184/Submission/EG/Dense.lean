import Submission.EG.DenseAssemble
import Submission.EG.Buffer
import Submission.EG.Branches
import Submission.EG.Contract
import Submission.EG.Screen
import Submission.EG.Palette
import Submission.EG.Peeling
import Submission.EG.Cleanup

/-!
# Assembly of the dense induction step

The outside recursion is made *before* using the robust internal patch. Each outside
cycle lifts through its own sequence of distinct branch sets; the inside recursion
only pays for the edges left over after those routes. Enough vertices are saved in the
two recursions together to absorb the cleanup and the singleton charges.
-/
namespace EG.Dense
open Finset Filter

private def allowance : ℕ := 2^2000 + 32

def unitPrice : ℕ := 200 * allowance

/-- The two recursive prices plus an allowance per inner-patch vertex fit in the
ambient price as soon as the joint saving is one two-hundredth of a patch order. -/
private theorem pay {m l a b q n : ℕ} {z : ℝ} (hz : (unitPrice : ℝ) ≤ z)
    (hm : (m : ℝ) ≤ z*a) (hl : (l : ℝ) ≤ z*b) (hs : 200*(a+b)+q ≤ 200*n) :
    ((m + l + allowance*q : ℕ) : ℝ) ≤ z*n := by
  have hn : 0 ≤ z := (Nat.cast_nonneg _).trans hz
  have hs' : 200*((a:ℝ)+b)+q ≤ 200*n := by exact_mod_cast hs
  have hz' : 200 * (allowance : ℝ) ≤ z := by simpa only [unitPrice, Nat.cast_mul, Nat.cast_ofNat] using hz
  push_cast
  nlinarith only [hm,hl,mul_le_mul_of_nonneg_left hs' hn,
    mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg q)]

/-- A buffered patch at a large enough log scale suffices, assuming local peeling
and the claimed price for smaller orders. -/
theorem of_buffered {V : Vs} {E : Ed} {n : ℕ} (hV : V.card = n) (hon : On V E)
    (hk : 40000 ≤ lg n) (peel : PeelAt n (8*betaDen n) (cleanWidth n)) (p : Buffered V E n)
    {z : ℝ} (hz : (unitPrice : ℝ) ≤ z)
    (ih : ∀ {W : Vs} {F : Ed}, W.card < n → On W F → RB F (z * W.card)) : RB E (z*n) := by
  classical
  let Q := p.Q
  let R := p.R
  let I := inside R Q
  let H := cross R Q (V \ Q)
  let O := inside R (V \ Q)
  have onR : On V R := hon.mono Subset.rfl p.remain
  have onI : On Q I := onR.inside _
  have onO : On (V \ Q) O := onR.inside _
  have hQ : Q ⊆ V := p.sub
  have hqn : Q.card ≤ n := (card_le_card hQ).trans hV.le
  have hq : 2 ≤ Q.card := p.qpos
  have hkn : 0 < lg n := by omega
  have huge : 64 * (3 + 4 * lg Q.card) ≤ p.scale^8 := by
    have hl := lg_mono hqn
    calc
      _ ≤ (lg n)^2 := by nlinarith only [hl, hk, Nat.mul_le_mul_left (lg n) hk]
      _ ≤ initialWidth n := Nat.pow_le_pow_right hkn (by decide)
      _ ≤ p.scale^8 := p.large.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨J,K,dJK,hJK,rJ,rK⟩ := Color.exists_robust_split Q I p.robust (pow_pos hkn _) huge
  have subJ : J ⊆ I := hJK ▸ subset_union_left
  have subK : K ⊆ I := hJK ▸ subset_union_right
  have onJ := onI.mono Subset.rfl subJ
  obtain ⟨s⟩ := Screen.screened_of_thin (by omega : 2 ≤ lg n) p.large p.thin rK
  obtain ⟨br⟩ := Branch.branches_of_screened hk hV.le hQ hq onJ rJ p.large p.thin s
  have subkeep : br.keep ⊆ H := br.keepSub.trans sdiff_subset
  obtain ⟨W,F,hW,hsize,lift⟩ := br.contract hQ onO onJ (fun _ _ h => (adj_cross.mp (subkeep h)).2)
  have sizeW : 1000*W.card + 999*Q.card ≤ 1000*n := by
    have := br.small
    change W.card ≤ V.card-Q.card+(Q\br.groups.biUnion id).card+br.groups.card at hsize
    change 1000*((Q\br.groups.biUnion id).card+br.groups.card) ≤ Q.card at this
    omega
  obtain ⟨m,hm,pm⟩ := ih (by omega : W.card < n) hW
  obtain ⟨used,hused,outer⟩ := lift m hm
  let P := Q ∪ s.Y
  let U := (I ∪ s.taken) \ used
  have psub : P ⊆ V := union_subset hQ (s.Ys.trans sdiff_subset)
  have psize : P.card ≤ Q.card + s.Y.card := card_union_le ..
  have pon : On P U := by
    intro x y he
    rcases mem_union.mp (mem_sdiff.mp he).1 with h | h
    · exact (onI.mono (subset_union_left : Q ⊆ P) Subset.rfl) x y h
    · exact s.takenOn _ _ h
  obtain ⟨part,doH,doI,dHI⟩ := trisection onR Q
  have dIT : Disjoint I s.taken := dHI.symm.mono_right s.takenSub
  have prot : K ∪ s.taken ⊆ U := by
    intro e he
    rcases mem_union.mp he with h | h
    · exact mem_sdiff.mpr ⟨mem_union_left _ (subK h), fun hu => disjoint_left.mp dJK (hused hu) h⟩
    · exact mem_sdiff.mpr ⟨mem_union_right _ h, fun hu => disjoint_left.mp dIT (subJ (hused hu)) h⟩
  have pr : Robust P U (8*betaDen n) (cleanWidth n) := s.core.mono prot le_rfl le_rfl
  obtain ⟨B,hB,X,hX,onX,covY,ss⟩ := peel ((card_le_card psub).trans hV.le) pon pr
  have slack : 200*(W.card + B.card) + Q.card ≤ 200*n := by
    have := s.YsSmall
    change 10000*s.Y.card ≤ Q.card at this
    omega
  obtain ⟨l,hl,pl⟩ := ih (by omega : B.card < n) onX
  have inner : Covers U (l+10*P.card) := by
    rw [← union_sdiff_of_subset hX]
    exact hl.union covY disjoint_sdiff
  have covR := assemble part doH doI dHI s.singleSub s.takenSub s.apart br.keepSub
    (hused.trans subJ) outer inner s.singleCost br.cost
  have covE : Covers E ((((m+(l+10*P.card))+(Q.card+Q.card)))+(2^2000)*Q.card) := by
    rw [← union_sdiff_of_subset p.remain]
    exact covR.union p.covered disjoint_sdiff
  refine ⟨m+l+allowance*Q.card,covE.mono ?_,pay hz pm pl slack⟩
  change m+(l+10*P.card)+(Q.card+Q.card)+(2^2000)*Q.card ≤ m+l+(2^2000+32)*Q.card
  rw [Nat.add_mul]
  have := s.YsSmall
  change 10000*s.Y.card ≤ Q.card at this
  omega

/-- Uniform unit-price induction for every sufficiently large dense graph. -/
theorem eventual : ∀ᶠ n : ℕ in atTop, DenseStepAt n unitPrice := by
  filter_upwards [Buffer.eventually_buffered, Buffer.eventually_large_log 40000] with n hb hk
  have peel : PeelAt n (8*betaDen n) (cleanWidth n) := by
    intro V E hm onE hr
    by_cases h : 2 ≤ V.card
    · obtain ⟨g⟩ := Palette.exists_peelLayout (by omega) hm h onE hr
      exact peel_of_layout onE g
    · exact peel_of_card_le_one onE (by omega)
  intro V E hV onE hbig z hz ih
  obtain ⟨p⟩ := hb (Cleanup.cleanAt_of_peelAt peel) hV onE hbig
  exact of_buffered hV onE hk peel p hz ih

end EG.Dense
