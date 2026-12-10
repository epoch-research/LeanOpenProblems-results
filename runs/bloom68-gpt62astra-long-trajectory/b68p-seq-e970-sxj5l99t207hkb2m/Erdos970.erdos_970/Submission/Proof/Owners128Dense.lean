import Submission.Proof.Owners128Ledger
import Submission.Proof.Owners128Dyad

/-! # A full rich dyad inside an arbitrary prescribed owner restriction -/
namespace Erdos970.Research.Owners128
open Finset Real Filter Supply126
open scoped Topology
noncomputable section

/-- First apply the private ledger to the requested poor owners, then pay
for incomplete dyads and pigeonhole. The threshold is independent of the
word, translate and owner mask. In particular even a mask chosen against a
previous chart is not replaced by the full prime band. -/
theorem dense_owners {v w η : ℝ} (hv : (1:ℝ)/3 < v) (hvw : v < w)
    (hw : w < 1/2) (hη : 0 < η) :
    ∃ K > (0:ℝ), ∃ d > (0:ℝ), ∀ᶠ x : ℕ in atTop,
      let N := ((x^2 : ℕ) : ℝ)
      ∀ (n : ℕ) (a : ℤ), Full x n a → ∀ S ⊆ band N v w, η ≤ recip S →
        ∃ (P : ℕ) (O : Finset ℕ), (∃ j : ℕ, P = 2^j) ∧
          N^v ≤ (P:ℝ) ∧ 2*(P:ℝ) ≤ N^w ∧ O ⊆ S ∧ d*P/log N ≤ O.card ∧
          ∀ p ∈ O, P ≤ p ∧ p < 2*P ∧ SharpRow x n a K p := by
  classical
  have h₄ : 0 < η/4 := by positivity
  obtain ⟨K,kp,lose⟩ := poor_mass hv hw.le h₄
  refine ⟨K,kp,(η/2)/3,by positivity,?_⟩
  filter_upwards [lose,square_tendsto.eventually (end_dyads (show 0<v by linarith) (show 0<w by linarith) h₄),
    square_tendsto.eventually_gt_atTop 1,(tendsto_log_atTop.comp square_tendsto).eventually_ge_atTop 1] with x debt ends big logbig
  dsimp only; intro n a full S sub mass
  let N := ((x^2 : ℕ) : ℝ)
  let T := S ∩ fullBank N v w
  let G := T.filter (SharpRow x n a K)
  have ts : T ⊆ S := inter_subset_left
  have gt : G ⊆ T := filter_subset ..
  have endSub : S \ T ⊆ band N v w \ fullBank N v w := by
    intro p hp; obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨sub hs,fun h => ht (mem_inter.mpr ⟨hs,h⟩)⟩
  have bad := debt n a full (T \ G) ((sdiff_subset.trans ts).trans sub) (by
    intro p hp h; obtain ⟨ht,hg⟩ := mem_sdiff.mp hp; exact hg (mem_filter.mpr ⟨ht,h⟩))
  have keep : η/2 ≤ recip G := by
    linarith only [(recip_mono endSub).trans ends,reciprocal_split ts,reciprocal_split gt,bad,mass]
  obtain ⟨P,O,dy,lo,hi,og,ct,box⟩ := mass_dyad big logbig (by linarith : w≤1) (half_pos hη) (gt.trans inter_subset_right) keep
  exact ⟨P,O,dy,lo,hi,(og.trans gt).trans ts,ct,fun p hp => ⟨(box p hp).1,(box p hp).2,(mem_filter.mp (og hp)).2⟩⟩

end
end Erdos970.Research.Owners128
