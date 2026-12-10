import Submission.Proof.Supply126Masks
import Submission.Proof.Supply126Variants

/-! # The matched-target, matched-slot, single-defect specialization

Only the prime masks and the power gap are inputs. Their total reciprocal
mass is counted once, not once per way of factoring the same column.
-/
namespace Erdos970.Research.Supply126
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Literal `c ε A ℓ` gain for a forced defect. The per-band mismatch
allowance is `.1` (not `.1` divided by the number of lower bands). -/
theorem cofactor {A M α x u ε : ℝ} {r s : ℕ} (hA : 0<A) (hM : 0<M) (ha : 0<α)
    (hr : 1 ≤ r) (width : 80*(r:ℝ) ≤ s*log 2) (sep : α*(2:ℝ)^s ≤ M)
    (hu : 0 ≤ u) (gap : u<x) (hε : 0<ε) (small : ε ≤ 1/2000) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℝ in atTop, let L := log N; let ℓ := log L; let T := fullBank L M (2*M)
      ∀ (H : ℝ) (D Q : Finset ℕ) (F : ℕ → Finset ℕ), N^x ≤ sqrt H →
        (∀ t ∈ D, t.Prime ∧ L^(2*M) < (t:ℝ) ∧ (t:ℝ) ≤ N^u) → ε/2 ≤ recip D → recip D ≤ 2*ε →
        Q ⊆ T → recip (T \ Q) ≤ 1/10 →
        (∀ i<s, F i ⊆ fullBank L (α*2^i) (α*2^(i+1))) →
        (∀ i<s, recip (fullBank L (α*2^i) (α*2^(i+1)) \ F i) ≤ 1/10) →
        let S := (range s).biUnion F
        let G := phiMass (combined T D S Q D r ⌊sqrt H/L^10⌋₊ (sqrt H) (L^A))
        log H/2 - 10*ℓ + ε*A*ℓ/2048 ≤ G ∧ G ≤ log H/2 + A*ℓ + C := by
  have hw : 40*(r:ℝ) ≤ log ((2:ℝ)^s) := by rw [log_pow]; linarith only [width,Nat.cast_nonneg (α:=ℝ) r]
  have hs₀ : 32*(r:ℝ) ≤ (s:ℝ)/2 := by
    have h := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) s)
    linarith only [width,h,Nat.cast_nonneg (α:=ℝ) s,Nat.cast_nonneg (α:=ℝ) r]
  obtain ⟨C,hC,h⟩ := extraction (x:=x) (u:=u) hA hM ha hw (by positivity) hr sep hu gap
  refine ⟨C,hC,?_⟩
  filter_upwards [h,tendsto_log_atTop.eventually (matched_bands ha s),tendsto_log_atTop.eventually (target_bank hM),
    tendsto_log_atTop.eventually_ge_atTop 1] with N hh hf ht hL
  dsimp only at hh ⊢
  intro H D Q F hH hd d₁ d₂ hq loss inc lost
  let L := log N; let T := fullBank L M (2*M); let S := (range s).biUnion F
  have hS := hf F inc lost
  have hG := hh H D S Q D hH (fun t h => ⟨(hd _ h).1,(hd _ h).2.1⟩) hS.1 hq (Or.inr Subset.rfl)
    (fun t h => (hd t h).2.2) (Or.inl (hs₀.trans hS.2)) (by linarith only [d₂,small])
  have hQ : 1/2 ≤ recip Q := by
    have hsum := reciprocal_split hq
    linarith only [ht.1,loss,hsum]
  have hc := mask_coefficient (Q:=Q) (P:=D) (a:=A*log L) (by norm_num : (0:ℝ)≤1/2) (show 0 ≤ ε/2 by positivity)
    (mul_nonneg hA.le (log_nonneg hL)) hQ d₁
  refine ⟨le_trans ?_ hG.1,hG.2⟩
  apply add_le_add le_rfl; change ε*A*log L/2048 ≤ recip Q*recip D*(A*log L/512)
  linarith only [hc]

end
end Erdos970.Research.Supply126
