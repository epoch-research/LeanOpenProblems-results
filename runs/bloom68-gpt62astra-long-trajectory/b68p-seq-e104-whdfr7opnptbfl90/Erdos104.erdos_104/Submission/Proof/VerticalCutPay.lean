import Submission.Proof.VerticalCutBins

/-! Linearized catalog bills can be summed over different strata without
paying for every formal fine address. -/
namespace Research104.VerticalCut
noncomputable section
open Finset MesoPack Audit104.FiberPacket
open scoped Classical

def fee (A H t : ℕ) : ℝ := 16*A*H^2 * catalogPrice ((A*H+1)*t) t
def ready (A H t : ℕ) := cutoff (childDensity (1/(H:ℝ)^2/8) (A*H+1)) ≤ t

def Paid (t A m V W : ℕ) := ∀ B≥A, ∀ H : ℕ, 0<H → ready B H t →
    (m:ℝ) ≤ (t:ℝ)/H*V + fee B H t*W

theorem pay_bins {I J : Type*} [Fintype I] [Fintype J] {T : Table} (F : Bins T I J) {t A V W : ℕ} (tp : 0<t)
    (cap : ∀ i, (F.part i).card≤A*t^2) (width : ∀ j,(F.pool j).card≤t)
    (vis : ∑ i,(visitors T (F.part i)).card ≤ V) (wc : Fintype.card J≤W) : Paid t A (∑ i,(F.part i).card) V W := by
  intro B hB H hH large; have use := F.bill (U := 1) tp hH (by decide) (fun i ↦ (cap i).trans (Nat.mul_le_mul_right _ hB)) (by simpa using width) (by simpa [ready] using large)
  simp only [one_mul] at use; rw [Nat.cast_sum]; have v : (∑ i,((visitors T (F.part i)).card:ℝ))≤V := by exact_mod_cast vis
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr wc : (Fintype.card J:ℝ)≤W) (by dsimp [fee]; positivity : 0≤fee B H t)
  dsimp [fee] at h ⊢; nlinarith only [use,mul_le_mul_of_nonneg_left v (show 0≤(t:ℝ)/H by positivity),h]

theorem pay_codes {I J : Type*} [Fintype I] [Fintype J] (T : Table) {t A B : ℕ} (tp : 0<t) (S : Finset ℂ) (hs : S⊆T.sites)
    (key : ℂ → I) (coarse : I → J) (pool : J → Finset ℂ) (fixed : ∀ z∈S,T.w z 2∈pool (coarse (key z)))
    (width : ∀ j,(pool j).card≤t) (cap : ∀ i,(codePart S key i).card≤A*t^2)
    (loc : ∀ (j : Fin 2) (p : ℂ) (U : Finset I) (rep : U → ℂ),
      (∀ i, rep i∈S ∧ T.w (rep i) j.castSucc=p ∧ key (rep i)=i.val) → U.card≤B) :
    Paid t A S.card (2*T.pins.card*B) (Fintype.card J) := by
  let F : Bins T I J := ⟨codePart S key,coarse,pool,fun _ ↦ (filter_subset ..).trans hs,part_disj S key,fun _ z hz ↦ (mem_filter.mp hz).2 ▸ fixed z (mem_filter.mp hz).1⟩
  simpa only [F,part_sum] using pay_bins F tp cap width (visit_sum T S hs key B loc) le_rfl

end
end Research104.VerticalCut
