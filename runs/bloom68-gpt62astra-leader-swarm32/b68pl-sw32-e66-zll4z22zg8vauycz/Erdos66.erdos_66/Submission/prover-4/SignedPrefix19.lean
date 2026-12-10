import Submission.ModelSigns15
import Submission.NormLayer19

/-! Realize the rolling sign table's estimate on the actual mixed-scale prefix and window. -/
namespace Erdos66.Roll
open Finset Erdos66.SignFamily Erdos66.SlopeLayers

/-- Coercion and reindexing interface from the rolling model's actual Jacobi signs. -/
theorem Model.slopeLayerApprox (M : Model) {σ : ℕ → ℕ} {tab : ℕ → ℕ → Bool}
    (hs : StageLayers σ tab) (hk : ∀ t, M.k t = 2^(σ t))
    (hsign : ∀ c i, i < 2^(σ c+1) → M.slopeSign c i = rsign (tab c i))
    (t s : ℕ) (C : Finset ℕ) (ht : C ⊆ M.wall t)
    (hc : ∀ c ∈ C, max (σ t) (σ s) ≤ σ c+1) (hw : 64+8*(t-M.left t) ≤ σ t) :
    SlopeLayers.LayerApprox (M.k t) (M.k s) C (fun c i => (M.slopeSign c i : ℝ))
      (((max (M.k t) (M.k s) : ℕ) : ℝ)^(7/8:ℝ)/3) := by
  intro h phase hp
  simpa only [SlopeLayers.pairLayer, natLayer, Int.cast_mul, Nat.cast_max] using
    M.slopeLayer_error hs hk hsign t s h C phase ht hc hp hw

/-- The normalized product estimate for the common factors in a length-`d` product wall,
including use across adjacent epochs with distinct label moduli. `phase` can be any
function of the factor and the *sum* of the endpoint labels. -/
theorem Model.signed_prefix_near (M : Model) {σ : ℕ → ℕ} {tab : ℕ → ℕ → Bool}
    (hs : StageLayers σ tab) (hk : ∀ t, M.k t = 2^(σ t))
    (hsign : ∀ c i, i < 2^(σ c+1) → M.slopeSign c i = rsign (tab c i))
    (w t s : ℕ) {d L : ℕ} [NeZero L] (z : ZMod L) (C : Finset (Fin d))
    (ht : ∀ c∈C, w+c.val ∈ M.wall t)
    (hc : ∀ c∈C, max (σ t) (σ s) ≤ σ (w+c.val)+1) (hw : 64+8*(t-M.left t) ≤ σ t)
    (hts : σ t ≤ σ s+1) (hst : σ s ≤ σ t+1) (htL : M.k t∣L) (hsL : M.k s∣L)
    (phase : Fin d → ℕ → ℝ) (hp : ∀ c∈C, ∀ h, |phase c h|≤1) :
    let q := max (M.k t) (M.k s)
    |(∑ r : ZMod L, ∏ c ∈ C,
        (1 + ((M.slopeSign (w+c.val) (M.label t r.val) *
              M.slopeSign (w+c.val) (M.label s (z-r).val) : ℤ) : ℝ) *
              phase c (M.label t r.val + M.label s (z-r).val))) / L - 1| ≤ (q:ℝ)^(-1/8:ℝ) := by
  dsimp only
  let C' := C.image fun c => w+c.val
  have ht' : C' ⊆ M.wall t := fun j hj => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact ht _ hi
  have hc' : ∀ j∈C', max (σ t) (σ s) ≤ σ j+1 := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hc _ hi
  obtain ⟨hm,hq,hd⟩ := dyadic_periods (hk t) (hk s) hts hst htL hsL
  have HL := M.slopeLayerApprox hs hk hsign t s C' ht' hc' hw
  simpa only [Int.cast_mul] using model_window_prefix_product M w t s hm hq hd z C _ HL phase hp

end Erdos66.Roll
#print axioms Erdos66.Roll.Model.signed_prefix_near
