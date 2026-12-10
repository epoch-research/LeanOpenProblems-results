import Submission.RollFarFamily18
import Submission.RollRemoteMargin20

/-! # Scheduled remote index and test interfaces -/
namespace Erdos66.Roll.Model
open Finset Filter
variable {M : Model}

lemma midLocal_of_rates (H : Schedule20.Rates M) : ∀ᶠ v in atTop,
    M.MidLocal v (Schedule20.width M v) := by
  filter_upwards [Schedule20.midremote_margin_floor H] with v hv r hr s hs hvs hn
  exact (hv r s hr hs hvs hn).1

lemma midLocal_of_gridWidth {d : ℕ → ℕ} (H : Schedule20.Rates M)
    (hwidth : Schedule20.width M =ᶠ[atTop] d) : ∀ᶠ v in atTop, M.MidLocal v (d v) := by
  filter_upwards [midLocal_of_rates H, hwidth] with v hv hw
  simpa [← hw] using hv

lemma mem_midFamily_iff_old_sender {v d r s : ℕ} (h : M.MidLocal v d)
    (hs : s ∈ receivers v) : (r,s) ∈ M.midFamily v d ↔
      r ∈ ((range (v-1)).filter (fun r ↦ M.L s < M.N (r+1))) := by
  have hs' : s = v-1 ∨ s = v := by simpa [receivers] using hs
  rw [M.mem_midFamily, mem_filter, mem_range]
  exact ⟨fun x ↦ ⟨x.1.2, x.2.2⟩, fun ⟨hr,hR⟩ ↦
    ⟨⟨h _ (by omega) s (by omega) (by omega) hR, hr⟩, hs', hR⟩⟩

lemma old_sender_card_le {v d s : ℕ} (h : M.MidLocal v d) (hs : s ∈ receivers v) :
    ((range (v-1)).filter (fun r ↦ M.L s < M.N (r+1))).card ≤ 2*d+1 := by
  have hsub : (range (v-1)).filter (fun r ↦ M.L s < M.N (r+1)) ⊆ Ico (v-2*d-1) (v-1) := by
    intro r hr
    have hi := (M.mem_midFamily.mp ((mem_midFamily_iff_old_sender h hs).mpr hr)).1
    exact mem_Ico.mpr hi
  have hc := card_le_card hsub
  rw [Nat.card_Ico] at hc
  omega

lemma eventual_old_sender_card {d : ℕ → ℕ} (H : Schedule20.Rates M)
    (hwidth : Schedule20.width M =ᶠ[atTop] d) : ∀ᶠ v in atTop, ∀ s ∈ receivers v,
    ((range (v-1)).filter (fun r ↦ M.L s < M.N (r+1))).card ≤ 2*(d v)+1 := by
  filter_upwards [midLocal_of_gridWidth H hwidth] with v hv s hs
  exact old_sender_card_le hv hs

lemma pairs_midKeep_eq {n v d r s : ℕ} (hl : Monotone M.left) (hv : 0 < v)
    (hn : M.N v ≤ n) (hr : (r,s) ∈ M.midFamily v d) :
    M.pairs n r s (M.midKeep n v s) = M.pairs n r s (fun a _ ↦ M.L s ≤ a) := by
  have hcut := M.remote_separation hl hv hn
  have hrN : M.N (r+1) ≤ M.N (v-1) := M.N_mono hl (M.mem_midFamily.mp hr).1.2
  ext e
  rw [M.mem_pairs_iff, M.mem_pairs_iff]
  unfold midKeep
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,_,hkeep,_⟩; exact ⟨h1,h2,h3,h4,h5,h6,h7,hkeep⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,hkeep⟩; exact ⟨h1,h2,h3,h4,h5,h6,h7,by omega,hkeep,by omega⟩

end Erdos66.Roll.Model
