import Submission.RunSplit
import Submission.RunArrays
import Submission.RunFinish

/-! # Uniform quota for opposite-tangency refinement
Combines the discarded-mark estimates on a *whole run* with one split of a
balanced near-extremizer. All choices refer to original marked subsets. -/
namespace Erdos104.RunSidon
open Finset
variable {T : Type*} {E A B C F : T → Type*} [∀ t, Field (F t)] [∀ t, CharZero (F t)]

theorem hereditary (R : ∀ t, Row (E t) (A t) (B t) (C t)) {d : ℕ} (hd : 0 < d)
    (hs : ∀ t, (R t).Strict) (hc : ∀ t, (R t).Caps d)
    (hSplit : ∀ h : ℕ, ∃ N : ℕ, ∀ (t : T) (M : Finset (E t)), M ⊆ (R t).root →
      N ≤ (R t).width M → (R t).Choice (F t) M h)
    (hRun : ∀ h : ℕ, ∃ N : ℕ, ∀ (t : T) (M U : Finset (E t)), M ⊆ (R t).root →
      N ≤ (R t).width M → (R t).reaches M U →
      h * ((R t).exceptional M U).card ≤ ((R t).width M)^2) :
    ∀ j : ℕ, ∃ N : ℕ, ∀ (t : T) (M : Finset (E t)), M ⊆ (R t).root →
      ∀ n : ℕ, N ≤ n → (R t).width M ≤ n → j*M.card ≤ n^2 := by
  intro j
  obtain ⟨N,hN⟩ := diagram_quota (diagram R hs) hd (caps_diagram R hs hc)
    (fun η _ _ => cumulative_of_exceptions R hs hc hRun η) (nodes_of_choices R hs hSplit) j
  exact ⟨N,fun t M hM n hn hw => hN ⟨t,M,hM⟩ n hn hw⟩
end Erdos104.RunSidon
