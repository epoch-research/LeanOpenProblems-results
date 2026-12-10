import Submission.Proof.FlagSampling
import Submission.Proof.FlagRates

/-! Extend the sampled flag by zero away from the finite image of the actual sites.
In particular the ambient type of labels needs no finiteness or inhabitation assumption. -/
namespace Erdos138.FlagSampling
open Finset

/-- Version of `exists_flags` on the finite support `sites.image t` in an arbitrary type.
The last estimate weights each occurrence of an address by its actual site multiplicity. -/
theorem exists_flags_on_sites {X : Type*} [DecidableEq X] (sites : Finset ℕ) (t : ℕ → X)
    (large small : Finset (Finset X)) {k w h l : ℕ} {ρ z budget : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 2) (hz : 1 ≤ z) (hb : 0 < budget)
    (hlarge : ∀ S ∈ large, S ⊆ sites.image t ∧ S.card ≤ k)
    (hsmall : ∀ S ∈ small, S ⊆ sites.image t ∧ w ≤ S.card)
    (H : EventBudget (large.card : ℝ) (small.card : ℝ) k w h l ρ z budget) :
    ∃ F : X → Bool, (∀ S ∈ large, (S.filter (fun x => F x = true)).card < h) ∧
      (∀ S ∈ small, ∀ b : Bool, l ≤ (S.filter (fun x => F x = b)).card) ∧
      ((sites.filter (fun n => F (t n) = true)).card : ℝ) ≤ budget * (sites.card : ℝ) := by
  classical
  let V := sites.image t
  let lift (S : Finset X) := S.subtype (· ∈ V)
  let addr (n : sites) : V := ⟨t n, mem_image_of_mem t n.property⟩
  have hcard {S : Finset X} (hs : S ⊆ V) : (lift S).card = S.card := by
    dsimp only [lift]
    rw [card_subtype, filter_eq_self.mpr (fun _ h' => hs h')]
  have h₁ : ∀ S ∈ large.image lift, S.card ≤ k := by
    intro S hs
    obtain ⟨P, hp, rfl⟩ := mem_image.mp hs
    rw [hcard (hlarge P hp).1]; exact (hlarge P hp).2
  have h₂ : ∀ S ∈ small.image lift, w ≤ S.card := by
    intro S hs
    obtain ⟨P, hp, rfl⟩ := mem_image.mp hs
    rw [hcard (hsmall P hp).1]; exact (hsmall P hp).2
  obtain ⟨F, hU, hD, hC⟩ := exists_flags addr (large.image lift) (small.image lift)
    k w h l ρ z budget hρ hρ' hz hb h₁ h₂ (H.mono hρ.le hρ' hz
      (Nat.cast_le.mpr card_image_le) (Nat.cast_le.mpr card_image_le))
  let G (x : X) := if hx : x ∈ V then F ⟨x,hx⟩ else false
  have hg (x : V) : G x.val = F x := by simp [G, x.property]
  have he {S : Finset X} (hs : S ⊆ V) (b : Bool) :
      ((lift S).filter (fun x => F x = b)).card = (S.filter (fun x => G x = b)).card := by
    rw [← hcard ((filter_subset _ S).trans hs)]
    congr 1
    ext x
    simp only [lift, mem_filter, mem_subtype, hg]
  refine ⟨G, fun S hs => ?_, fun S hs b => ?_, ?_⟩
  · rw [← he (hlarge S hs).1]
    exact hU _ (mem_image_of_mem lift hs)
  · rw [← he (hsmall S hs).1]
    exact hD _ (mem_image_of_mem lift hs) b
  · have ec : univ.filter (fun x : sites => F (addr x) = true) =
        sites.attach.filter (fun x => G (t x.val) = true) := by
      ext x; simp [← hg (addr x), addr]
    rw [ec, filter_attach (fun x => G (t x) = true), card_map, card_attach, Fintype.card_coe] at hC
    exact hC

end Erdos138.FlagSampling
