import Submission.TwinTransfer104

/-! # Finite transfer for paired unit-circle witnesses

Both the hub companion and the opposite site are given maps, injective on their respective
roles. A single real snapshot of all roles and both images suffices to transport the data.
-/

namespace Erdos104.PairedTransfer
open RealLens Finset Filter

/-- A witness includes the prescribed second site `u q`, not a separately chosen lens. -/
def PairedWitness {K : Type*} [Field K] (A B C : Finset (Pt K)) (d u : Pt K → Pt K)
    (q : Pt K) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ d c ≠ c ∧ u q ≠ q ∧ Inc a q ∧ Inc b q ∧ Inc q c ∧
    Inc a (u q) ∧ Inc b (u q) ∧ Inc (u q) (d c)

/-- The three budgets count distinct primary points. There is no disjointness or global
injectivity hypothesis. -/
def Bound (K : Type*) [Field K] (k n : ℕ) : Prop :=
  ∀ (A B C Q : Finset (Pt K)), A.card ≤ n → B.card ≤ n → C.card ≤ n →
    ∀ d u : Pt K → Pt K, Set.InjOn d C → Set.InjOn u Q →
      (∀ q ∈ Q, PairedWitness A B C d u q) → k * Q.card ≤ n^2

def RealPaired : Prop := ∀ k : ℕ, ∀ᶠ n in atTop, Bound ℝ k n

/-- Transport a role map through a snapshot containing both its domain and its image.
Outside the transported domain the extension has no prescribed values. -/
private theorem transport_map {α β : Type*} [DecidableEq β] {W S : Finset α}
    (f : α → β) (hf : Set.InjOn f W) (hS : S ⊆ W) (v : α → α) (hv : Set.InjOn v S)
    (hvW : ∀ x ∈ S, v x ∈ W) :
    ∃ g : β → β, (∀ x ∈ S, g (f x) = f (v x)) ∧ Set.InjOn g (S.image f) := by
  let e (x : S) := f x
  have he : Function.Injective e := fun x y h => Subtype.ext (hf (hS x.2) (hS y.2) h)
  let g := Function.extend e (fun x : S => f (v x)) id
  have hg (x) (hx : x ∈ S) : g (f x) = f (v x) := he.extend_apply _ _ ⟨x, hx⟩
  refine ⟨g, hg, ?_⟩
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  rw [hg a ha, hg b hb] at hxy
  exact congrArg f (hv ha hb (hf (hvW a ha) (hvW b hb) hxy))

/-- Transfer a single bound, with the same `k` and `n`, from the reals to their ultrapower. -/
theorem Bound.hyperreal {k n : ℕ} (H : Bound ℝ k n) : Bound Hyperreal k n := by
  classical
  intro A B C Q hA hB hC d u hd hu hQ
  let W := A ∪ B ∪ C ∪ Q ∪ C.image d ∪ Q.image u
  have hAW : A ⊆ W := by intro x hx; simp [W, hx]
  have hBW : B ⊆ W := by intro x hx; simp [W, hx]
  have hCW : C ⊆ W := by intro x hx; simp [W, hx]
  have hQW : Q ⊆ W := by intro x hx; simp [W, hx]
  have hdW (c) (hc : c ∈ C) : d c ∈ W :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem d hc))
  have huW (q) (hq : q ∈ Q) : u q ∈ W := mem_union_right _ (mem_image_of_mem u hq)
  obtain ⟨f, hf, hinc, _⟩ := TwinTransfer.snapshot W
  obtain ⟨D, hD, hDi⟩ := transport_map f hf hCW d hd hdW
  obtain ⟨U, hU, hUi⟩ := transport_map f hf hQW u hu huW
  have sep {x y} (hx : x ∈ W) (hy : y ∈ W) (hne : x ≠ y) : f x ≠ f y :=
    fun h => hne (hf hx hy h)
  have size : (Q.image f).card = Q.card := card_image_of_injOn (hf.mono hQW)
  rw [← size]
  apply H (A.image f) (B.image f) (C.image f) (Q.image f) (card_image_le.trans hA)
    (card_image_le.trans hB) (card_image_le.trans hC) D U hDi hUi
  intro z hz
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hdc, huq, haq, hbq, hqc, hau, hbu, hud⟩ := hQ q hq
  refine ⟨f a, mem_image_of_mem f ha, f b, mem_image_of_mem f hb, f c, mem_image_of_mem f hc, ?_⟩
  rw [hD c hc, hU q hq]
  exact ⟨sep (hAW ha) (hBW hb) hab, sep (hAW ha) (hCW hc) hac, sep (hBW hb) (hCW hc) hbc,
    sep (hdW c hc) (hCW hc) hdc, sep (huW q hq) (hQW hq) huq,
    hinc _ (hAW ha) _ (hQW hq) haq, hinc _ (hBW hb) _ (hQW hq) hbq, hinc _ (hQW hq) _ (hCW hc) hqc,
    hinc _ (hAW ha) _ (huW q hq) hau, hinc _ (hBW hb) _ (huW q hq) hbu, hinc _ (huW q hq) _ (hdW c hc) hud⟩

end Erdos104.PairedTransfer
