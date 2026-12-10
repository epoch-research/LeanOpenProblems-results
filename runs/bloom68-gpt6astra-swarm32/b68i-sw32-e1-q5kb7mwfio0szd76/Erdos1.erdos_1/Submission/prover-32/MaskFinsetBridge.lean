import FormalConjecturesUtil

/-! Bridges between Boolean masks, indexed subset sums, and finite sets of natural numbers. -/

namespace MaskFinsetBridge

open Finset

variable {I : Type*} [Fintype I]

noncomputable def mask (s : Finset I) : I → Bool := by
  classical
  exact fun i => decide (i ∈ s)

def weight (w : I → ℕ) (x : I → Bool) : ℕ :=
  ∑ i, if x i then w i else 0

def grade (x : I → Bool) : ℕ := ∑ i, (x i).toNat

@[simp] theorem mask_weight (w : I → ℕ) (s : Finset I) :
    weight w (mask s) = ∑ i ∈ s, w i := by
  classical
  have he : weight w (mask s) = ∑ i : I, if i ∈ s then w i else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [mask, hi]
  rw [he, ← Finset.sum_filter]
  simp

@[simp] theorem mask_grade (s : Finset I) : grade (mask s) = s.card := by
  classical
  have h : grade (mask s) = ∑ i : I, if i ∈ s then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ s <;> simp [mask, hi]
  rw [h, ← Finset.sum_filter]
  simp

theorem mask_injective : Function.Injective (mask : Finset I → I → Bool) := by
  classical
  intro s t h
  ext i
  have hi := congrFun h i
  simpa [mask] using hi

theorem weak_of_masks (w : I → ℕ) (q : ℕ)
    (h : Function.Injective (fun x : I → Bool => (weight w x % q, grade x))) :
    ∀ s t : Finset I, s.card = t.card →
      (∑ i ∈ s, w i) % q = (∑ i ∈ t, w i) % q → s = t := by
  intro s t hc hm
  apply mask_injective
  apply h
  exact Prod.ext (by simpa using hm) (by simpa using hc)

theorem strong_of_masks (w : I → ℕ)
    (h : Function.Injective (weight w)) :
    Function.Injective (fun s : Finset I => ∑ i ∈ s, w i) := by
  intro s t he
  apply mask_injective
  apply h
  simpa using he

theorem weights_injective (w : I → ℕ)
    (h : Function.Injective (fun s : Finset I => ∑ i ∈ s, w i)) :
    Function.Injective w := by
  classical
  intro i j he
  have hs : ({i} : Finset I) = {j} := h (by simpa using he)
  simpa using hs

theorem realize (w : I → ℕ) (N : ℕ)
    (h : Function.Injective (fun s : Finset I => ∑ i ∈ s, w i))
    (hpos : ∀ i, 0 < w i) (hle : ∀ i, w i ≤ N) :
    ∃ A : Finset ℕ, A.card = Fintype.card I ∧ A ⊆ Finset.Icc 1 N ∧
      Function.Injective (fun (s : A.powerset) => s.val.sum id) := by
  classical
  have hw : Function.Injective w := weights_injective w h
  let A := Finset.univ.image w
  refine ⟨A, ?_, ?_, ?_⟩
  · simp [A, Finset.card_image_of_injective _ hw]
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_Icc.mpr ⟨hpos i, hle i⟩
  · intro s t hst
    have hs : ∀ a ∈ s.val, a ∈ Set.range w := by
      intro a ha
      have haA := Finset.mem_powerset.mp s.property ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haA
      exact ⟨i, rfl⟩
    have ht : ∀ a ∈ t.val, a ∈ Set.range w := by
      intro a ha
      have haA := Finset.mem_powerset.mp t.property ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp haA
      exact ⟨i, rfl⟩
    have hsum (S : Finset ℕ) (hS : ∀ a ∈ S, a ∈ Set.range w) :
        ∑ i ∈ S.preimage w hw.injOn, w i = S.sum id := by
      simpa using Finset.sum_preimage w S hw.injOn id
        (fun a ha hn => False.elim (hn (hS a ha)))
    have he : s.val.preimage w hw.injOn = t.val.preimage w hw.injOn :=
      h (by
        change (∑ i ∈ s.val.preimage w hw.injOn, w i) =
          ∑ i ∈ t.val.preimage w hw.injOn, w i
        rw [hsum s.val hs, hsum t.val ht]
        exact hst)
    apply Subtype.ext
    ext a
    constructor
    · intro ha
      obtain ⟨i, rfl⟩ := hs a ha
      have hi : i ∈ s.val.preimage w hw.injOn := Finset.mem_preimage.mpr ha
      rw [he] at hi
      exact Finset.mem_preimage.mp hi
    · intro ha
      obtain ⟨i, rfl⟩ := ht a ha
      have hi : i ∈ t.val.preimage w hw.injOn := Finset.mem_preimage.mpr ha
      rw [← he] at hi
      exact Finset.mem_preimage.mp hi

end MaskFinsetBridge
