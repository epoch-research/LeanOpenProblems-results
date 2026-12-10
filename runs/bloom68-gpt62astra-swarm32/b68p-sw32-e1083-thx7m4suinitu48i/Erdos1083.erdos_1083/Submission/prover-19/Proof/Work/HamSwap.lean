import Submission.Proof.Work.HamModel

/-!
# A mod-two recurrence for balanced frames

Split a frame at one color to sum row identities over all choices at the other
colors. In the total tilt term, exchanging a selected label with the extra
label leaves the inserted set unchanged, so the two orders cancel in `ZMod 2`.
-/

namespace HamCut

open Finset

variable {α ι : Type*} {m : ℕ}

/-- Parity of the number of choice frames whose frame normal balances every color. -/
noncomputable def frameCount [Fintype α] [Fintype ι] (A : ι → Finset α)
    (v : α → Coeff m) : ZMod 2 := by
  classical exact ∑ p : ChoiceFrame A, bit (Bl A (nsign v (labels p)))

private abbrev otherColors (A : ι → Finset α) (c : ι) (j : {i : ι // i ≠ c}) := A j.val

private theorem labels_split [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (A : ι → Finset α) (c : ι) (p : ChoiceFrame A) :
    labels p = insert (p c).val (labels (A := otherColors A c) (fun j => p j.val)) := by
  ext x
  rw [mem_labels_iff, mem_insert, mem_labels_iff]
  constructor
  · rintro ⟨i, hi⟩
    rcases eq_or_ne i c with rfl | hn
    · exact Or.inl hi.symm
    · exact Or.inr ⟨⟨i, hn⟩, hi⟩
  · rintro (h | ⟨j, h⟩)
    · exact ⟨c, h.symm⟩
    · exact ⟨j.val, h⟩

/-- Split the dependent product at `c`, keeping track of both its chosen label and
its full set of labels. This counts *frames*, even when label sets are repeated. -/
private theorem sum_frames_split {M : Type*} [AddCommMonoid M] [Fintype ι]
    [DecidableEq ι] [DecidableEq α] (A : ι → Finset α) (c : ι) (f : α → Finset α → M) :
    (∑ p : ChoiceFrame A, f (p c).val (labels p)) =
      ∑ p : ChoiceFrame (otherColors A c), ∑ z ∈ A c, f z (insert z (labels p)) := by
  let e : ChoiceFrame A ≃ A c × ChoiceFrame (otherColors A c) := Equiv.piSplitAt c _
  calc
    _ = ∑ q : A c × ChoiceFrame (otherColors A c), f q.1.val (insert q.1.val (labels q.2)) := by
      apply Fintype.sum_equiv e
      intro p
      exact congrArg (f _) (labels_split A c p)
    _ = _ := by
      rw [Fintype.sum_prod_type_right]
      exact sum_congr rfl fun p _ => sum_coe_sort (A c) (fun z => f z (insert z (labels p)))

private theorem bl_split (A : ι → Finset α) (c : ι) (s : α → ℤ) :
    Bl A s ↔ Bl (otherColors A c) s ∧ imb (A c) s = 0 := by
  constructor
  · intro h
    exact ⟨fun j => h j.val, h c⟩
  · rintro ⟨h, hc⟩ i
    rcases eq_or_ne i c with rfl | hi
    · exact hc
    · exact h ⟨i, hi⟩

private theorem frameCount_split [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (A : ι → Finset α) (v : α → Coeff m) (c : ι) :
    frameCount A v = ∑ p : ChoiceFrame (otherColors A c), ∑ z ∈ A c,
      bit (Bl (otherColors A c) (nsign v (insert z (labels p))) ∧
        imb (A c) (nsign v (insert z (labels p))) = 0) := by
  calc
    frameCount A v =
        ∑ p : ChoiceFrame (otherColors A c), ∑ z ∈ A c, bit (Bl A (nsign v (insert z (labels p)))) := by
      -- `frameCount` uses classical decidable equality to enumerate the product.
      unfold frameCount
      convert! sum_frames_split A c (fun _ S => bit (Bl A (nsign v S))) using 3
    _ = _ := by simp_rw [bl_split A c]

/-- Membership suffices: `normal_spec` applies on small sets, and `normal` is
zero by definition on oversized sets. -/
private theorem nsign_zero_of_mem (v : α → Coeff m) {S : Finset α} {x : α} (hx : x ∈ S) :
    nsign v S x = 0 := by
  by_cases hc : S.card ≤ m
  · simp [nsign, (normal_spec v hc).2 x hx, sg]
  · simp [nsign, normal, hc, dotH, sg]

private theorem frameCount_singleton_split [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (A : ι → Finset α) (v : α → Coeff m) (c : ι) (r : α) :
    frameCount (fun i => if i = c then {r} else A i) v =
      ∑ p : ChoiceFrame (otherColors A c), bit (Bl (otherColors A c) (nsign v (insert r (labels p)))) := by
  let A' (i : ι) := if i = c then {r} else A i
  have h₀ : otherColors A' c = otherColors A c := funext fun j => if_neg j.property
  have hc : A' c = {r} := if_pos rfl
  have hz (S : Finset α) : imb {r} (nsign v (insert r S)) = 0 := by
    simpa only [imb, sum_singleton] using nsign_zero_of_mem v (mem_insert_self r S)
  have hs := frameCount_split A' v c
  rw [h₀, hc] at hs
  simpa only [sum_singleton, hz, and_true] using hs

/-- Ordered pairs of distinct labels in a single color come in opposite orders. -/
private theorem sum_erase_pairs [DecidableEq α] (s : Finset α) (w : α → α → ZMod 2)
    (hw : ∀ x z, w x z = w z x) :
    ∑ x ∈ s, ∑ z ∈ s.erase x, w x z = 0 := by
  rw [sum_sigma' s (fun x => s.erase x) w]
  refine sum_involution (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
  · exact fun ⟨x, z⟩ _ => CharTwo.add_eq_zero.mpr (hw x z)
  · intro q h _ he
    exact (mem_erase.mp (mem_sigma.mp h).2).1 (congrArg Sigma.fst he)
  · intro q h
    obtain ⟨hx, hz⟩ := mem_sigma.mp h
    obtain ⟨hne, hz⟩ := mem_erase.mp hz
    exact mem_sigma.mpr ⟨hz, mem_erase.mpr ⟨hne.symm, hx⟩⟩
  · intro q _
    rfl

/-- Sum of all exchange (tilt) terms. Once the other colors are fixed, swapping
`p i` with the extra `z` changes neither the color `i` nor the set passed to `K`. -/
theorem frame_exchange_sum_eq_zero [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (A : ι → Finset α) (K : ι → Finset α → ZMod 2) :
    ∑ p : ChoiceFrame A, ∑ i, ∑ z ∈ (A i).erase (p i).val, K i (insert z (labels p)) = 0 := by
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [sum_frames_split A i (fun x S => ∑ z ∈ (A i).erase x, K i (insert z S))]
  apply sum_eq_zero
  intro p _
  exact sum_erase_pairs (A i) (fun x z => K i (insert z (insert x (labels p))))
    (fun x z => congrArg (K i) (insert_comm z x _))

/-- If every reduced frame satisfies the displayed row identity, replacing the
distinguished color by the singleton `{r}` preserves the parity of balanced
frames. The exchange kernel `K` only sees its color and the inserted label set.
No sweep, disjointness, freshness, or general-position hypothesis is needed here. -/
theorem frameCount_swap [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (A : ι → Finset α) (v : α → Coeff m) (c : ι) (r : α)
    (K : {i : ι // i ≠ c} → Finset α → ZMod 2)
    (hrow : ∀ p : ChoiceFrame (fun j : {i : ι // i ≠ c} => A j.val),
      let A₀ := fun j : {i : ι // i ≠ c} => A j.val
      let h := fun z => nsign v (insert z (labels p))
      (∑ z ∈ A c, bit (Bl A₀ (h z) ∧ imb (A c) (h z) = 0)) + bit (Bl A₀ (h r)) +
        ∑ i, ∑ z ∈ (A₀ i).erase (p i).val, K i (insert z (labels p)) = 0) :
    frameCount A v = frameCount (fun i => if i = c then {r} else A i) v := by
  have hall := sum_eq_zero (s := (univ : Finset (ChoiceFrame (otherColors A c)))) (fun p _ => hrow p)
  rw [frameCount_split A v c, frameCount_singleton_split A v c r]
  apply CharTwo.add_eq_zero.mp
  simpa only [sum_add_distrib, frame_exchange_sum_eq_zero (otherColors A c) K, add_zero] using hall

end HamCut
