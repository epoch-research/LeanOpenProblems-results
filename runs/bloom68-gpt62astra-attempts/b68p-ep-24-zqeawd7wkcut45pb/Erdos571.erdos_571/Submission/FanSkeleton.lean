import Submission.FanGreedy

/-! The alternating sides of the core, the second anchor and the right-hand fan layers. -/

namespace E571.Fan
noncomputable section
open Finset Fintype
open scoped Classical

variable {V I S W : Type} [Fintype W] {G : SimpleGraph W} {M T : ℕ}

/-- The core side at distance `b` from a terminal, with side zero the plug side. -/
def part (D : Core G M) (b : ℕ) : Finset W := if Even b then D.A else D.B

@[simp] theorem part_zero (D : Core G M) : part D 0 = D.A := by simp [part]

private theorem card_part (D : Core G M) (b : ℕ) : M ≤ (part D b).card := by
  by_cases hb : Even b
  · obtain ⟨y,hy⟩ := D.hB
    simpa only [part, if_pos hb] using (D.dB y hy).trans (card_filter_le ..)
  · obtain ⟨x,hx⟩ := D.hA
    simpa only [part, if_neg hb] using (D.dA x hx).trans (card_filter_le ..)

private theorem neighbor (D : Core G (T+1)) (b : ℕ) {x : W} (hx : x ∈ part D (b+1))
    (s : Finset W) (hs : s.card ≤ T) : ∃ y, (y ∈ part D b ∧ G.Adj x y) ∧ y ∉ s := by
  have hM : T+1 ≤ ((part D b).filter (G.Adj x ·)).card := by
    by_cases hb : Even b
    · simp [part, Nat.even_add_one, hb] at hx ⊢
      exact D.dB _ hx
    · simp [part, Nat.even_add_one, hb] at hx ⊢
      exact D.dA _ hx
  obtain ⟨y,hy,hys⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_lt (Nat.lt_of_succ_le hM))
  exact ⟨y, mem_filter.mp hy, hys⟩

/-- Add a layer of private vertices, one for each index. The old ends `r i` may coincide. -/
theorem layer [Fintype S] [Fintype I] (D : Core G (T+1)) (b : ℕ) (f : S ↪ W) (r : I → S)
    (hr : ∀ i, f (r i) ∈ part D (b+1)) (budget : card S + card I ≤ T) :
    ∃ g : S ⊕ I ↪ W, (∀ x, g (.inl x) = f x) ∧
      ∀ i, g (.inr i) ∈ part D b ∧ G.Adj (f (r i)) (g (.inr i)) :=
  addLayer f T budget _ (fun i => neighbor D b (hr i))

/-- Place the second anchor and the centers, reserving the first anchor and the *entire* wing. -/
theorem seed [Fintype V] [Fintype I] (D : Core G (T+1)) (b : ℕ) (w : W) (wing : V ↪ W)
    (hw : ∀ v, G.Adj w (wing v)) (budget : card (Bool ⊕ V) + card I ≤ T) :
    ∃ g : (Bool ⊕ V) ⊕ I ↪ W, g (.inl (.inl false)) = w ∧
      (∀ v, g (.inl (.inr v)) = wing v) ∧
      ∀ i, g (.inr i) ∈ part D b ∧ G.Adj (g (.inl (.inl true))) (g (.inr i)) := by
  classical
  let s := insert w (univ.map wing)
  have hs : s.card ≤ T := by
    have h := card_insert_le w (univ.map wing)
    simp only [card_map, card_univ] at h
    simp only [card_sum, card_bool] at budget
    dsimp only [s]; omega
  obtain ⟨u,hu,hus⟩ := exists_mem_notMem_of_card_lt_card (hs.trans_lt
    (Nat.lt_of_succ_le (card_part D (b+1))))
  have hwu : w ≠ u := fun he => hus (he ▸ mem_insert_self w _)
  let a : Bool ↪ W := ⟨fun c => bif c then u else w, by
    rintro (_ | _) (_ | _) he <;> first | rfl | exact (hwu he).elim | exact (hwu he.symm).elim⟩
  have hsep (c : Bool) (v : V) : a c ≠ wing v := by
    cases c with
    | false => exact (hw v).ne
    | true =>
      change u ≠ wing v
      exact fun he => hus (he ▸ mem_insert_of_mem (mem_map_of_mem wing (mem_univ v)))
  let f := join a wing hsep
  obtain ⟨g,hg,hI⟩ := layer D b f (fun _ : I => .inl true) (fun _ => hu) budget
  exact ⟨g, hg _, fun v => hg _, fun i => ⟨(hI i).1, hg _ ▸ (hI i).2⟩⟩

end
end E571.Fan
