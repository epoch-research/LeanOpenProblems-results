import Submission.RTJoins

/-! Greedy choice of common neighbors for the nonempty joins. -/
namespace EG184.RT
open Finset

private theorem greedy {α : Type*} (S : Finset α) (rel : α → α → Prop)
    (hsym : ∀ {j k}, rel j k → rel k j) (ban : α → Finset α) (cand : α → Finset ℕ)
    (hc : ∀ j ∈ S, ∀ k ∈ S, rel j k → k ∈ ban j)
    (hr : ∀ j ∈ S, (ban j).card < (cand j).card) :
    ∃ f : α → ℕ, (∀ j ∈ S, f j ∈ cand j) ∧
      ∀ j ∈ S, ∀ k ∈ S, j ≠ k → rel j k → f j ≠ f k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert j S hj ih =>
    have inc := subset_insert j S
    obtain ⟨f,hf,hd⟩ := ih (fun a ha b hb => hc a (inc ha) b (inc hb)) (fun a ha => hr a (inc ha))
    have hsmall := hr j (mem_insert_self ..)
    have hnot : ¬ cand j ⊆ (ban j).image f := fun h => hsmall.not_ge ((card_le_card h).trans card_image_le)
    obtain ⟨y,hy,hmiss⟩ := not_subset.mp hnot
    have fresh {b} (hb : b ∈ insert j S) (h : rel j b) : y ≠ f b :=
      fun he => hmiss (he ▸ mem_image_of_mem _ (hc j (mem_insert_self ..) b hb h))
    refine ⟨fun k => if k = j then y else f k, ?_, ?_⟩
    · intro a ha; by_cases h : a = j
      · simpa [h] using hy
      · simpa [h] using hf _ ((mem_insert.mp ha).resolve_left h)
    · intro a ha b hb hab h
      by_cases h₁ : a = j
      · subst a; simpa [Ne.symm hab] using fresh hb h
      by_cases h₂ : b = j
      · subst b; simpa [h₁] using (fresh ha (hsym h)).symm
      simpa [h₁,h₂] using hd _ ((mem_insert.mp ha).resolve_left h₁) _ ((mem_insert.mp hb).resolve_left h₂) hab h

variable {P : Finset (List ℕ)} {g : ℕ → ℕ} {I : Finset ℕ} {F : Edges}
variable {T : Family P g I}
open Links

/-- Only the centers of joins on the same route or touching a common terminal
need to be different. -/
structure Centers (L : Links T F) (Y : Finset ℕ) (E : Edges) where
  point : Site P → ℕ
  common : ∀ k ∈ L.active, point k ∈ nbr Y E (L.enter k) ∩ nbr Y E (L.leave k)
  apart : ∀ j ∈ L.active, ∀ k ∈ L.active, j ≠ k →
    (j.1 = k.1 ∨ ∃ x, L.Touch j x ∧ L.Touch k x) → point j ≠ point k

private theorem plenty {t : ℕ} (ht : 16 ≤ t) : (t^25+4) + (t^25+4) + t^9 < t^40 := by
  have hpos : 0 < t := by omega
  have h₉ : t^9 ≤ t^25 := Nat.pow_le_pow_right hpos (by decide)
  have h₁ : t^1 ≤ t^25 := Nat.pow_le_pow_right hpos (by decide)
  have h₂ : t^26 ≤ t^40 := Nat.pow_le_pow_right hpos (by decide)
  have h₃ : t^25*4 ≤ t^26 := calc
    _ ≤ t^25*t := Nat.mul_le_mul_left _ (by omega)
    _ = _ := (pow_succ t 25).symm
  rw [pow_one] at h₁
  omega

theorem centers {V H : Finset ℕ} {E : Edges} {t : ℕ} {K : Clusters V H E t} {R : Reserve V K.X E K.g t}
    {T : Family P K.g K.I} (L : Links T R.F) (hX : K.X ⊆ V) (pack : PathPack R.A (ind R.A E) P)
    (ht : 16 ≤ t) : Nonempty (Centers L K.Y E) := by
  classical
  let rel (j k : Site P) := j.1 = k.1 ∨ ∃ x, L.Touch j x ∧ L.Touch k x
  let ban (j : Site P) := (L.load (L.enter j) ∪ L.load (L.leave j)) ∪ L.onPath j.1
  let cand (j : Site P) := nbr K.Y E (L.enter j) ∩ nbr K.Y E (L.leave j)
  have symm {j k : Site P} : rel j k → rel k j := by
    rintro (h | ⟨x,h,h'⟩)
    · exact .inl h.symm
    · exact .inr ⟨x,h',h⟩
  have cover (j : Site P) (_ : j ∈ L.active) (k : Site P) (hk : k ∈ L.active) (h : rel j k) : k ∈ ban j := by
    rcases h with h | ⟨x,htj,htk⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,h.symm⟩)
    · rcases htj with rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hk,htk⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hk,htk⟩))
  have room (j : Site P) (hj : j ∈ L.active) : (ban j).card < (cand j).card := by
    obtain ⟨hlen,hne⟩ := L.mem_active.mp hj
    have hleft : L.Touch j (L.enter j) := .inl rfl
    have hright : L.Touch j (L.leave j) := .inr rfl
    have lower := K.common _ (L.inX hX pack hlen hleft) _ (L.inX hX pack hlen hright) hne
      ((L.touch_lab hlen hleft).trans (L.touch_lab hlen hright).symm)
    calc (ban j).card ≤ ((L.load (L.enter j)).card + (L.load (L.leave j)).card) + (L.onPath j.1).card :=
           (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
         _ ≤ (t^25+4) + (t^25+4) + t^9 := Nat.add_le_add (Nat.add_le_add
             (L.terminal_load hX pack _) (L.terminal_load hX pack _)) ((L.path_load _).trans K.few)
         _ < t^40 := plenty ht
         _ ≤ _ := lower
  obtain ⟨f,hf,hd⟩ := greedy L.active rel @symm ban cand cover room
  exact ⟨⟨f,hf,hd⟩⟩

end EG184.RT
