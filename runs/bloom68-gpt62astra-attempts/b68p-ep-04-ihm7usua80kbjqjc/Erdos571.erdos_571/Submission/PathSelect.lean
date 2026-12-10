import Submission.Core

/-! Finite selection tools for ordered, pinned path families. -/
namespace E571.PathSelect
open Finset

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

omit [Fintype A] [Fintype B] in
open scoped Classical in
/-- Scaled pigeonhole: works without division or rounding and with an external loss factor. -/
theorem pin (s : Finset A) (t : Finset B) (f : A → B) (h : ∀ x ∈ s, f x ∈ t)
    (ht : t.Nonempty) : ∃ y ∈ t, s.card ≤ t.card * (s.filter (fun x => f x = y)).card := by
  obtain ⟨y, hy, hmax⟩ := t.exists_max_image (fun y => (s.filter (fun x => f x = y)).card) ht
  exact ⟨y, hy, (card_le_mul_card_image_of_maps_to h _ hmax).trans_eq (Nat.mul_comm ..)⟩

omit [Fintype A] [Fintype B] in
open scoped Classical in
/-- Simultaneously remove all repeated keys, paying a constant for each small fiber. -/
theorem thin_keys (s : Finset A) (f : I → A → B) (M : ℕ)
    (h : ∀ i b, (s.filter (fun x => f i x = b)).card ≤ M) (hs : s.Nonempty) :
    ∃ t ⊆ s, s.card ≤ M ^ Fintype.card I * t.card ∧ ∀ i, Set.InjOn (f i) t := by
  let fiber i b := s.filter (fun x => f i x = b)
  have hh i b : Fintype.card (fiber i b) ≤ Fintype.card (Fin M) := by rw [Fintype.card_coe, Fintype.card_fin]; exact h i b
  let enc i b : fiber i b ↪ Fin M := (Function.Embedding.nonempty_of_card_le (hh i b)).some
  let rank (x : s) (i : I) := enc i (f i x) ⟨x, mem_filter.2 ⟨x.2, rfl⟩⟩
  let u := (univ : Finset s).image rank
  have hne : (univ : Finset s).Nonempty := ⟨⟨_,hs.choose_spec⟩, mem_univ _⟩
  obtain ⟨r, -, hr⟩ := pin univ u rank (fun x _ => mem_image_of_mem _ (mem_univ x))
    (hne.image rank)
  let a : Finset (↥s) := {x ∈ univ | rank x = r}
  have hu : u.card ≤ M ^ Fintype.card I := card_le_univ u |>.trans_eq (by simp)
  refine ⟨a.map (Function.Embedding.subtype (· ∈ s)), ?_, ?_, ?_⟩
  · intro x hx; obtain ⟨y, -, rfl⟩ := mem_map.1 hx; exact y.2
  · rw [card_map]; change s.card ≤ M ^ Fintype.card I * a.card
    rw [card_univ, Fintype.card_coe] at hr
    apply hr.trans
    apply Nat.mul_le_mul hu
    apply le_of_eq
    congr 1
    ext z
    simp only [a, mem_filter, mem_univ, true_and]
  · have aux (i : I) {b c : B} (hbc : b = c) (x : fiber i b) (y : fiber i c)
        (he : enc i b x = enc i c y) : x.val = y.val := by
      subst c; exact congrArg Subtype.val ((enc i b).injective he)
    intro i x hx y hy hxy
    obtain ⟨u, h₁, rfl⟩ := mem_map.1 hx
    obtain ⟨v, h₂, rfl⟩ := mem_map.1 hy
    have he := congrFun ((mem_filter.1 h₁).2.trans (mem_filter.1 h₂).2.symm) i
    exact aux i hxy _ _ he

open scoped Classical in
/-- One labeling separates all positions on a constant fraction of injective strings. -/
theorem separate [Nonempty I] (s : Finset (I → A)) (hs : ∀ p ∈ s, Function.Injective p) :
    ∃ c : A → I, s.card ≤ Fintype.card I ^ Fintype.card I *
      (s.filter (fun p => ∀ i, c (p i) = i)).card := by
  let colors := (univ : Finset (A → I))
  let hit (p : I → A) (c : A → I) := ∀ i, c (p i) = i
  let factor := Fintype.card I ^ Fintype.card I
  have localBound (p) (hp : p ∈ s) : colors.card ≤ factor * (colors.filter (hit p)).card := by
    let fix (c : A → I) (a : A) := if a ∈ Set.range p then Function.invFun p a else c a
    have hfix c : hit p (fix c) := fun i => by simp [fix, Function.leftInverse_invFun (hs p hp) i]
    let tgt := (univ : Finset (I → I)) ×ˢ colors.filter (hit p)
    have := card_le_card_of_injOn (s := colors) (t := tgt) (fun c => (c ∘ p, fix c))
      (fun c _ => mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hfix c⟩⟩) (by
        intro c _ c' _ he; funext a; by_cases ha : a ∈ Set.range p
        · obtain ⟨i, rfl⟩ := ha; exact congrFun (congrArg Prod.fst he) i
        · simpa only [fix, if_neg ha] using congrFun (congrArg Prod.snd he) a)
    simpa [tgt, factor] using this
  obtain ⟨c, -, hmax⟩ := colors.exists_max_image (fun c => (s.filter (fun p => hit p c)).card)
    ⟨fun _ => Classical.arbitrary I, mem_univ _⟩
  refine ⟨c, ?_⟩
  have hd := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := colors) hit
  change ∑ p ∈ s, (colors.filter (hit p)).card = ∑ c ∈ colors, (s.filter (fun p => hit p c)).card at hd
  have h : s.card * colors.card ≤ factor * (s.filter (fun p => hit p c)).card * colors.card := calc
    _ = ∑ _p ∈ s, colors.card := by simp
    _ ≤ ∑ p ∈ s, factor * (colors.filter (hit p)).card := sum_le_sum localBound
    _ = factor * ∑ c ∈ colors, (s.filter (fun p => hit p c)).card := by rw [← mul_sum, hd]
    _ ≤ factor * ∑ _ ∈ colors, (s.filter (fun p => hit p c)).card := Nat.mul_le_mul_left _ (sum_le_sum hmax)
    _ = _ := by simp; ring
  exact Nat.le_of_mul_le_mul_right h (by simpa only [colors, card_univ] using (Fintype.card_pos : 0 < Fintype.card (A → I)))

end E571.PathSelect
