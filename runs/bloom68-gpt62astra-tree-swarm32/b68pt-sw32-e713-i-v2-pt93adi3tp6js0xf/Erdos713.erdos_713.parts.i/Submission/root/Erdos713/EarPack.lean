import Submission.Erdos713.EarCover

/-! # Greedy allocation of mutually disjoint ears away from a fixed set -/
namespace Erdos713.BoolNet
open Finset SimpleGraph

theorem HasManyEars.exists_avoiding {V : Type*} [Fintype V] {G : SimpleGraph V}
    {x y : V} {n : ℕ} (h : HasManyEars G x y n) (S : Finset V) (hS : S.card < n) :
    ∃ p ∈ earFinset G x y, p.1 ∉ S ∧ p.2 ∉ S := by
  classical
  obtain ⟨F, hFG, hFc, hd⟩ := h
  by_contra! hh
  let f (p : V × V) := if p.1 ∈ S then p.1 else p.2
  have hfs : Set.MapsTo f F S := by
    intro p hp
    change (if p.1 ∈ S then p.1 else p.2) ∈ S
    split <;> first | assumption | exact hh p (hFG hp) (by assumption)
  have hf : (F : Set (V × V)).InjOn f := by
    intro p hp q hq hf
    by_contra ha
    have hh' := hd hp hq ha
    dsimp [EarsDisjoint] at hh'
    dsimp [f] at hf
    split_ifs at hf <;> tauto
  have := card_le_card_of_injOn f hfs hf
  omega

/-- Simultaneously assign one ear to each index, avoiding the fixed vertices `S` and
using two fresh interior vertices at every step. -/
theorem allocate_ears {I V : Type*} [Fintype I] [Fintype V] (G : SimpleGraph V)
    (x y : I → V) (S : Finset V) (n : ℕ)
    (hn : S.card + 2 * Fintype.card I ≤ n)
    (h : ∀ i, HasManyEars G (x i) (y i) n) :
    ∃ p : I → V × V, (∀ i, p i ∈ earFinset G (x i) (y i) ∧ (p i).1 ∉ S ∧ (p i).2 ∉ S) ∧
      ∀ i j, i ≠ j → EarsDisjoint (p i) (p j) := by
  classical
  let f0 (i : I) : V × V := (x i, y i)
  have go (J : Finset I) :
      ∃ p : I → V × V, (∀ i ∈ J, p i ∈ earFinset G (x i) (y i) ∧ (p i).1 ∉ S ∧ (p i).2 ∉ S) ∧
        ∀ i ∈ J, ∀ j ∈ J, i ≠ j → EarsDisjoint (p i) (p j) := by
    induction J using Finset.induction with
    | empty => exact ⟨f0, by simp⟩
    | @insert a J ha ih =>
      obtain ⟨p, hp, hd⟩ := ih
      let T := S ∪ J.image (fun i => (p i).1) ∪ J.image (fun i => (p i).2)
      have hc : T.card < n := by
        have h₀ : (insert a J).card ≤ Fintype.card I := card_le_univ _
        rw [card_insert_of_notMem ha] at h₀
        have h₁ := card_union_le (S ∪ J.image (fun i => (p i).1)) (J.image (fun i => (p i).2))
        have h₂ := card_union_le S (J.image (fun i => (p i).1))
        have h₃ := card_image_le (s:=J) (f:=fun i => (p i).1)
        have h₄ := card_image_le (s:=J) (f:=fun i => (p i).2)
        change _ < _
        dsimp only [T]
        omega
      obtain ⟨q,hq,h₁,h₂⟩ := (h a).exists_avoiding T hc
      have hST : S ⊆ T := subset_union_left.trans subset_union_left
      have d₁ (i : I) (hi : i ∈ J) : (p i).1 ∈ T :=
        mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi))
      have d₂ (i : I) (hi : i ∈ J) : (p i).2 ∈ T := mem_union_right _ (mem_image_of_mem _ hi)
      let p' := Function.update p a q
      refine ⟨p', ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact (by simpa [p'] using (show q ∈ earFinset G (x i) (y i) ∧ q.1 ∉ S ∧ q.2 ∉ S from
            ⟨hq,fun hh => h₁ (hST hh),fun hh => h₂ (hST hh)⟩))
        · have hne : i ≠ a := by rintro rfl; contradiction
          simpa [p', hne] using hp i hi
      · intro i hi j hj hne
        by_cases hia : i = a <;> by_cases hja : j = a
        · exact (hne (hia.trans hja.symm)).elim
        · subst i
          have hj' := mem_of_mem_insert_of_ne hj hja
          simp only [p',Function.update_self,Function.update_of_ne hja]
          dsimp [EarsDisjoint]
          have hx := d₁ j hj'; have hy := d₂ j hj'
          exact ⟨fun e => h₁ (e ▸ hx),fun e => h₁ (e ▸ hy),
            fun e => h₂ (e ▸ hx),fun e => h₂ (e ▸ hy)⟩
        · subst j
          have hi' := mem_of_mem_insert_of_ne hi hia
          simp only [p',Function.update_self,Function.update_of_ne hia]
          dsimp [EarsDisjoint]
          have hx := d₁ i hi'; have hy := d₂ i hi'
          exact ⟨fun e => h₁ (e ▸ hx),fun e => h₂ (e ▸ hx),
            fun e => h₁ (e ▸ hy),fun e => h₂ (e ▸ hy)⟩
        · have hi' := mem_of_mem_insert_of_ne hi hia
          have hj' := mem_of_mem_insert_of_ne hj hja
          simpa [p',hia,hja] using hd i hi' j hj' hne
  obtain ⟨p,hp,hd⟩ := go univ
  exact ⟨p, fun i => hp i (mem_univ i), fun i j => hd i (mem_univ i) j (mem_univ j)⟩
end Erdos713.BoolNet
