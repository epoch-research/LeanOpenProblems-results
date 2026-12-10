import Submission.TidyPath

/-! Color-coding by double counting: record the old colors on a path, then
paint each position with its index. This encoding proves the uniform pinning
bound without a probability space. -/

namespace E571.TidyProof
open Finset

variable {V : Type} [Fintype V] {n : ℕ}

open scoped Classical in
theorem color_paths (S : Finset (Word V n)) (hs : ∀ p ∈ S, Function.Injective p) :
    ∃ c : V → Fin (n+1), S.card ≤ (n+1)^(n+1)*(S.filter fun p ↦ ∀ i, c (p i) = i).card := by
  classical
  let colors : Finset (V → Fin (n+1)) := univ
  let J := (n+1)^(n+1)
  let rel (p : Word V n) (c : V → Fin (n+1)) := ∀ i, c (p i) = i
  have hpin (p) (hp : p ∈ S) : colors.card ≤ J*(colors.filter (rel p)).card := by
    let fix (c : V → Fin (n+1)) (v : V) := if h : ∃ i, p i = v then h.choose else c v
    have hfix (c i) : fix c (p i) = i := by
      have h : ∃ a, p a = p i := ⟨i,rfl⟩
      simpa only [fix,dif_pos h] using hs p hp h.choose_spec
    have hc : colors.card ≤ (univ ×ˢ colors.filter (rel p) : Finset ((Fin (n+1) → Fin (n+1)) × _)).card := by
      apply card_le_card_of_injOn (fun c ↦ (c ∘ p,fix c))
      · intro c _
        exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _,hfix c⟩⟩
      · intro c _ c' _ he
        funext v
        by_cases h : ∃ i, p i = v
        · obtain ⟨i,rfl⟩ := h
          exact congrFun (congrArg Prod.fst he) i
        · simpa [fix,h] using congrFun (congrArg Prod.snd he) v
    simpa [J] using hc
  obtain ⟨c,hc,hmax⟩ := exists_max_image colors (fun c ↦ (S.filter fun p ↦ rel p c).card) univ_nonempty
  refine ⟨c, Nat.le_of_mul_le_mul_left (c := colors.card) ?_ (card_pos.mpr ⟨c,hc⟩)⟩
  calc
    colors.card*S.card = S.card*colors.card := Nat.mul_comm ..
    _ ≤ ∑ p ∈ S, J*(colors.filter (rel p)).card := S.card_nsmul_le_sum _ _ hpin
    _ = J* ∑ p ∈ S, (colors.filter (rel p)).card := by rw [mul_sum]
    _ = J* ∑ c ∈ colors, (S.filter fun p ↦ rel p c).card := congrArg _
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := colors) rel)
    _ ≤ J*(colors.card*(S.filter fun p ↦ rel p c).card) := Nat.mul_le_mul_left J (colors.sum_le_card_nsmul _ _ hmax)
    _ = colors.card*(J*(S.filter fun p ↦ rel p c).card) := by ring

/-- In addition to position colors, fix an ordered pair of endpoints. -/
theorem pin_paths (S : Finset (Word V n)) (hs : ∀ p ∈ S, Function.Injective p) (hm : 0 < Fintype.card V) :
    ∃ (c : V → Fin (n+1)) (u v : V) (T : Finset (Word V n)),
      S.card ≤ (n+1)^(n+1) * (Fintype.card V * Fintype.card V) * T.card ∧
      ∀ p ∈ T, p ∈ S ∧ atPos p 0 (by omega) = u ∧ atPos p n le_rfl = v ∧ ∀ i, c (p i) = i := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp hm
  obtain ⟨c,hc⟩ := color_paths S hs
  let S' := S.filter fun p ↦ ∀ i, c (p i) = i
  let ends (p : Word V n) := (atPos p 0 (by omega), atPos p n le_rfl)
  obtain ⟨⟨u,v⟩,-,hmax⟩ := max_fiber S' univ ends univ_nonempty (fun _ _ ↦ mem_univ _)
  refine ⟨c,u,v,S'.filter (fun p ↦ ends p = (u,v)),hc.trans ?_,?_⟩
  · convert Nat.mul_le_mul_left ((n+1)^(n+1)) hmax using 1 <;> (try simp only [S',card_univ,Fintype.card_prod,Nat.mul_assoc]) <;> congr!
  · intro p hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    obtain ⟨hs',hc'⟩ := mem_filter.mp hp'
    exact ⟨hs',congrArg Prod.fst he,congrArg Prod.snd he,hc'⟩

end E571.TidyProof
