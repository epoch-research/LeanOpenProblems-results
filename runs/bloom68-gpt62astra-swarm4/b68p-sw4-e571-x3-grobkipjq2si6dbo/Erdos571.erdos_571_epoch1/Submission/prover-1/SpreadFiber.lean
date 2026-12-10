import Submission.SpreadLight
import Submission.SpreadBundle
import Submission.SpreadSelect
/-! Control occupancy of every internal vertex of every core route using both short hubs. -/
namespace Erdos571.Spread
open Heavy Template Function Finset
open scoped Classical
variable {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
private lemma glued_inj {m z : ℕ} (hz : z ≤ m) :
    Injective (fun p : Seq W m ↦ (Heavy.segment p 0 z (by omega), Heavy.segment p z (m-z) (by omega))) := by
  intro p q heq; have h₀ := congrArg Prod.fst heq; have h₁ := congrArg Prod.snd heq
  funext t; by_cases ht : t.val ≤ z
  · simpa [Heavy.segment] using congrFun h₀ (⟨t.val,by omega⟩ : Fin (z+1))
  · simpa [Heavy.segment,Nat.add_sub_of_le (show z ≤ t.val by omega)] using
      congrFun h₁ (⟨t.val-z,by omega⟩ : Fin (m-z+1))

theorem thin_interior {h B : ℕ} {light : (j : ℕ) → Finset (Seq W j)}
    (hb : ∀ {j}, 1 ≤ j → j ≤ h+1 → ∀ a b : W,
        ((light j).filter fun p ↦ p 0 = a ∧ p (Fin.last j) = b).card ≤ B)
    (S : Finset (Seq W (h+3))) {x y : W} (hS : ∀ p ∈ S, p 0 = x ∧ p (last h) = y ∧ AllLight p (h+1) light) :
    ∃ T ⊆ S, (∀ p ∈ T, ∀ q ∈ T, ∀ i : Fin h, p (mid i) = q (mid i) → p = q) ∧
      (∀ p ∈ T, ∀ q ∈ T, p (front h) = q (front h) → p (back h) = q (back h) → p = q) ∧
      S.card ≤ (B + h * B^2) * T.card := by
  classical
  let L (j : ℕ) (a b : W) := (light j).filter fun p ↦ p 0 = a ∧ p (Fin.last j) = b
  let pcore (p q : Seq W (h+3)) := q (front h) = p (front h) ∧ q (back h) = p (back h)
  let R (p q : Seq W (h+3)) := pcore p q ∨ ∃ i : Fin h, q (mid i) = p (mid i)
  have hc (p : Seq W (h+3)) : (S.filter (pcore p)).card ≤ B := by
    let trim (q : Seq W (h+3)) := Heavy.segment q 1 (h+1) (by omega)
    have htrim := card_le_card_of_injOn (s := S.filter (pcore p)) (t := L (h+1) (p (front h)) (p (back h))) trim
      (by intro q hq; obtain ⟨a,b⟩ := mem_filter.mp hq
          apply mem_filter.mpr ⟨(hS q a).2.2 1 (h+1) (by omega) (by omega) le_rfl, ?_⟩
          rcases b with ⟨b₁,b₂⟩; exact ⟨b₁,by simpa [trim,Heavy.segment,back,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using b₂⟩)
      (by intro q hq q' hq' hqq'; have a := hS q (mem_filter.mp hq).1; have b := hS q' (mem_filter.mp hq').1
          funext t; by_cases h₀ : t.val = 0
          · have ht : t=0 := Fin.ext h₀; subst t; exact a.1.trans b.1.symm
          by_cases h₁ : t.val = h+3
          · have ht : t=last h := Fin.ext h₁; subst t; exact a.2.1.trans b.2.1.symm
          have hh := congrFun hqq' (⟨t.val-1,by omega⟩ : Fin (h+2))
          simpa [trim,Heavy.segment,Nat.add_sub_of_le (show 1 ≤ t.val by omega)] using hh)
    exact htrim.trans (hb (by omega) le_rfl _ _)
  have hm (i : Fin h) (w : W) : (S.filter fun q ↦ q (mid i) = w).card ≤ B^2 := by
    let z := i.val+2
    have hz : z ≤ h+3 := by dsimp [z]; omega
    let a := L z x w
    let b := L (h+3-z) w y
    have hl : (S.filter fun q ↦ q (mid i) = w).card ≤ (a ×ˢ b).card := by
      apply card_le_card_of_injOn _ ?_ (glued_inj hz).injOn
      intro q hq; obtain ⟨hqS,hw⟩ := mem_filter.mp hq; obtain ⟨hs,he,hall⟩ := hS q hqS
      apply mem_product.mpr ⟨mem_filter.mpr ⟨hall 0 z (by omega) (by dsimp [z];omega) (by dsimp [z];omega),?_⟩,
        mem_filter.mpr ⟨hall z (h+3-z) (by omega) (by dsimp [z];omega) (by dsimp [z];omega),?_⟩⟩
      · exact ⟨hs,by simpa [Heavy.segment,mid,z] using hw⟩
      · exact ⟨by simpa [Heavy.segment,mid,z] using hw, by simpa [Heavy.segment,last,Fin.last,Nat.add_sub_of_le hz] using he⟩
    rw [card_product] at hl
    have ha : a.card ≤ B := hb (j := z) (by dsimp [z];omega) (by dsimp [z];omega) _ _
    have hb' : b.card ≤ B := hb (j := h+3-z) (by dsimp [z];omega) (by dsimp [z];omega) _ _
    exact hl.trans (by rw [pow_two]; exact Nat.mul_le_mul ha hb')
  have deg (p) (_ : p ∈ S) : (S.filter (R p)).card ≤ B + h*B^2 := by
    let U := univ.biUnion fun i : Fin h ↦ S.filter fun q ↦ q (mid i) = p (mid i)
    have hsub : S.filter (R p) ⊆ (S.filter (pcore p)) ∪ U := by
      intro q hq; obtain ⟨hq,hh⟩ := mem_filter.mp hq
      rcases hh with hr|⟨i,hi⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hq,hr⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hq,hi⟩⟩)
    have hU : U.card ≤ h*B^2 := by simpa [U] using (card_biUnion_le_card_mul univ _ _ fun i _ ↦ hm i (p (mid i)))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (hc p) hU))
  have symm : ∀ p q, R p q → R q p := by
    intro p q hh; rcases hh with ⟨a,b⟩ | ⟨i,hi⟩
    · exact Or.inl ⟨a.symm,b.symm⟩
    · exact Or.inr ⟨i,hi.symm⟩
  obtain ⟨T,hTS,hT,hd⟩ := thin_conflicts S R (B + h*B^2) (fun _ ↦ Or.inl ⟨rfl,rfl⟩) symm (by
    intro p hp; specialize deg p hp; convert deg using 1; exact congrArg card (@filter_congr_decidable _ S _ _ _))
  exact ⟨T,hTS,fun p hp q hq i eq ↦ hT p hp q hq (Or.inr ⟨i,eq.symm⟩),
    fun p hp q hq h₁ h₂ ↦ hT p hp q hq (Or.inl ⟨h₁.symm,h₂.symm⟩),hd⟩
end Erdos571.Spread
