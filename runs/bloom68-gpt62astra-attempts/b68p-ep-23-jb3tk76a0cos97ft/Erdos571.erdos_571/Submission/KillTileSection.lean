import Submission.Erdos571PendantSection

/-! Choosing slices at two prepared guards requires density of the **joint**
relation, not a product of its two projections. All denominators and the
oversized first power below are independent of the host and the amplitude. -/
namespace E571.KillTile
open Finset
noncomputable section

def headCost (C K : ℕ) := 2*(C+1)*(K+1)
def oversize (C K t : ℕ) := 2*(K+1)*(t+1)*headCost C K
def tailCost (C K t : ℕ) := headCost C K * (2*(oversize C K t).choose t)

lemma headCost_pos (C K : ℕ) : 0 < headCost C K := by unfold headCost; positivity
lemma le_oversize (C K t : ℕ) : t ≤ oversize C K t := by
  have := headCost_pos C K
  unfold oversize; calc
    t ≤ (t+1)*1 := by omega
    _ ≤ _ := by gcongr <;> nlinarith

/-- Linearly many first entries have linearly large sections. -/
theorem large_heads {V : Type*} [DecidableEq V] {d C K : ℕ} (A B : Finset V) (D : Finset (V × V))
    (inside : D ⊆ A ×ˢ B) (ha : #A ≤ K*d) (hb : #B ≤ K*d) (hd : 0 < d)
    (dense : d^2 ≤ C*#D) :
    ∃ s Y, Y ⊆ A ∧ d ≤ headCost C K * #Y ∧ d ≤ headCost C K * s ∧
      ∀ x ∈ Y, s ≤ (B.bipartiteAbove (fun x y => (x,y) ∈ D) x).card := by
  classical
  let c := headCost C K
  let s := d/c+1
  let N x := B.bipartiteAbove (fun x y => (x,y) ∈ D) x
  let Y := A.filter fun x => s ≤ #(N x)
  have hD : #D ≤ ∑ x ∈ A, #(N x) := calc
    #D ≤ #(A.biUnion fun x => (N x).image (Prod.mk x)) := by
      apply card_le_card; rintro ⟨x,y⟩ hp
      obtain ⟨hx,hy⟩ := mem_product.mp (inside hp)
      exact mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ ((mem_bipartiteAbove _).mpr ⟨hy,hp⟩)⟩
    _ ≤ _ := (card_biUnion_le).trans (sum_le_sum fun x _ => card_image_le)
  have count : #D ≤ #A * (d/c) + #Y*(K*d) := hD.trans <| calc
    _ ≤ ∑ x ∈ A, (d/c + if s ≤ #(N x) then K*d else 0) := by
      apply sum_le_sum; intro x _; have hh : #(N x) ≤ K*d := (card_le_card (filter_subset ..)).trans hb
      split_ifs with hx
      · exact hh.trans (Nat.le_add_left ..)
      · dsimp only [s] at hx; omega
    _ = _ := by simp [sum_add_distrib, ← sum_filter, Y]
  have loss : (2*C)*(#A*(d/c)) ≤ d*d := calc
    _ ≤ (2*C)*((K*d)*(d/c)) := by gcongr
    _ = d*((2*C*K)*(d/c)) := by ring
    _ ≤ d*(c*(d/c)) := by gcongr; dsimp [c,headCost]; gcongr <;> omega
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa [Nat.mul_comm] using Nat.div_mul_le_self d c)
  have remn : d^2 ≤ (2*C)*(#Y*(K*d)) := by
    have h₁ := Nat.mul_le_mul_left (2*C) count
    rw [Nat.mul_add,Nat.mul_assoc 2 C (#D)] at h₁
    rw [pow_two] at dense ⊢; omega
  refine ⟨s,Y,filter_subset ..,Nat.le_of_mul_le_mul_right (c := d) ?_ hd,
    (Nat.lt_mul_div_succ d (headCost_pos C K)).le,fun x hx => (mem_filter.mp hx).2⟩
  calc
    d*d = d^2 := (pow_two d).symm
    _ ≤ _ := remn
    _ = (2*C*K)*#Y*d := by ring
    _ ≤ _ := by dsimp [headCost]; gcongr <;> omega

/-- The oversized first satellite may have chosen its centres arbitrarily
in the good rows. Select a single `t`-subset and a common linear section. -/
theorem select_heads {V : Type*} [DecidableEq V] {C K t d s : ℕ} (B : Finset V) (D : Finset (V × V))
    (cent : Fin (oversize C K t) → V) (hb : #B ≤ K*d) (hs : d ≤ headCost C K*s)
    (row : ∀ i, s ≤ (B.bipartiteAbove (fun x y => (x,y) ∈ D) (cent i)).card) :
    ∃ (e : Fin t ↪ Fin (oversize C K t)) (Z : Finset V), Z ⊆ B ∧ d ≤ tailCost C K t * #Z ∧
      ∀ i y, y ∈ Z → (cent (e i),y) ∈ D := by
  classical
  let q := oversize C K t
  let X : Finset (Fin q) := univ
  have hX : #X = q := by simp [X]
  have hq : 0 < q := by dsimp [q,oversize]; have := headCost_pos C K; positivity
  have scale : 2*(#B*t) ≤ q*s := calc
    _ ≤ 2*((K*d)*t) := by gcongr
    _ ≤ 2*(((K+1)*(headCost C K*s))*(t+1)) := by gcongr <;> omega
    _ = _ := by dsimp [q,oversize]; ring
  let R (i : Fin q) (y : V) := (cent i,y) ∈ D
  obtain ⟨U,hU,hu⟩ := Erdos571Pendant.common_section X B R t s
    (card_pos.mp (hX.symm ▸ hq)) (hX.symm ▸ le_oversize C K t) (fun i _ => row i) (hX.symm ▸ scale)
  let Z := B.filter fun y => U ⊆ X.bipartiteBelow R y
  obtain ⟨e⟩ : Nonempty (Fin t ↪ ↥U) := Function.Embedding.nonempty_iff_card_le.mpr (by
    rw [Fintype.card_fin,Fintype.card_coe,(mem_powersetCard.mp hU).2])
  refine ⟨e.trans (Function.Embedding.subtype _),Z,filter_subset ..,?_,?_⟩
  · rw [hX] at hu; exact hs.trans (by simpa [tailCost,Z,q,Nat.mul_assoc] using Nat.mul_le_mul_left (headCost C K) hu)
  · intro i y hy; exact ((mem_bipartiteBelow R).mp ((mem_filter.mp hy).2 (e i).property)).2

end
end E571.KillTile
