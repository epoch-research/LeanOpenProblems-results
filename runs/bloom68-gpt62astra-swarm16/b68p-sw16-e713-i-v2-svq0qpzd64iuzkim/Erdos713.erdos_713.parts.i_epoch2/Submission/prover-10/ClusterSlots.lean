import FormalConjecturesUtil
/-! # Fresh satellites and counting the load of stores

These finite estimates transfer an occurrence in a quotient graph to prescribed
locations for the pages of the marked graph. -/
open SimpleGraph Finset
open scoped Classical
namespace Erdos713.ClusterSlots

/-- Choose distinct satellites outside the images of the masters. -/
theorem satellites {U C W : Type*} [Fintype W] [Fintype U] [Fintype C]
    (Q : SimpleGraph W) [DecidableRel Q.Adj] (a : U ↪ W) (owner : C → U)
    (hd : ∀ u, Fintype.card U + Fintype.card C ≤ Q.degree (a u)) :
    ∃ f : C ↪ W, (∀ c, Q.Adj (a (owner c)) (f c)) ∧ ∀ c u, f c ≠ a u := by
  classical
  let S (c : C) := Q.neighborFinset (a (owner c)) \ univ.image a
  have hs (c : C) : Fintype.card C ≤ #(S c) := by
    have h := card_le_card_sdiff_add_card (s:=Q.neighborFinset (a (owner c)))
      (t:=univ.image a)
    rw [card_image_of_injective _ a.injective, card_univ] at h
    have h' : Fintype.card U + Fintype.card C ≤ #(Q.neighborFinset (a (owner c))) := by
      convert! hd (owner c)
    exact Nat.le_of_add_le_add_left (le_trans h' (by simpa [S,Nat.add_comm] using h))
  obtain ⟨f, hfi, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective S).mp (by
    intro T
    rcases T.eq_empty_or_nonempty with ht|⟨c,hc⟩
    · simp [ht]
    · exact (card_le_univ _).trans <| (hs c).trans (card_le_card (subset_biUnion_of_mem S hc)))
  refine ⟨⟨f,hfi⟩, fun c ↦ ?_,fun c u he ↦ ?_⟩
  · change Q.Adj _ (f c)
    simpa only [mem_neighborFinset] using (mem_sdiff.mp (hf c)).1
  · exact (mem_sdiff.mp (hf c)).2 (mem_image.mpr ⟨u,mem_univ _,he.symm⟩)

/-- Each page is stored in one of two clusters. The first `b` pages of each
book are stored in its satellite, the rest in its logical cluster. -/
def place {C W : Type*} (s : C → ℕ) (b : ℕ) (sat root : C → W)
    (p : (c : C) × Fin (s c)) : W := if p.2.val < b then sat p.1 else root p.1

private theorem card_ltIdx (n b : ℕ) (hb : b ≤ n) :
    #{i : Fin n | i.val < b} = b := by
  refine Eq.trans ?_ (show #(univ : Finset (Fin b)) = b by simp)
  refine card_bij' (s:={i : Fin n | i.val < b}) (t:=univ)
    (fun i h ↦ (⟨i.val,(mem_filter.mp h).2⟩ : Fin b))
    (fun i _ ↦ (⟨i.val,i.isLt.trans_le hb⟩ : Fin n)) (by simp) ?_ (by simp) (by simp)
  intro i _
  simp

/-- Exact load in each cluster, with no assumption that the locations are injective. -/
theorem load_eq {C W : Type*} [Fintype C] (s : C → ℕ) (b : ℕ)
    (sat root : C → W) (hb : ∀c,b ≤ s c) (x : W) :
    #{p : (c : C) × Fin (s c) | place s b sat root p = x} =
      (∑ c, if sat c = x then b else 0) + ∑ c, if root c = x then s c - b else 0 := by
  classical
  rw [← sum_add_distrib, ← univ_sigma_univ, filter_sigma, card_sigma]
  refine sum_congr rfl fun c _ ↦ ?_
  have hlt := card_ltIdx (s c) b (hb c)
  have hnlt := card_filter_add_card_filter_not (s:=(univ : Finset (Fin (s c)))) (fun i ↦ i.val < b)
  simp only [hlt,card_univ,Fintype.card_fin,not_lt] at hnlt
  by_cases hs : sat c = x <;> by_cases hr : root c = x
  · simp only [hs,hr,↓reduceIte]
    have h : ∀i : Fin (s c), place s b sat root ⟨c,i⟩ = x := by simp [place,hs,hr]
    simp [h]; have := hb c
    omega
  · have h (i : Fin (s c)) : place s b sat root ⟨c,i⟩ = x ↔ i.val < b := by
      by_cases h : i.val < b <;> simp [place,h,hs,hr]
    simp [h,hs,hr,hlt]
  · have h (i : Fin (s c)) : place s b sat root ⟨c,i⟩ = x ↔ b ≤ i.val := by
      by_cases h : i.val < b <;> simp [place,h,hs,hr]; omega
    simp only [h,hs,hr,↓reduceIte,zero_add]
    omega
  · have h (i : Fin (s c)) : place s b sat root ⟨c,i⟩ ≠ x := by
      by_cases h : i.val < b <;> simp [place,h,hs,hr]
    simp [h,hs,hr]

end Erdos713.ClusterSlots
