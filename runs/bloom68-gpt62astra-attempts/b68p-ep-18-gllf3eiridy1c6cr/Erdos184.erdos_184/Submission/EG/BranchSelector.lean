import Submission.EG.BranchCuts

/-! # The selector after marks and after coloring

Only vertices losing at least half the selector quota can fail the lower
degree test. All vertices still pass the upper test. -/
namespace EG.Branch
open Finset

/-- Double-count the selector edges from a poor survivor to a mark. -/
theorem after_marks {Q B : Vs} {F : Ed} {m κ : ℕ} (hm : 0 < m) (hB : B ⊆ Q)
    (hf : ∀ v ∈ Q, 2*m ≤ (nbr F Q v).card ∧ (nbr F Q v).card ≤ κ*(2*m)) :
    ∃ G ⊆ Q \ B, ((Q \ B) \ G).card ≤ 2*κ*B.card ∧ ∀ v ∈ G, m ≤ (nbr F (Q \ B) v).card := by
  classical
  let A := Q \ B
  let G := A.filter fun v => m ≤ (nbr F A v).card
  let P := A \ G
  have hA : A ⊆ Q := sdiff_subset
  have hP : P ⊆ A := sdiff_subset
  have hd : Disjoint B A := disjoint_sdiff
  have hu : B ∪ A = Q := union_sdiff_of_subset hB
  have hbad (v : ℕ) (hv : v ∈ P) : m ≤ (nbr F B v).card := by
    have hl := (hf v (hA (hP hv))).1
    have h := nbr_card_split F v hd hu
    have hh : ¬m ≤ (nbr F A v).card := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hP hv,h⟩)
    omega
  refine ⟨G,filter_subset ..,?_,fun _ hv => (mem_filter.mp hv).2⟩
  apply Nat.le_of_mul_le_mul_left (c := m) _ hm
  calc
    m*P.card = ∑ _v ∈ P, m := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ P, (nbr F B v).card := sum_le_sum hbad
    _ = (cross F P B).card := (Screen.card_cross_eq_sum F (hd.mono_right hP).symm).symm
    _ = ∑ v ∈ B, (nbr F P v).card := by rw [cross_swap, Screen.card_cross_eq_sum F (hd.mono_right hP)]
    _ ≤ ∑ _v ∈ B, κ*(2*m) := sum_le_sum fun v hv =>
      (card_le_card (nbr_sub Subset.rfl (hP.trans hA) v)).trans (hf v (hB hv)).2
    _ = _ := by simp [Nat.mul_comm,Nat.mul_left_comm]

theorem nbr_inside_ground (F : Ed) {A U : Vs} (hA : A ⊆ U) {x : ℕ} (hx : x ∈ A) :
    nbr (inside F A) U x = nbr F A x := by
  ext y
  simp only [nbr,mem_filter,adj_inside,hx,true_and]
  exact ⟨fun h => ⟨h.2.2,h.2.1⟩,fun h => ⟨hA h.1,h.2,h.1⟩⟩

/-- A virtual edge pool. Crossing edges of the original graph remain intact. -/
noncomputable def own {K : Type*} (F : Ed) (c : ℕ → K) : Ed :=
  open scoped Classical in F.filter fun e => ∃ x y, e = s(x,y) ∧ c x = c y

@[simp] theorem adj_own {K : Type*} {F : Ed} {c : ℕ → K} {x y : ℕ} :
    s(x,y) ∈ own F c ↔ s(x,y) ∈ F ∧ c x = c y := by
  classical
  rw [own,mem_filter]
  apply and_congr_right; intro _
  constructor
  · rintro ⟨u,v,he,hc⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hc
    · exact hc.symm
  · intro h; exact ⟨x,y,rfl,h⟩

theorem own_degree {K : Type*} (c : ℕ → K) (F : Ed) (A : Vs) (v : ℕ) :
    Color.colorCount (nbr F A v) (c v) c = (nbr (own F c) A v).card := by
  classical
  rw [Color.colorCount,Color.hits_eq_card_filter]
  congr 1; ext x
  simp only [nbr,mem_filter,adj_own]; tauto

end EG.Branch
