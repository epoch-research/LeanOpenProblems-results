import Submission.RtExpansion

/-! Predecessor lists fixed *before* the vertices are colored. Stage zero consists
of the neighbors of the root: a non-main-colored vertex in this stage can close
its walk in one step. -/
namespace EG.CC
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def row (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

def entrants (t : ℝ) (S : Finset V) : Finset V :=
  (univ \ S).filter fun v => t ≤ ((row G S v).card : ℝ)

def stage (t : ℝ) (r : V) : ℕ → Finset V
  | 0 => G.neighborFinset r
  | n+1 => stage t r n ∪ entrants G t (stage t r n)

omit [Fintype V] in
private theorem rows (X Y : Finset V) :
    PacketCut.links G X Y = ∑ v ∈ X, ((row G Y v).card : ℝ) := by
  simp only [row, PacketCut.links, interedges_def, natCast_card_filter, sum_product]

omit [Fintype V] in
private theorem commute (X Y : Finset V) : PacketCut.links G X Y = PacketCut.links G Y X := by
  have := G.symm
  unfold PacketCut.links
  exact_mod_cast Rel.card_interedges_comm (r := G.Adj) X Y

/-- Either finish in this step, or gain at least `t` vertices. -/
private theorem growth {s t : ℝ} (hex : Expands G s) (hb : 2 ≤ Fintype.card V)
    (hs : 0 < s) (ht : 0 ≤ t) (hst : 2*t ≤ s) (hbt : 4*(Fintype.card V : ℝ)*t ≤ s^2)
    (S : Finset V) (hS : s ≤ S.card) :
    S ∪ entrants G t S = univ ∨ t ≤ (entrants G t S).card := by
  classical
  let C := (univ : Finset V) \ S
  let E := entrants G t S
  let b : ℝ := Fintype.card V
  have memE (v : V) : v ∈ E ↔ v ∈ C ∧ t ≤ ((row G S v).card : ℝ) := mem_filter
  have hc : C.card + S.card = Fintype.card V := by
    dsimp [C]; rw [card_sdiff_of_subset (subset_univ _), card_univ]; have := card_le_univ S; omega
  by_cases small : (C.card : ℝ) < s/2
  · left
    apply eq_univ_of_forall
    intro v
    by_cases hv : v ∈ S
    · exact mem_union_left _ hv
    apply mem_union_right _ ((memE v).mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hv⟩, ?_⟩)
    have sub : G.neighborFinset v ⊆ row G S v ∪ C := by
      intro w hw
      by_cases hz : w ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,(G.mem_neighborFinset _ _).mp hw⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hz⟩)
    have bound : (G.degree v : ℝ) ≤ (row G S v).card + (C.card : ℝ) := by
      exact_mod_cast (G.card_neighborFinset_eq_degree v ▸ (card_le_card sub).trans (card_union_le _ _) :
        G.degree v ≤ (row G S v).card + C.card)
    linarith only [bound, Rt.degree_of_expands hex hb v, small, hst]
  · right
    have lower : s^2/2 ≤ PacketCut.links G C S := by
      by_cases half : 2*S.card ≤ Fintype.card V
      · have ne : S.Nonempty := card_pos.mp (by exact_mod_cast hs.trans_le hS)
        rw [commute]
        exact (by nlinarith only [mul_le_mul_of_nonneg_left hS hs.le, sq_nonneg s] :
          s^2/2 ≤ s*S.card).trans (hex S ne half)
      · have small' := le_of_not_gt small
        have ne : C.Nonempty := card_pos.mp (by exact_mod_cast (half_pos hs).trans_le small')
        have hcompl : univ \ C = S := by ext; simp [C]
        have h := hex C ne (by omega)
        rw [hcompl] at h
        exact (by nlinarith only [mul_le_mul_of_nonneg_left small' hs.le] : s^2/2 ≤ s*C.card).trans h
    have eC : E ⊆ C := filter_subset _ _
    have upper : PacketCut.links G C S ≤ (E.card : ℝ)*b + b*t := calc
      _ = ∑ v ∈ C, ((row G S v).card : ℝ) := rows G C S
      _ ≤ ∑ v ∈ C, ((if v ∈ E then b else 0) + t) := by
        apply sum_le_sum
        intro v hv
        by_cases he : v ∈ E
        · rw [if_pos he]; exact (by dsimp [b]; exact_mod_cast card_le_univ (row G S v) : _ ≤ b).trans
            (le_add_of_nonneg_right ht)
        · rw [if_neg he, zero_add]; exact (lt_of_not_ge fun h => he ((memE v).mpr ⟨hv,h⟩)).le
      _ = (E.card : ℝ)*b + C.card*t := by
        rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr eC]; simp
      _ ≤ _ := by gcongr; dsimp [b]; exact_mod_cast card_le_univ C
    have bp : 0 < b := by dsimp [b]; exact_mod_cast (by omega : 0 < Fintype.card V)
    change t ≤ (E.card : ℝ)
    apply le_of_mul_le_mul_right _ bp
    change 4*b*t ≤ _ at hbt
    linarith only [lower,upper,hbt]

/-- Uncolored descent data; only `b²` root/vertex lists are needed. At rank zero
we store the full vertex neighborhood as a harmless default list. -/
structure Layers (G : SimpleGraph V) (t : ℝ) (L : ℕ) where
  rank : V → V → ℕ
  pred : V → V → Finset V
  bounded : ∀ r v, rank r v ≤ L
  last : ∀ r v, rank r v = 0 → G.Adj v r
  large : ∀ r v, t ≤ ((pred r v).card : ℝ)
  down : ∀ r v, rank r v ≠ 0 → ∀ w ∈ pred r v, G.Adj v w ∧ rank r w < rank r v

theorem buildLayers {s t : ℝ} {L : ℕ} (hex : Expands G s) (hb : 2 ≤ Fintype.card V)
    (hs : 0 < s) (ht : 0 ≤ t) (hst : 2*t ≤ s) (hbt : 4*(Fintype.card V : ℝ)*t ≤ s^2)
    (hL : (Fintype.card V : ℝ) ≤ L*t) : Nonempty (Layers G t L) := by
  classical
  have nb (r : V) : s ≤ ((G.neighborFinset r).card : ℝ) := by
    rw [card_neighborFinset_eq_degree]; exact Rt.degree_of_expands hex hb r
  have mono (r : V) : Monotone (stage G t r) := monotone_nat_of_le_succ fun _ => subset_union_left
  have all (r : V) : stage G t r L = univ := by
    have prog (j : ℕ) : stage G t r j = univ ∨ (j : ℝ)*t ≤ (stage G t r j).card := by
      induction j with
      | zero => right; simp
      | succ j ih =>
        rcases ih with done | prev
        · left; simp [stage, done]
        rcases growth G hex hb hs ht hst hbt (stage G t r j)
          ((nb r).trans (by exact_mod_cast card_le_card (mono r (Nat.zero_le j)))) with done | gain
        · exact Or.inl done
        right
        have hd : Disjoint (stage G t r j) (entrants G t (stage G t r j)) :=
          disjoint_left.mpr fun _ hv he => (mem_sdiff.mp (mem_filter.mp he).1).2 hv
        rw [stage, card_union_of_disjoint hd]
        push_cast
        linarith only [prev,gain]
    rcases prog L with h | h
    · exact h
    · apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_univ]; exact_mod_cast hL.trans h
  have ex (r v : V) : ∃ j, v ∈ stage G t r j := ⟨L, all r ▸ mem_univ v⟩
  let rank (r v : V) := Nat.find (ex r v)
  have entry (r v : V) : v ∈ stage G t r (rank r v) := Nat.find_spec (ex r v)
  have minrank (r v : V) {j : ℕ} (h : v ∈ stage G t r j) : rank r v ≤ j := Nat.find_min' _ h
  let pred (r v : V) := if rank r v = 0 then G.neighborFinset v else row G (stage G t r (rank r v - 1)) v
  have newMem (r v : V) (h : rank r v ≠ 0) : v ∈ entrants G t (stage G t r (rank r v - 1)) := by
    have hj : rank r v - 1 + 1 = rank r v := by omega
    have hin := entry r v
    rw [← hj, stage] at hin
    exact (mem_union.mp hin).resolve_left fun old => by have := minrank r v old; omega
  refine ⟨⟨rank,pred,fun r v => minrank r v (all r ▸ mem_univ _), ?_, ?_, ?_⟩⟩
  · intro r v h
    have hin := entry r v
    rw [h] at hin
    exact ((G.mem_neighborFinset r v).mp hin).symm
  · intro r v
    dsimp only [pred]
    split_ifs with h
    · linarith only [nb v, ht, hst]
    · exact (mem_filter.mp (newMem r v h)).2
  · intro r v h w hw
    rw [show pred r v = _ from if_neg h] at hw
    obtain ⟨old,adj⟩ := mem_filter.mp hw
    exact ⟨adj, by have := minrank r w old; omega⟩

end
end EG.CC
