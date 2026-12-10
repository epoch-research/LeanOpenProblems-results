import Submission.Statements

/-! # Incidence, support and cost bookkeeping for the dense case -/

namespace EG.DenseAux
open Finset

/-- Count each oriented incidence by its edge and its first endpoint. -/
private theorem ec_le_twice {S : Vert} {F : Edges} (hOn : On S F) (H : Vert) :
    ec F H S ≤ 2 * F.card := by
  classical
  calc
    ec F H S = (H.sigma fun x => nb F S x).card := (card_sigma ..).symm
    _ ≤ (F.sigma fun e => e.toFinset).card := by
      apply card_le_card_of_injOn (fun t : Σ _ : ℕ, ℕ => (⟨s(t.1,t.2), t.1⟩ : Σ _ : Sym2 ℕ, ℕ))
      · rintro ⟨x,y⟩ ht
        exact mem_sigma.mpr ⟨(mem_filter.mp (mem_sigma.mp ht).2).2,
          Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y)⟩
      · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ h
        have hx : x = x' := congrArg (fun t : Σ _ : Sym2 ℕ, ℕ => t.2) h
        subst x'
        have he : s(x,y) = s(x,y') := congrArg Sigma.fst h
        rw [Sym2.congr_right.mp he]
    _ = ∑ _e ∈ F, 2 := by
      rw [card_sigma]; exact sum_congr rfl fun e he => e.card_toFinset_of_not_isDiag (hOn e he).1
    _ = _ := by simp [Nat.mul_comm]

/-- Filtering at the integer cap is equivalent to exceeding the real power.
Thus dividing the incidence budget by `n^0.96` loses no rounding factor. -/
theorem high_vertices {S : Vert} {F : Edges} {n : ℕ} (hn : 0 < n) (hOn : On S F)
    (hF : (F.card : ℝ) ≤ (n : ℝ) ^ (1.95 : ℝ)) :
    ∃ H ⊆ S, (H.card : ℝ) ≤ 2 * (n : ℝ) ^ (0.99 : ℝ) ∧
      ∀ x ∈ S \ H, (nb F S x).card ≤ ⌊(n : ℝ) ^ (0.96 : ℝ)⌋₊ := by
  let d := (n : ℝ) ^ (0.96 : ℝ)
  let H := S.filter fun x => ⌊d⌋₊ < (nb F S x).card
  have hd (x : ℕ) (hx : x ∈ H) : d ≤ ((nb F S x).card : ℝ) :=
    (Nat.lt_of_floor_lt (mem_filter.mp hx).2).le
  refine ⟨H, filter_subset .., ?_, ?_⟩
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hn' (0.96 : ℝ))).mp
    calc
      (H.card : ℝ) * d ≤ (ec F H S : ℝ) := by
        simpa only [ec, Nat.cast_sum, sum_const, nsmul_eq_mul] using sum_le_sum hd
      _ ≤ 2 * (F.card : ℝ) := by exact_mod_cast ec_le_twice hOn H
      _ ≤ 2 * (n : ℝ) ^ (1.95 : ℝ) := mul_le_mul_of_nonneg_left hF (by norm_num)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hn']; norm_num
  · intro x hx
    exact le_of_not_gt fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)

/-- Every nonexceptional vertex is charged in the subtracted sum in `BulkLemma`. -/
theorem quotient_order_le {S W H : Vert} {P : Finset Vert} (hHS : H ⊆ S)
    (hcover : P.biUnion id = S)
    (hW : W.card + (∑ A ∈ P, (A \ H).card) ≤ S.card + P.card) : W.card ≤ H.card + P.card := by
  have hsub : S \ H ⊆ P.biUnion (fun A => A \ H) := by
    intro x hx
    obtain ⟨hxS, hxH⟩ := mem_sdiff.mp hx
    rw [← hcover] at hxS
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hxS
    exact mem_biUnion.mpr ⟨A, hA, mem_sdiff.mpr ⟨hxA, hxH⟩⟩
  have low := (card_le_card hsub).trans card_biUnion_le
  have mass := card_sdiff_add_card_eq_card hHS
  omega

/-- The three cost estimates apply to disjoint pieces covering the original edges. -/
theorem cost_split {E F J U : Edges} (hJ : J ⊆ E) (hF : F ⊆ E \ J) (hU : U ⊆ J) :
    cost E ≤ cost ((E \ J) \ F) + cost (F ∪ U) + cost (J \ U) := by
  let R := (E \ J) \ F
  have dj : Disjoint (E \ J) J := sdiff_disjoint
  have d₁ : Disjoint R (F ∪ U) := Finset.disjoint_union_right.mpr
    ⟨sdiff_disjoint, dj.mono sdiff_subset hU⟩
  have d₂ : Disjoint (R ∪ (F ∪ U)) (J \ U) := Finset.disjoint_union_left.mpr
    ⟨dj.mono sdiff_subset sdiff_subset, Finset.disjoint_union_left.mpr ⟨dj.mono hF sdiff_subset, sdiff_disjoint.symm⟩⟩
  have cover : (R ∪ (F ∪ U)) ∪ (J \ U) = E := by
    dsimp only [R]; rw [← Finset.union_assoc, sdiff_union_of_subset hF, Finset.union_assoc,
      union_sdiff_of_subset hU, sdiff_union_of_subset hJ]
  calc
    cost E = cost ((R ∪ (F ∪ U)) ∪ (J \ U)) := congrArg cost cover.symm
    _ ≤ cost (R ∪ (F ∪ U)) + cost (J \ U) := cost_union_le d₂
    _ ≤ _ := Nat.add_le_add_right (cost_union_le d₁) _

end EG.DenseAux
