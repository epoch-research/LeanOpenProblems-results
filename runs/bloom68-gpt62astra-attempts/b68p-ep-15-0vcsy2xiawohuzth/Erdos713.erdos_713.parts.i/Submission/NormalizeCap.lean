import Submission.SeqAPI

/-! # Isolating high-degree vertices on the same ground type

Deleting edges preserves a layout if its chunks are intersected with the
surviving neighbor sets. In this restriction every bad path was already bad.
-/
namespace E713.Normalize
open Finset SimpleGraph Capture
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- Restrict rather than repartition. A surviving witness that lies outside
the restricted chunk must have been outside the original chunk. -/
def restrictLayout {B G : SimpleGraph V} (L : Layout G) (sub : B ≤ G) : Layout B where
  chunk u v := L.chunk u v ∩ N B u
  sub _ _ := inter_subset_right
  self u v e := mem_inter.mpr ⟨L.self u v (sub e), memN.mpr e⟩
  same u v w h := congrArg (· ∩ N B u) (L.same u v w (mem_inter.mp h).1)
  bound u v e := (Nat.add_le_add (card_le_card inter_subset_left) (card_le_card inter_subset_left)).trans
    (L.bound u v (sub e))

lemma restrict_err {B G : SimpleGraph V} (L : Layout G) (sub : B ≤ G) :
    layoutErr (restrictLayout L sub) ≤ layoutErr L := by
  apply card_le_card
  rintro ⟨⟨u,x⟩,v⟩ h
  obtain ⟨hu,hx,w,hw,hy,out⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _,sub hu,sub hx,w,sub hw,sub hy,
    fun inside => out (mem_inter.mpr ⟨inside,memN.mpr hw⟩)⟩

/-- Keep all vertices, but only edges with both endpoint degrees at most
`5 √n` in the tested graph. -/
def cap (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (G.degree u : ℝ) ≤ 5 * Real.sqrt (Fintype.card V) ∧
    (G.degree v : ℝ) ≤ 5 * Real.sqrt (Fintype.card V)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma cap_le (G : SimpleGraph V) : cap G ≤ G := fun _ _ h => h.1

lemma cap_trim (G : SimpleGraph V) : DegTrim 5 (cap G) := by
  intro u
  by_cases small : (G.degree u : ℝ) ≤ 5 * Real.sqrt (Fintype.card V)
  · exact (Nat.cast_le.mpr (degree_le_of_le (cap_le G))).trans small
  · have empty : N (cap G) u = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hv =>
        small (memN.mp hv).2.1
    change ((N (cap G) u).card : ℝ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]; positivity

/-- Charge each lost unordered edge to a high endpoint. For `d > 5 √n`,
its charge `d √n` is at most `(d - 2 √n)²`. -/
theorem cap_loss (G : SimpleGraph V) :
    (ec G - ec (cap G)) * Real.sqrt (Fintype.card V) ≤ variance G := by
  let s := Real.sqrt (Fintype.card V)
  let A := univ.filter fun u => 5*s < (G.degree u : ℝ)
  let P := pairs G.Adj A univ
  let edge (a : V × V) := s(a.1,a.2)
  have cover : G.edgeFinset ⊆ (cap G).edgeFinset ∪ P.image edge := by
    intro a; induction a using Sym2.ind with | h u v
    intro ha
    have e := G.mem_edgeSet.mp (mem_edgeFinset.mp ha)
    by_cases hu : 5*s < (G.degree u : ℝ)
    · apply mem_union_right _; exact mem_image_of_mem edge (a := (u,v))
        (mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,mem_univ _⟩,e⟩)
    by_cases hv : 5*s < (G.degree v : ℝ)
    · apply mem_union_right _; rw [Sym2.eq_swap]
      exact mem_image_of_mem edge (a := (v,u))
        (mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv⟩,mem_univ _⟩,e.symm⟩)
    exact mem_union_left _ (mem_edgeFinset.mpr ((cap G).mem_edgeSet.mpr ⟨e,le_of_not_gt hu,le_of_not_gt hv⟩))
  have lost : ec G ≤ ec (cap G) + (P.card : ℝ) := by
    exact_mod_cast (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have rowEq (u : V) : row G.Adj univ u = N G u := by ext; simp [row]
  have count : (P.card : ℝ) = ∑ u ∈ A, (G.degree u : ℝ) := by
    simp only [P,card_pairs,rowEq,card_neighborFinset_eq_degree,Nat.cast_sum]
  have charge : (P.card : ℝ) * s ≤ variance G := by
    rw [count,sum_mul]
    unfold A; rw [sum_filter]
    apply sum_le_sum; intro u _
    split_ifs with high
    · nlinarith only [mul_nonneg (sub_nonneg.mpr high.le) (Nat.cast_nonneg (α := ℝ) (G.degree u)), sq_nonneg s]
    · exact sq_nonneg _
  exact (mul_le_mul_of_nonneg_right (by linarith only [lost] : ec G - ec (cap G) ≤ (P.card : ℝ))
    (Real.sqrt_nonneg _)).trans charge

/-- On the edge-count scale, the normalized variance pays for the entire cap. -/
theorem cap_ratio_lower (G : SimpleGraph V) (h : 0 < Fintype.card V) :
    let n := Fintype.card V
    ec G / size32 n - variance G / (n:ℝ)^2 ≤ ec (cap G) / size32 n := by
  let n : ℝ := Fintype.card V
  let s := Real.sqrt n
  have np : 0 < n := Nat.cast_pos.mpr h
  have sp : 0 < s := Real.sqrt_pos.mpr np
  have ss : s^2 = n := Real.sq_sqrt np.le
  have he : ec G / (n*s) - ec (cap G) / (n*s) ≤ variance G / n^2 := calc
    _ = (ec G - ec (cap G)) / (n*s) := (sub_div ..).symm
    _ = ((ec G - ec (cap G))*s) / (n*s*s) := (mul_div_mul_right _ _ sp.ne').symm
    _ = ((ec G - ec (cap G))*s) / n^2 := by rw [mul_assoc, ← sq, ss, sq]
    _ ≤ _ := div_le_div_of_nonneg_right (cap_loss G) (sq_nonneg _)
  change ec G / (n*s) - variance G / n^2 ≤ ec (cap G) / (n*s)
  linarith only [he]

end
end E713.Normalize
