import Submission.RandomBinomial

/-! # Counting independent edge labels in one cut

For disjoint sides the directed neighborhood count counts each unordered edge exactly
once. Thus a test uses independent labels on a *finset of unordered edges*, even when
other cuts or other subgraphs are tested with the very same edge coloring. -/

namespace EG.Random
noncomputable section
open Finset
open scoped BigOperators
open ElementaryBucketSampling (countTo)
variable {V : Type*} [DecidableEq V]

/-- Unordered crossing edges from `X` to `Y`. -/
def crossing (E : Edges V) (X Y : Finset V) : Edges V :=
  ((X ×ˢ Y).filter fun a => s(a.1,a.2) ∈ E).image fun a => s(a.1,a.2)

theorem countTo_eq_crossing (E : Edges V) {S X Y : Finset V} (hY : Y ⊆ S) (hXY : Disjoint X Y) :
    countTo (nb E S) X Y = sz (crossing E X Y) := by
  let D := (X ×ˢ Y).filter fun a => s(a.1,a.2) ∈ E
  have hc : (crossing E X Y).card = D.card := by
    apply card_image_of_injOn; intro a ha b hb hab
    rcases Sym2.mk_eq_mk_iff.mp hab with h | h
    · exact h
    · have haX := (mem_product.mp (mem_filter.mp ha).1).1
      have hbY := (mem_product.mp (mem_filter.mp hb).1).2
      exact False.elim (disjoint_left.mp hXY (by simpa [h] using haX : b.2 ∈ X) hbY)
  have hx (x : V) : nb E S x ∩ Y = Y.filter fun y => s(x,y) ∈ E := by
    ext y; simp only [nb, mem_inter,mem_filter]; tauto_set
  calc countTo (nb E S) X Y = ∑ x ∈ X, ∑ y ∈ Y, if s(x,y) ∈ E then (1:ℝ) else 0 := by
            unfold countTo; apply sum_congr rfl; intro x _; rw [hx]; exact natCast_card_filter _ _
       _ = ∑ a ∈ X ×ˢ Y, if s(a.1,a.2) ∈ E then (1:ℝ) else 0 := (sum_product' ..).symm
       _ = (D.card : ℝ) := sum_boole _ _
       _ = _ := (Nat.cast_inj.mpr hc).symm

/-- Taking crossing edges commutes with retaining a set of labels. -/
theorem crossing_sample {m : ℕ} (E : Edges V) (c : Finset (Fin m)) (ω : Sym2 V → Fin m) (X Y : Finset V) :
    crossing (sample E c ω) X Y = sample (crossing E X Y) c ω := by
  ext z; simp only [crossing,mem_image,mem_filter,mem_sample]
  constructor
  · rintro ⟨a,⟨ha,he,hc⟩,rfl⟩; exact ⟨⟨a,⟨ha,he⟩,rfl⟩,hc⟩
  · rintro ⟨⟨a,⟨ha,he⟩,rfl⟩,hc⟩; exact ⟨a,⟨ha,he,hc⟩,rfl⟩

variable [Fintype V] {m : ℕ} [NeZero m]

/-- Multiplicative lower tail for a predetermined subgraph and cut. -/
theorem prob_edge_count_lower (E : Edges V) {S X Y : Finset V} (hY : Y ⊆ S) (hXY : Disjoint X Y)
    (c : Finset (Fin m)) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 2) :
    let μ := density c * countTo (nb E S) X Y
    prob (fun ω => countTo (nb (sample E c ω) S) X Y ≤ (1-δ)*μ) ≤ Real.exp (-(δ^2*μ)/4) := by
  simpa only [countTo_eq_crossing _ hY hXY,crossing_sample,mean] using
    prob_lower (crossing E X Y) c h₀ h₁

/-- Multiplicative upper tail for a predetermined subgraph and cut. -/
theorem prob_edge_count_upper (E : Edges V) {S X Y : Finset V} (hY : Y ⊆ S) (hXY : Disjoint X Y)
    (c : Finset (Fin m)) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 2) :
    let μ := density c * countTo (nb E S) X Y
    prob (fun ω => (1+δ)*μ ≤ countTo (nb (sample E c ω) S) X Y) ≤ Real.exp (-(δ^2*μ)/4) := by
  simpa only [countTo_eq_crossing _ hY hXY,crossing_sample,mean] using
    prob_upper (crossing E X Y) c h₀ h₁

/-- The failure probability for one of the edge slicing tests. -/
theorem prob_edge_test (E : Edges V) {S X W : Finset V} (c : Finset (Fin m)) {t : ℝ}
    (hG : t*sz X ≤ countTo (nb E S) X (S \ (X ∪ W))) :
    prob (fun ω => countTo (nb (sample E c ω) S) X (S \ (X ∪ W)) ≤ (density c*t/2)*sz X) ≤
      Real.exp (-(density c*t)/16)^X.card := by
  have hd : Disjoint X (S \ (X ∪ W)) := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp hy).2 (mem_union_left W hx)
  have hm := mul_le_mul_of_nonneg_left hG (density_nonneg c)
  have ht := prob_edge_count_lower E (S := S) sdiff_subset hd c (δ := 1/2) (by norm_num) (by norm_num)
  apply le_trans _ (le_trans ht _)
  · apply prob_mono; intro ω hx; linarith only [hm,hx]
  · rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
    change _ ≤ sz X * (-(density c*t)/16); linarith only [hm]

end
end EG.Random
