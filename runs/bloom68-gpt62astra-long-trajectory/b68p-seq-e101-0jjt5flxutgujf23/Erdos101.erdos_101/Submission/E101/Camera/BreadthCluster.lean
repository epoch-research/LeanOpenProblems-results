import Submission.E101.Camera.BreadthBase

/-! # Square-root color clustering on true cells

Only two outside banks are needed. One pair determines the row, and each
outside wire determines the color. No degree, genericity or product-law
assumption. -/
namespace E101.Camera.Breadth
open Process Module Submodule Finset Function
open scoped Classical
noncomputable section

/-- Quantified version of `∑ sqrt(e_T) ≤ n`. Both endpoints take values in
the same name budget; they need not take all possible pairs of values. -/
theorem cluster {I W C : Type*} (s : Finset I) (names : Finset W) (x y : I → W) (color : W → C)
    (mx : ∀ i ∈ s, x i ∈ names) (my : ∀ i ∈ s, y i ∈ names) (hc : ∀ i ∈ s, color (x i) = color (y i))
    (inj : Set.InjOn (fun i => (x i,y i)) (s : Set I)) :
    let rows c := s.filter fun i => color (x i) = c
    (∑ c ∈ names.image color, Real.sqrt ((rows c).card : ℝ)) ≤ names.card ∧
    (s.Nonempty → ∃ c ∈ names.image color, (s.card : ℝ) ≤ names.card * Real.sqrt ((rows c).card : ℝ)) := by
  let colors := names.image color
  let rows c := s.filter fun i => color (x i) = c
  let bank c := names.filter fun j => color j = c
  have h₁ c : (rows c).card ≤ (bank c).card^2 := by
    rw [sq,← card_product]
    apply card_le_card_of_injOn (fun i => (x i,y i))
    · intro i hi; obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mx i hi,he⟩,mem_filter.mpr ⟨my i hi,(hc i hi).symm.trans he⟩⟩
    · exact inj.mono (filter_subset ..)
  have h₂ c : Real.sqrt ((rows c).card:ℝ) ≤ (bank c).card := (Real.sqrt_le_iff).mpr ⟨by positivity,by exact_mod_cast h₁ c⟩
  have hbank : names.card = ∑ c ∈ colors, (bank c).card := card_eq_sum_card_fiberwise fun j hj => mem_image_of_mem _ hj
  have hrow : s.card = ∑ c ∈ colors, (rows c).card := card_eq_sum_card_fiberwise fun i hi => mem_image_of_mem _ (mx i hi)
  have hsum : ∑ c ∈ colors, Real.sqrt ((rows c).card:ℝ) ≤ names.card := by
    rw [hbank,Nat.cast_sum]; exact sum_le_sum fun c _ => h₂ c
  refine ⟨hsum,fun hon => ?_⟩
  obtain ⟨i,hi⟩ := hon
  obtain ⟨c,hm,hmax⟩ := colors.exists_max_image (fun c => Real.sqrt ((rows c).card:ℝ)) ⟨_,mem_image_of_mem _ (mx i hi)⟩
  refine ⟨c,hm,?_⟩; rw [hrow,Nat.cast_sum]
  calc _ ≤ ∑ j ∈ colors, Real.sqrt ((rows j).card:ℝ) * Real.sqrt ((rows c).card:ℝ) := by
         apply sum_le_sum; intro j hj
         simpa only [Real.mul_self_sqrt (Nat.cast_nonneg _)] using mul_le_mul_of_nonneg_left (hmax j hj) (Real.sqrt_nonneg ((rows j).card:ℝ))
       _ = _ := (sum_mul ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right hsum (Real.sqrt_nonneg _)

variable {k : Subfield ℝ} {m : ℕ} {q : Flag → V k m} {p : Cell} {S : Flat k m}

def color (S : Flat k m) (v : V k m) := S ⊔ span k {v}

theorem pencil_le {a b : Role} (he : pencil q p = span k (Set.range ![q (p,a),q (p,b)]))
    (ha : q (p,a) ∈ S) (hb : q (p,b) ∈ S) : pencil q p ≤ S := by
  rw [he]; apply span_le.mpr; rintro _ ⟨i,rfl⟩; fin_cases i <;> assumption

theorem color_contains {a b : Role} (he : pencil q p = span k (Set.range ![q (p,a),q (p,b)]))
    (ha : q (p,a) ∈ S) : pencil q p ≤ color S (q (p,b)) :=
  pencil_le he ((show S ≤ color S (q (p,b)) from le_sup_left) ha)
    ((show span k {q (p,b)} ≤ color S (q (p,b)) from le_sup_right) (subset_span (Set.mem_singleton _)))

theorem same_color {a b c : Role} (hb : pencil q p = span k (Set.range ![q (p,a),q (p,b)]))
    (hc : pencil q p = span k (Set.range ![q (p,a),q (p,c)])) (ha : q (p,a) ∈ S) : color S (q (p,b)) = color S (q (p,c)) :=
  le_antisymm (sup_le le_sup_left ((span_singleton_le_iff_mem ..).2 (color_contains hc ha (subset_span ⟨b,rfl⟩))))
    (sup_le le_sup_left ((span_singleton_le_iff_mem ..).2 (color_contains hb ha (subset_span ⟨c,rfl⟩))))

theorem color_congr {v w : V k m} (h : RayEq v w) (S : Flat k m) : color S v = color S w := by
  apply congrArg (S ⊔ ·); apply le_antisymm
  · exact (span_singleton_le_iff_mem ..).2 ((ray_mem_iff h _).2 (subset_span (Set.mem_singleton _)))
  · exact (span_singleton_le_iff_mem ..).2 ((ray_mem_iff h _).1 (subset_span (Set.mem_singleton _)))

end
end E101.Camera.Breadth
