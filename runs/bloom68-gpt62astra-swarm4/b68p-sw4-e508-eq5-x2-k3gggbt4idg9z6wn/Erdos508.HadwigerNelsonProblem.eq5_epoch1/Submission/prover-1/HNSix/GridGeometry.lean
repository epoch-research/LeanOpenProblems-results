import Submission.HNSix.GridParity
import Submission.HNSix.Blocks

/-! Geometry of the closed fine grid, including relative frontiers. -/
namespace HNSix.Degree.Grid
open Set Metric Topology Blocks
open scoped Classical
noncomputable section

abbrev Domain := square 0 2000
abbrev box (n : ℕ) := gridCell 0 2000 n

def coord {n} (i : Fin (n+1)) : ℝ := i.val * (2000 / (n:ℝ))

@[simp] theorem coord_zero {n} : coord (0 : Fin (n+1)) = 0 := by simp [coord]
@[simp] theorem coord_last {n} (hn : 0 < n) : coord (Fin.last n) = 2000 := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [coord, Fin.val_last]; field_simp

theorem coord_mem {n} (hn : 0 < n) (i : Fin (n+1)) : coord i ∈ Icc 0 2000 := by
  have hw : 0 ≤ 2000 / (n:ℝ) := by positivity
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hw, ?_⟩
  rw [← coord_last hn]; apply mul_le_mul_of_nonneg_right _ hw
  exact_mod_cast Nat.le_of_lt_succ i.isLt

def point {n} (hn : 0 < n) (u : Vertex n) : Domain :=
  ⟨⟨coord u.1, coord u.2⟩, by
    simpa only [square, Complex.mem_reProdIm, Complex.zero_re, Complex.zero_im, zero_add] using
      And.intro (coord_mem hn u.1) (coord_mem hn u.2)⟩

@[simp] theorem point_re {n} (hn : 0 < n) (u : Vertex n) : (point hn u).val.re = coord u.1 := rfl
@[simp] theorem point_im {n} (hn : 0 < n) (u : Vertex n) : (point hn u).val.im = coord u.2 := rfl

theorem corner_mem {n} (hn : 0 < n) {k : Cell n} {u : Vertex n} (hu : Corner k u) : point hn u ∈ box n k := by
  have step (t : Fin n) (i : Fin (n+1)) (hi : i = t.castSucc ∨ i = t.succ) :
      coord i ∈ gridInterval 0 (2000/(n:ℝ)) t.val := by
    have hw : 0 ≤ 2000/(n:ℝ) := by positivity
    rcases hi with rfl | rfl <;> simp [coord, gridInterval, add_mul, hw]
  exact ⟨step _ _ hu.1, step _ _ hu.2⟩

theorem box_nonempty {n} (hn : 0 < n) (k : Cell n) : (box n k).Nonempty :=
  ⟨point hn (k.1.castSucc,k.2.castSucc), corner_mem hn ⟨.inl rfl,.inl rfl⟩⟩

private theorem convexRect (a b c d : ℝ) : Convex ℝ (Complex.reProdIm (Icc a b) (Icc c d)) :=
  by
  change Convex ℝ (Complex.equivRealProdLm.toLinearMap ⁻¹' (Icc a b ×ˢ Icc c d))
  exact ((convex_Icc (𝕜 := ℝ) a b).prod (convex_Icc (𝕜 := ℝ) c d)).linear_preimage _

theorem box_preconnected {n} (k : Cell n) : IsPreconnected (box n k) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [box, gridCell, image_preimage_eq_inter_range, Subtype.range_val]
  exact ((convexRect _ _ _ _).inter (convexRect _ _ _ _)).isPreconnected

/-- A connected cell meeting an interior but not contained in it meets the relative frontier. -/
theorem meets_frontier {X : Type*} [TopologicalSpace X] {C A : Set X} (hc : IsPreconnected C)
    (hi : (C ∩ interior A).Nonempty) (hn : ¬ C ⊆ interior A) : (C ∩ frontier A).Nonempty := by
  by_contra he
  apply hn (hc.subset_of_closure_inter_subset isOpen_interior hi ?_)
  intro z hz
  by_contra hz'
  exact he ⟨z, hz.2, closure_mono interior_subset hz.1, hz'⟩

/-- In a disjoint closed family, all relative frontiers belong to the exterior. -/
theorem frontier_exterior {X B : Type*} [TopologicalSpace X] {A : B → Set X}
    (hc : ∀ b, IsClosed (A b)) (hd : Pairwise fun b c => Disjoint (A b) (A c)) (b : B) :
    frontier (A b) ⊆ exterior A := by
  intro z hz hi
  obtain ⟨c,hc'⟩ := mem_iUnion.mp hi
  by_cases e : b = c
  · subst c; exact hz.2 hc'
  · exact disjoint_left.mp (hd e) ((hc b).frontier_subset hz) (interior_subset hc')

/-- Hence every fine cell is either wholly in a block interior or hits the exterior stencil. -/
theorem box_cases {n B} (hn : 0 < n) {A : B → Set Domain} (hc : ∀ b, IsClosed (A b))
    (hd : Pairwise fun b c => Disjoint (A b) (A c)) (k : Cell n) :
    (∃ b, box n k ⊆ interior (A b)) ∨ (box n k ∩ exterior A).Nonempty := by
  obtain ⟨z,hz⟩ := box_nonempty hn k
  by_cases he : z ∈ exterior A
  · exact .inr ⟨z,hz,he⟩
  obtain ⟨b,hb⟩ := mem_iUnion.mp (not_not.mp he)
  by_cases hi : box n k ⊆ interior (A b)
  · exact .inl ⟨b,hi⟩
  obtain ⟨w,hw,hw'⟩ := meets_frontier (box_preconnected k) ⟨z,hz,hb⟩ hi
  exact .inr ⟨w,hw,frontier_exterior hc hd b hw'⟩

def OnBorder {n} (u : Vertex n) : Prop :=
  u.1 = 0 ∨ u.1 = Fin.last n ∨ u.2 = 0 ∨ u.2 = Fin.last n

theorem border_zero {n} (E : Vertex n → Vertex n → Bit)
    (hz : ∀ u v, OnBorder u → OnBorder v → E u v = 0) : border (hor id E) (ver id E) = 0 := by
  have hb (i : Fin n) : hor id E i 0 = 0 := hz _ _ (.inr (.inr (.inl rfl))) (.inr (.inr (.inl rfl)))
  have ht (i : Fin n) : hor id E i (Fin.last n) = 0 := hz _ _ (.inr (.inr (.inr rfl))) (.inr (.inr (.inr rfl)))
  have hl (j : Fin n) : ver id E 0 j = 0 := hz _ _ (.inl rfl) (.inl rfl)
  have hr (j : Fin n) : ver id E (Fin.last n) j = 0 := hz _ _ (.inr (.inl rfl)) (.inr (.inl rfl))
  simp [border, hb, ht, hl, hr]

theorem coord_dist (x y : ℂ) : |x.re - y.re| ≤ dist x y ∧ |x.im - y.im| ≤ dist x y := by
  simpa only [Complex.dist_eq,Complex.sub_re,Complex.sub_im] using
    And.intro (Complex.abs_re_le_norm (x-y)) (Complex.abs_im_le_norm (x-y))

theorem border_far {n} (hn : 0 < n) {x : ℂ} {r : ℝ} (hx : x ∈ Core r) {u : Vertex n} (hu : OnBorder u) :
    r ≤ dist x (point hn u).val := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hx
  have h := coord_dist x (point hn u).val
  rcases hu with he|he|he|he <;>
    simp only [point_re,point_im, he,coord_zero,coord_last hn,sub_zero] at h <;>
    linarith [(abs_le.mp h.1).1,(abs_le.mp h.1).2,(abs_le.mp h.2).1,(abs_le.mp h.2).2]

end
end HNSix.Degree.Grid
