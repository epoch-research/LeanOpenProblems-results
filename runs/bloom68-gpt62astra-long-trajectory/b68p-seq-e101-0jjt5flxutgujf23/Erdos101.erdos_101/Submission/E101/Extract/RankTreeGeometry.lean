import Submission.E101.Extract.RankTreeSelect
import Submission.E101.Geometry.RankLocal

/-! # The two bills for the physical images of one partition

The embedding uses exactly `Chart.box` (so it undoes the board-address
offset). Overlap of *open* real-rank interiors would imply overlap of the
half-open board cells at the coordinatewise maximum of the lower corners.
This is the separation needed by RankArea even when physical curves tie.
-/
namespace E101.RankTree
noncomputable section
open Finset RankBill RankLocal MeasureTheory

def box (G : Chart) (S : Node) : RankRect := G.box S.rect (Nat.le_add_right ..) (Nat.le_add_right ..)

def diam (G : Chart) (S : Node) := Metric.diam (G.A.rankImage G.B G.ab (box G S))

def time (G : Chart) (p : Addr) := (G.point p).1

theorem time_order (G : Chart) : TimeOrder (time G) := fun _ _ hx hy => G.time_mono hx hy

theorem diam_osc (G : Chart) (S : Node) : OscBound (time G) S (diam G S) := by
  intro p hp z hz
  have mem (u) (hu : u ∈ S.rect.vertices) : G.point u ∈ G.A.rankImage G.B G.ab (box G S) :=
    Set.mem_image_of_mem _ (G.mem_box.mpr hu)
  have dist := Metric.dist_le_diam_of_mem (G.A.isCompact_rankImage G.B G.ab (box G S)).isBounded (mem z hz) (mem p hp)
  rw [Prod.dist_eq] at dist
  exact (le_abs_self _).trans ((le_max_left ..).trans dist)

theorem box_subset (G : Chart) {S Q : Node} (h : S.cells ⊆ Q.cells) : (box G S).carrier ⊆ (box G Q).carrier := by
  have H := Node.fits_of_cells h
  intro r hr
  exact ⟨⟨(sub_le_sub_right (Nat.cast_le.mpr H.xl) _).trans hr.1.1,hr.1.2.trans (sub_le_sub_right (Nat.cast_le.mpr H.xh) _)⟩,
    ⟨(sub_le_sub_right (Nat.cast_le.mpr H.yl) _).trans hr.2.1,hr.2.2.trans (sub_le_sub_right (Nat.cast_le.mpr H.yh) _)⟩⟩

theorem box_disjoint (G : Chart) {S T : Node} (h : Disjoint S.cells T.cells) :
    Disjoint (interior (box G S).carrier) (interior (box G T).carrier) := by
  rw [RankRect.interior_carrier,RankRect.interior_carrier,Set.disjoint_left]
  intro r hs ht
  have cross {A B : Node} (ha : r ∈ Set.Ioo (box G A).xLo (box G A).xHi ×ˢ Set.Ioo (box G A).yLo (box G A).yHi)
      (hb : r ∈ Set.Ioo (box G B).xLo (box G B).xHi ×ˢ Set.Ioo (box G B).yLo (box G B).yHi) :
      A.x < B.x+B.side ∧ A.y < B.y+B.side := by
    have a := ha.1.1.trans hb.1.2
    have b := ha.2.1.trans hb.2.2
    simpa only [box,Chart.box,Node.rect,Rect.square,sub_lt_sub_iff_right,Nat.cast_lt] using And.intro a b
  obtain ⟨x₁,y₁⟩ := cross hs ht
  obtain ⟨x₂,y₂⟩ := cross ht hs
  have := S.side_pos; have := T.side_pos
  refine disjoint_left.mp h (show (max S.x T.x,max S.y T.y) ∈ S.cells from ?_) ?_ <;>
    simp only [Rect.mem_cells,Node.rect,Rect.square] <;> omega

/-- Local geometric output, retaining two actual occupied addresses. `f` is
area per squared diameter and `c` is time per diameter. -/
structure Exposed (G : Chart) (sites : Finset Addr) (c f : ℝ) (S : Node) : Prop where
  fat : f * (diam G S)^2 ≤ volume.real (G.A.rankImage G.B G.ab (box G S))
  pair : ∃ g, S.side = 4*g ∧ ∃ p ∈ sites, ∃ z ∈ sites,
    p ∈ (central S g).cells ∧ z ∈ (central S g).cells ∧ time G p < time G z ∧
      c * diam G S ≤ time G z - time G p

theorem Exposed.diam_pos {G sites c f S} (E : Exposed G sites c f S) : 0 < diam G S := by
  obtain ⟨g,hg,p,_,z,_,hp,hz,ht,_⟩ := E.pair
  have fits : Fits (central S g) S.rect := by
    constructor <;> dsimp [central,Node.rect,Rect.square] <;> omega
  exact (sub_pos.mpr ht).trans_le (diam_osc G S _ (S.rect.cells_subset_vertices (fits.cells hp)) _
    (S.rect.cells_subset_vertices (fits.cells hz)))

/-- The area and L-path bills on the **same physical diameters**. The local
hypotheses concern single squares only (no sum or packing estimate). -/
theorem physical_bills {G : Chart} {sites : Finset Addr} {c f : ℝ} (hf : 0 < f)
    {Q : Node} {F : Finset Node} (part : Partition F Q) (root : Exposed G sites c f Q)
    (leaf : ∀ S ∈ F, Exposed G sites c f S) : Bills Q F (diam G) (diam G Q) (c/8) (4/f) := by
  constructor
  · have harea := G.A.sum_area_rankImage_le G.B G.ab F (box G)
      (fun i hi j hj ne => box_disjoint G (part.disjoint hi hj ne)) (box G Q)
      (fun _ hs => box_subset G (part.subset hs))
    have pay := (sum_le_sum (fun S hs => (leaf S hs).fat)).trans (harea.trans (G.A.area_rankImage_le_sq_diam G.B G.ab _))
    rw [← mul_sum] at pay
    rw [div_mul_eq_mul_div,le_div_iff₀ hf]
    change f * _ ≤ (2 * diam G Q)^2 at pay; linarith only [pay]
  · obtain ⟨g,hg,p,_,z,_,hp,hz,_,gap⟩ := root.pair
    have bill := path_cost (time_order G) hg ((central Q g).cells_subset_vertices hp)
      ((central Q g).cells_subset_vertices hz) part (fun S _ => diam_osc G S)
    linarith only [bill,mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg Q.side (α := ℝ))]

end
end E101.RankTree
