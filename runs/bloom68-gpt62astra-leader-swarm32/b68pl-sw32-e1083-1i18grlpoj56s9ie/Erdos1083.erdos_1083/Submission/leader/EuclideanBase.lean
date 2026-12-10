import Submission.CayleyRank
import Submission.PalettePrune
import Submission.PlanarSTFinal
import Submission.SegmentEnergy
import Submission.DimensionCap

/-! # The two-dimensional Euclidean distinct-distance base case

We apply the two-regime motion-line energy estimate to segments left after
rich affine lines are pruned. The input coordinates are transported by a
real-linear isometry, so the result uses the ordinary Euclidean metric.
-/
namespace Erdos1083.EuclideanBase
noncomputable section
open Finset CayleyPlane
open scoped EuclideanGeometry

private theorem axis_mem {a c x v : ℂ} {k : ℝ} (hac : a ≠ c) (hv : v ≠ 0)
    (ha : (v*a).re=k) (hc : (v*c).re=k) (hx : (v*x).re=k) : x ∈ affineSpan ℝ ({a,c} : Set ℂ) := by
  let u := v*(c-a)
  let w := v*(x-a)
  have hru : u.re = 0 := by simp [u,mul_sub,hc,ha]
  have hrw : w.re = 0 := by simp [w,mul_sub,hx,ha]
  have hiu : u.im ≠ 0 := by
    intro e
    exact (mul_ne_zero hv <| sub_ne_zero.mpr hac.symm) (Complex.ext hru e : u = 0)
  let t := w.im/u.im
  have hwu : (t : ℂ)*u = w := by
    apply Complex.ext
    · simp [Complex.mul_re,hru,hrw]
    · simp [Complex.mul_im,t,hiu]
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t,?_⟩
  rw [AffineMap.lineMap_apply,vsub_eq_sub,vadd_eq_add,Complex.real_smul]
  apply mul_left_cancel₀ hv
  change (t:ℂ)*(v*(c-a)) = v*(x-a) at hwu
  linear_combination hwu

private theorem retained_of_kept (P : Finset ℂ) (t : ℕ) {a c : ℂ}
    (h : (a,c) ∈ P.offDiag \ RichLinePrune.discarded P t) : Retained P t a c := by
  classical
  obtain ⟨hmem, hn⟩ := mem_sdiff.mp h
  have hac := (mem_offDiag.mp hmem).2.2
  have hsize : (P.filter (· ∈ affineSpan ℝ ({a,c} : Set ℂ))).card < t := lt_of_not_ge
    (fun hle => hn (mem_filter.mpr ⟨hmem,hle⟩))
  refine ⟨hac,fun v k hv ha hc => (card_le_card ?_).trans hsize.le⟩
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,axis_mem hac hv ha hc (mem_filter.mp hx).2⟩

private abbrev B (q : ℂ) (z : ℂ × ℂ) := base (q*z.1) z.2
private abbrev V (q : ℂ) (z : ℂ × ℂ) := dir (q*z.1) z.2

private theorem one_star (P : Finset ℂ) (q : ℂ) (g : Motion) :
    (SegmentEnergy.star (P ×ˢ P) (B q) (V q) g).card ≤ P.card := by
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ h => (mem_product.mp (SegmentEnergy.mem_star.mp h).1).1
  · exact (star_source_injOn g q).mono (fun _ h => (SegmentEnergy.mem_star.mp h).2)

private theorem energy (P : Finset ℂ) (t : ℕ) :
    (P.offDiag \ RichLinePrune.discarded P t).card^2 ≤ distinctDistances P *
      (48*(4*t+1)*P.card^3 + ((Nat.log 2 P.card+1)*(Nat.log 2 (P.card^2)+1))*(80000*P.card^3)) := by
  classical
  let D := P.offDiag \ RichLinePrune.discarded P t
  have hD : D ⊆ P.offDiag := sdiff_subset
  obtain ⟨q,hqn,hq⟩ := exists_complete_frame P P
  have hn : q ≠ 0 := by intro e; simp [e] at hqn
  have henergy := SegmentEnergy.good_energy P D hD (fun z => dist z.1 z.2) (distanceSet P)
      (fun _ h => mem_image_of_mem _ (hD h)) (B q) (V q) t
      (fun u hu w hw he => by
        obtain ⟨ha,hc,hne⟩ := mem_offDiag.mp (hD hu)
        obtain ⟨hb,hd,_⟩ := mem_offDiag.mp (hD hw)
        exact (hq u.1 ha u.2 hc hne w.1 hb w.2 hd he).exists)
      (one_star P q)
      (fun z _ z' _ g g' hne h1 h2 h3 h4 => by
        have he : (q*z.1,z.2) = (q*z'.1,z'.2) := unique_common_label hne h1 h3 h2 h4
        exact Prod.ext (mul_left_cancel₀ hn <| congrArg Prod.fst he) (Prod.mk.inj he).2)
      (fun g U hu w hw hplane hsize z hz z' hz' hKept => by
        have hP := fun x (hx : x ∈ U) => (mem_product.mp (SegmentEnergy.mem_star.mp (hu hx)).1).1
        have hm := fun x (hx : x ∈ U) => (SegmentEnergy.mem_star.mp (hu hx)).2
        exact no_retained_in_plane P t hn g hw U hsize hP hm hplane z hz z' hz' (retained_of_kept P t hKept))
  apply henergy.trans <| Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)
  exact CayleyRank.low_edges P hn (4*t)

/-- Uniform planar palette bound in isometric complex coordinates. -/
theorem complex_bound {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ P : Finset ℂ, (P.card:ℝ) ≤ C*((distinctDistances P:ℝ)+1)^(1+ε) := by
  classical
  let T : ℕ := 100000000
  let K : ℕ := 48*(4*T+1)
  obtain ⟨C,hC,h⟩ := SegmentEnergy.cap_of_counts K hε
  refine ⟨C,hC,?_⟩
  intro P
  let B := RichLinePrune.discarded P T
  have hB : B ⊆ P.offDiag := filter_subset ..
  have hpart : P.card*P.card = P.card + (P.offDiag\B).card + B.card := by
    have hs := card_sdiff_add_card_eq_card hB
    rw [offDiag_card] at hs
    have hn : P.card ≤ P.card * P.card := by
      cases h : P.card with | zero => simp | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hb := PalettePrune.affine_discarded_bound PlanarST.partition2D P (t := T) (by decide)
  have hb' : (B.card : ℝ) ≤ 3000000*(P.card:ℝ)^2/100000000 + 4*P.card*((2*distinctDistances P+1 : ℕ):ℝ) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,T] using hb
  exact h P.card (distinctDistances P) (P.offDiag\B).card B.card _ (K*P.card^3)
    hpart (by omega) hb' le_rfl (energy P T)

/-- The exact Euclidean base for the simultaneous dimension induction. -/
theorem euclidean_two : DimensionCap.Euclidean 2 := by
  classical
  intro ε hε
  obtain ⟨C,hC,h⟩ := complex_bound hε
  refine ⟨C,hC,?_⟩
  intro P
  have hh := DistanceSlice.map_palette P phys 1 one_ne_zero (fun x _ y _ => by rw [one_mul]; exact phys.dist_map x y)
  have hP := h (P.image phys)
  rw [hh.1,hh.2.2] at hP
  norm_num at ⊢
  exact hP
end
end Erdos1083.EuclideanBase
