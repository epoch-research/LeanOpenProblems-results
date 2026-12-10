import Submission.Proof.BlaschkeMap
import Submission.Proof.DegreeCount
import Submission.Proof.Patterns

/-! # Lifting and restoring a whole labeled table

Even the unused columns can be assigned genuine distinct pin positions near
the base unit circle, while keeping every single incidence and nonincidence.
The two scalar entries at a column then give the same cubic reading exactly
on its prescribed rows. The scale is chosen *after* the discrete table.
-/

open scoped EuclideanGeometry
namespace Audit104.PhaseMatching
open Finset Patterns PairRoots
open scoped Classical
noncomputable section

/-- A neighborhood of the rigid-cube limit in which a whole labeled table is
read out. The pairs are disjoint, each sum stays near the unit circle, and no
parameter is zero. `/2` just matches the diameter convention of `Patterns`. -/
def FitsAt {n m : ℕ} (T : Template n m) (δ : ℝ) : Prop :=
  ∃ (M : Matching n) (t : Fin m ↪ ℂ),
    (∀ j, t j ≠ 0 ∧ ‖t j‖ < 1 ∧ ‖t j‖ < δ/2) ∧
    (∀ i, |‖M.pin i‖-1| < δ) ∧ ∀ j, M.hits (t j) = T.val j

/-- If a column is unused it might be anywhere in the supplied realization.
Replace those pins by distinct fillers of norm between `1+2r` and `1+3r`,
well away from the incident columns but still close to unit norm. -/
private theorem bounded_frame {n m : ℕ} {T : Template n m} {r : ℝ} (hr : 0 < r)
    (hrT : T.Realizable (2*r)) : ∃ (f : Fin n ↪ ℂ) (g : Fin m ↪ ℂ),
    (∀ j, ‖g j‖ < r) ∧ (∀ i, 1-r < ‖f i‖ ∧ ‖f i‖ ≤ 1+3*r) ∧
    ∀ j i, i ∈ T.val j ↔ dist (f i) (g j) = 1 := by
  obtain ⟨p,z,hE,hz⟩ := hrT
  let p' := p.trans coords.toEquiv.toEmbedding
  let g := z.trans coords.toEquiv.toEmbedding
  have hnear (j) : ‖g j‖ < r := by
    have hh := Metric.mem_ball.mp (hz j)
    change ‖coords (z j)‖ < r
    rw [coords.norm_map]
    rw [dist_zero_right] at hh
    linarith
  have htest (j i) : i ∈ T.val j ↔ dist (p' i) (g j) = 1 := by
    rw [hE]; change dist (z j) (p i) = 1 ↔ dist (coords (p i)) (coords (z j)) = 1
    rw [coords.dist_map,dist_comm]
  let used (i : Fin n) := ∃ j, i ∈ T.val j
  have hone {i} (hi : used i) : 1-r < ‖p' i‖ ∧ ‖p' i‖ < 1+r := by
    obtain ⟨j,hj⟩ := hi
    have hd := (htest j i).mp hj
    have hlo := dist_triangle (p' i) 0 (g j)
    have hhi := dist_triangle (p' i) (g j) 0
    rw [hd,dist_zero_right,dist_zero_left] at hlo
    rw [hd,dist_zero_right,dist_zero_right] at hhi
    constructor <;> linarith [hnear j]
  let u (i : Fin n) : ℝ := 1+2*r+r/((i.val:ℝ)+1)
  have hp (i : Fin n) : 0 < (i.val:ℝ)+1 := by positivity
  have hbound (i) : 1+2*r < u i ∧ u i ≤ 1+3*r := by
    have hd := div_pos hr (hp i)
    have he : r/((i.val:ℝ)+1) ≤ r := div_le_self hr.le (by simp)
    dsimp [u]; constructor <;> linarith
  have hu (i) : ‖(u i:ℂ)‖ = u i := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [(hbound i).1])]
  have huinj : Function.Injective u := by
    intro i j h
    apply Fin.ext
    have he := (add_right_inj _).mp h
    change r/((i.val:ℝ)+1) = r/((j.val:ℝ)+1) at he
    have hj := (div_eq_div_iff (hp i).ne' (hp j).ne').mp he
    have hv : (i.val:ℝ) = j.val := by linarith [mul_left_cancel₀ hr.ne' hj]
    exact_mod_cast hv
  let f (i : Fin n) : ℂ := if used i then p' i else (u i : ℂ)
  have hfi : Function.Injective f := by
    intro i j he
    change (if used i then p' i else (u i : ℂ)) = (if used j then p' j else (u j : ℂ)) at he
    split at he <;> rename_i hi <;> split at he <;> rename_i hj
    · exact p'.injective he
    · exfalso; have h := (hone hi).2; rw [he,hu] at h; linarith [(hbound j).1]
    · exfalso; have h := (hone hj).2; rw [← he,hu] at h; linarith [(hbound i).1]
    · exact huinj (Complex.ofReal_injective he)
  refine ⟨⟨f,hfi⟩,g,hnear,?_,?_⟩
  · intro i; change 1-r < ‖f i‖ ∧ ‖f i‖ ≤ 1+3*r
    dsimp [f]; split
    next hi => exact ⟨(hone hi).1, by linarith [(hone hi).2]⟩
    next => rw [hu]; exact ⟨by linarith [(hbound i).1], (hbound i).2⟩
  · intro j i; change i ∈ T.val j ↔ dist (f i) (g j) = 1
    dsimp [f]; split
    next => exact htest j i
    next hi =>
      refine ⟨fun h ↦ False.elim (hi ⟨j,h⟩), fun h ↦ False.elim ?_⟩
      have ht := dist_triangle (u i : ℂ) (g j) 0
      rw [h,dist_zero_right,dist_zero_right,hu] at ht
      linarith [(hbound i).1,hnear j]

/-- Given the same finite matrix at every ordinary scale, read it by disjoint
unit pairs at every scale. Neither the numbers of labels nor the matrix depend
on the requested accuracy. -/
theorem fitsAt_of_collapses {n m : ℕ} {T : Template n m} (hT : T.Collapses) {δ : ℝ}
    (hδ : 0 < δ) : FitsAt T δ := by
  let r := min δ 1 / 8
  have hpos : 0 < r := div_pos (lt_min hδ zero_lt_one) (by norm_num)
  have hrd : 8*r ≤ δ := by dsimp [r]; linarith [min_le_left δ 1]
  have hr1 : 8*r ≤ 1 := by dsimp [r]; linarith [min_le_right δ 1]
  obtain ⟨f,g,hg,hf,hE⟩ := bounded_frame hpos (hT (2*r) (by positivity))
  let P := univ.map f
  let H := univ.map g
  have hsize (p : ℂ) (hp : p ∈ P) : dist p 0 + r ≤ 2 := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    rw [dist_zero_right]; linarith [(hf i).2]
  obtain ⟨o,ho',hno,v,hunit,hsum⟩ := exists_matching_base P H 0 hpos hsize
  have ho : ‖o‖ < r := by simpa using ho'
  let fi : Fin n ↪ P := ⟨fun i ↦ ⟨f i,mem_map_of_mem _ (mem_univ i)⟩,
    fun i j he ↦ f.injective (congrArg Subtype.val he)⟩
  let M : Matching n := ⟨(fi.prodMap (Function.Embedding.refl _)).trans v,
    fun _ ↦ hunit _, fun i ↦ (hsum (fi i)).1.trans_ne (sub_ne_zero.mpr (hsum (fi i)).2)⟩
  have hpin (i) : M.pin i = f i - o := (hsum (fi i)).1
  let t := g.trans (Equiv.subRight o).toEmbedding
  have ht (j) : ‖t j‖ < 2*r := (norm_sub_le (g j) o).trans_lt (by linarith [hg j])
  refine ⟨M,t,fun j ↦ ⟨sub_ne_zero.mpr (fun he ↦ hno (he ▸ mem_map_of_mem g (mem_univ j))),
    by linarith [ht j], by linarith [ht j]⟩,?_,?_⟩
  · intro i; rw [hpin, abs_lt]
    have ht₁ := norm_sub_le (f i) o
    have ht₂ : ‖f i‖ ≤ ‖f i - o‖ + ‖o‖ := by simpa using norm_add_le (f i-o) o
    constructor <;> linarith [(hf i).1,(hf i).2]
  · intro j; ext i
    rw [Matching.mem_hits M (by linarith [ht j]), hpin]
    change dist (f i - o) (g j - o) = 1 ↔ _
    rw [dist_sub_right]; exact (hE j i).symm

/-- Restore a Euclidean realization at the original unit radius from a scalar
matching. Nonincidences are preserved, and sums of disjoint non-antipodal
unit pairs do not accidentally identify two pin labels. -/
theorem realizable_of_fitsAt {n m : ℕ} {T : Template n m} {δ : ℝ} (h : FitsAt T δ) :
    T.Realizable δ := by
  obtain ⟨M,t,ht,_,hE⟩ := h
  let f := coords.symm.toEquiv.toEmbedding
  let p := Function.Embedding.trans ⟨M.pin,M.pin_injective⟩ f
  refine ⟨p,t.trans f,fun j i ↦ ?_,fun j ↦ ?_⟩
  · rw [← hE j,Matching.mem_hits M (ht j).2.1]
    change dist (M.pin i) (t j) = 1 ↔ dist (coords.symm (t j)) (coords.symm (M.pin i)) = 1
    rw [coords.symm.dist_map,dist_comm]
  · rw [Metric.mem_ball,dist_zero_right]; change ‖coords.symm (t j)‖ < δ / 2
    rw [coords.symm.norm_map]; exact (ht j).2.2

end
end Audit104.PhaseMatching
