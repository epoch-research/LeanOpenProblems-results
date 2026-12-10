import Submission.GlobalBands1
import Submission.MacroReroot1

/-! # One macro aperture for finite clocks, pair crossings, and the four-web tests

A finite angular palette and a strictly positive clock aperture determine a diamond.
Its Lebesgue law and the normalized site law have exactly the same null sets. All the
inequalities refer to its full open interior; there is no uniform margin on that interior.
-/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology ENNReal
namespace E101DiamondWindow1
open E101GlobalBands1 E101MacroReroot1

abbrev lo (p : Palette) (s : Fin 4) : ℝ := p.cuts.1 s
abbrev hi (p : Palette) (s : Fin 4) : ℝ := p.cuts.2 s

def envelope (p : Palette) (B A : ℝ) : ℝ :=
  1 + |B| + A⁻¹ + ∑ s : Fin 4, (|lo p s| + |hi p s|)

def Good (p : Palette) (B A M : ℝ) : Prop :=
  1 ≤ M ∧ B ≤ M ∧ A⁻¹ ≤ M ∧ ∀ i, -M ≤ lo p i ∧ hi p i ≤ M

theorem good_envelope (p : Palette) (B : ℝ) {A : ℝ} (hA : 0 < A) : Good p B A (envelope p B A) := by
  have h0 (i : Fin 4) : 0 ≤ |lo p i| + |hi p i| := by positivity
  have hsum := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 4))) (fun i _ => h0 i)
  have ht (i : Fin 4) := Finset.single_le_sum (f := fun j => |lo p j|+|hi p j|) (fun j _ => h0 j) (Finset.mem_univ i)
  unfold Good envelope
  refine ⟨by linarith [inv_pos.mpr hA,abs_nonneg B], by linarith [le_abs_self B,inv_pos.mpr hA],
    by linarith [abs_nonneg B], fun i => ⟨?_,?_⟩⟩
  · linarith [ht i,neg_abs_le (lo p i),abs_nonneg (hi p i),abs_nonneg B,inv_pos.mpr hA]
  · linarith [ht i,le_abs_self (hi p i),abs_nonneg (lo p i),abs_nonneg B,inv_pos.mpr hA]

def diamond (t : ℝ) : Set Plane := {z | |z.2|+t*|z.1| < 1}
lemma open_diamond (t : ℝ) : IsOpen (diamond t) := isOpen_lt (by fun_prop : Continuous fun z : Plane => |z.2|+t*|z.1|) continuous_const
lemma bounded_diamond {t : ℝ} (ht : 1 ≤ t) : Bornology.IsBounded (diamond t) := by
  refine (Metric.isBounded_closedBall (x := (0 : Plane)) (r := 1)).subset fun z hz => ?_
  change |z.2|+t*|z.1| < 1 at hz
  apply mem_closedBall_zero_iff.mpr; change max |z.1| |z.2| ≤ 1
  have h := mul_le_mul_of_nonneg_right ht (abs_nonneg z.1)
  rw [one_mul] at h
  exact max_le (by linarith [abs_nonneg z.2]) (by linarith [abs_nonneg z.1])

lemma convex_diamond {t : ℝ} (ht : 0 ≤ t) : Convex ℝ (diamond t) := by
  intro x hx y hy a b ha hb hsum
  change |x.2| + t*|x.1| < 1 at hx
  change |y.2| + t*|y.1| < 1 at hy
  change |a*x.2 + b*y.2| + t*|a*x.1 + b*y.1| < 1
  have hh (c d : ℝ) : |a*c + b*d| ≤ a*|c| + b*|d| := by
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*c) (b*d)
  calc
    _ ≤ a*|x.2| + b*|y.2| + t*(a*|x.1| + b*|y.1|) := add_le_add (hh ..) (mul_le_mul_of_nonneg_left (hh ..) ht)
    _ = a*(|x.2|+t*|x.1|) + b*(|y.2|+t*|y.1|) := by ring
    _ < 1 := by
      by_cases h : a=0
      · rw [h,zero_add] at hsum; simpa only [h,hsum,zero_mul,one_mul,zero_add] using hy
      · have h₁ := mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm h))
        have h₂ := mul_le_mul_of_nonneg_left hy.le hb
        linarith

def window (t : ℝ) (ht : 1 ≤ t) : Window :=
  Window.ofOpen (diamond t) (open_diamond t) (bounded_diamond ht) ⟨0,by simp [diamond]⟩

lemma domain_eq (t : ℝ) (ht : 1 ≤ t) : (window t ht).domain = diamond t := rfl

lemma volume_frontier {t : ℝ} (ht : 0 ≤ t) : volume (frontier (diamond t)) = 0 :=
  (convex_diamond ht).addHaar_frontier volume

variable {A B M t : ℝ} {p : Palette} (g : Good p B A M)
include g

theorem inside (ht : M ≤ t) (z : Plane) (hz : z ∈ diamond t) : |z.2|+B*|z.1|<1 :=
  (add_le_add_right (mul_le_mul_of_nonneg_right (g.2.1.trans ht) (abs_nonneg z.1)) _).trans_lt hz

theorem clock (ht : M ≤ t) (hA : 0 < A) (z : Plane) (hz : z ∈ diamond t) : |z.1| < A := by
  change |z.2|+t*|z.1|<1 at hz
  have h := mul_le_mul_of_nonneg_right (g.2.2.1.trans ht) (abs_nonneg z.1)
  rw [← div_eq_inv_mul] at h
  exact (div_lt_one hA).mp (by linarith [abs_nonneg z.2])

theorem offset {j : Fin 4} {m : ℝ} (hm : m ∈ p.band j) (ht : M ≤ t) {z : Plane} (hz : z ∈ diamond t) :
    z.2-m*z.1 ∈ Ioo (-1 : ℝ) 1 := by
  apply abs_lt.mp
  have hmM : |m| ≤ M := abs_le.mpr ⟨(g.2.2.2 j).1.trans hm.1, hm.2.trans (g.2.2.2 j).2⟩
  exact (abs_sub _ _).trans_lt <| by
    rw [abs_mul]; exact (add_le_add_right (mul_le_mul_of_nonneg_right (hmM.trans ht) (abs_nonneg _)) _).trans_lt hz

omit g
variable (W : Window)
/-- Scale and null-set conversions on the true domain, not a fictitious product law
for the two observer coordinates. -/
theorem unnormalize : volume W.domain • (W.siteLaw : Measure Plane) = volume.restrict W.domain := by
  change volume W.domain • ((volume W.domain)⁻¹ • volume.restrict W.domain) = _
  rw [smul_smul,ENNReal.mul_inv_cancel W.pos.ne' W.finite_volume,one_smul]

theorem ae_site_iff {q : Plane → Prop} : (∀ᵐ z ∂(W.siteLaw : Measure Plane), q z) ↔
    ∀ᵐ z ∂volume.restrict W.domain, q z := by
  change (∀ᵐ z ∂((volume W.domain)⁻¹ • volume.restrict W.domain), q z) ↔ _
  rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr W.finite_volume)]

/-- Complete domain constructor for an arbitrary finite clock cutoff. The *same* M
fits the compact lane endpoints, the ordinary dual slopes and the time aperture. -/
structure Aperture (p : Palette) (B A : ℝ) where
  M : ℝ
  control : Good p B A M
  W : Window
  domain : W.domain = diamond M
  room : ∀ z ∈ W.domain, |z.2| + B*|z.1| < 1 ∧ |z.1| < A

def aperture (p : Palette) (B : ℝ) {A : ℝ} (hA : 0 < A) : Aperture p B A := by
  let M := envelope p B A
  have h := good_envelope p B hA
  exact ⟨M,h,window M h.1,rfl,fun z hz => ⟨inside h le_rfl z hz,clock h le_rfl hA z hz⟩⟩

namespace Aperture
variable (a : Aperture p B A)

theorem band (j : Fin 4) : -a.M ≤ lo p j ∧ hi p j ≤ a.M := a.control.2.2.2 j
theorem nonneg : 0 ≤ a.M := zero_le_one.trans a.control.1
theorem gap {i j : Fin 4} (hij : i < j) : hi p i < lo p j := by exact_mod_cast p.ord.2 i j hij

theorem offset_band {j : Fin 4} {m : ℝ} (hm : m ∈ p.band j) {z : Plane} (hz : z ∈ a.W.domain) :
    z.2-m*z.1 ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (offset a.control hm le_rfl (a.domain ▸ hz))

theorem frontier_null : volume (frontier a.W.domain) = 0 := a.domain ▸ volume_frontier a.nonneg

theorem finite : IsFiniteMeasure (volume.restrict a.W.domain) := isFiniteMeasure_restrict.2 a.W.finite_volume

/-- The PDE's observer is unnormalized Lebesgue. No measurability assertion about the
sitewise predicate (for instance exact equality of several canonical kernels) is necessary. -/
theorem ae_web {q : Plane → Prop} : (∀ᵐ z ∂(a.W.siteLaw : Measure Plane), q z) ↔
    ∀ᵐ z ∂volume.restrict (diamond a.M), q z := a.domain ▸ ae_site_iff a.W
end Aperture

end E101DiamondWindow1
