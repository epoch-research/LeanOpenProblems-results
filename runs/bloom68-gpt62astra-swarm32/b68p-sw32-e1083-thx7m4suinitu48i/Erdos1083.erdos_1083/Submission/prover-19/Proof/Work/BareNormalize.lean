import Submission.Proof.Work.BareWitness

/-! # Normalized projective endpoints of the signed simple-skew chart -/
noncomputable section
namespace Erdos1083.BareNormalize
open Matrix BareWitness
open scoped Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A single tested coordinate in each signed swap gives 2*n² charts. -/
abbrev Chart (ι : Type*) := ι × ι × Bool

abbrev twisted (c : Chart ι) := twist c.1 c.2.1 c.2.2

def diff (c : Chart ι) (v w : Vec ι) := v - twisted c w

def plus (c : Chart ι) (v w : Vec ι) := v + twisted c w

open Classical in
/-- Nonzero pivot coordinates are selected *once per endpoint per chart*. Even
outside the useful domain the scalar remains nonzero. -/
def scale (x : Vec ι) : ℝ := if h : ∃ i,x i ≠ 0 then (x h.choose)⁻¹ else 1

omit [DecidableEq ι] in
lemma scale_ne_zero (x : Vec ι) : scale x ≠ 0 := by
  unfold scale; split
  next h => exact inv_ne_zero h.choose_spec
  next => exact one_ne_zero

omit [DecidableEq ι] in
lemma some_unit {x : Vec ι} (hx : x ≠ 0) : ∃ i, (scale x • x) i = 1 := by
  have ex : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  exact ⟨ex.choose, by simp [scale,ex,ex.choose_spec]⟩

def leftVec (c : Chart ι) (v w : Vec ι) := scale (diff c v w) • diff c v w

def sumVec (c : Chart ι) (v w : Vec ι) := scale (diff c v w) • plus c v w

/-- Coordinate tuple in the order expected by the wall-rank certificate. -/
def marker (c : Chart ι) (v w : Vec ι) : ι ⊕ ι → ℝ := Sum.elim (leftVec c v w) (sumVec c v w)

/-- Simple-skew fiber in product coordinates; definitional cast for Matrix requires
no choice of a generic vector in the witness. -/
def Fiber (q : ι ⊕ ι → ℝ) (M : Mat ι) : Prop :=
  ∃ t : Vec ι, (q ∘ Sum.inr) ⬝ᵥ t = 1 ∧ M = wedge (q ∘ Sum.inl) t

lemma diff_dot_plus (c : Chart ι) {v w : Vec ι} (hn : v⬝ᵥv = w⬝ᵥw) :
    diff c v w ⬝ᵥ plus c v w = 0 := by
  simp only [diff,plus,sub_dotProduct,dotProduct_add,twisted,twist_dot,hn]
  rw [dotProduct_comm (twist c.1 c.2.1 c.2.2 w) v]
  ring

lemma normalized (c : Chart ι) {v w : Vec ι} (hn : v⬝ᵥv = w⬝ᵥw) (hd : diff c v w ≠ 0) :
    leftVec c v w ≠ 0 ∧ (leftVec c v w) ⬝ᵥ (sumVec c v w) = 0 ∧ ∃ i, leftVec c v w i = 1 := by
  refine ⟨smul_ne_zero (scale_ne_zero _) hd,?_,some_unit hd⟩
  simp [leftVec,sumVec,smul_dotProduct,dotProduct_smul,diff_dot_plus c hn]

/-- Normalizing a label does not change its affine matrix locus at all. -/
theorem fiber_iff (c : Chart ι) {v w : Vec ι} (hn : v⬝ᵥv = w⬝ᵥw) (hd : diff c v w ≠ 0)
    (M : Mat ι) : Fiber (marker c v w) M ↔ Simple M ∧ Test M v (twisted c w) := by
  obtain ⟨hl,ho,-⟩ := normalized c hn hd
  have hh := trace_iff (M := M) hl ho
  change (∃ t, sumVec c v w ⬝ᵥ t = 1 ∧ M = wedge (leftVec c v w) t) ↔ _
  simp_rw [dotProduct_comm (sumVec c v w)]
  rw [← hh]
  simp only [sumVec,leftVec,Matrix.mulVec_smul,smul_right_inj (scale_ne_zero _)]
  rfl

omit [Fintype ι] in
lemma twisted_smul (c : Chart ι) (r : ℝ) (x : Vec ι) : twisted c (r • x) = r • twisted c x := by
  funext i
  change (if c.2.2 = true ∧ i=c.1 then -_ else _) = r * ite _ _ _
  split <;> simp [Pi.smul_apply]

omit [Fintype ι] in
lemma twisted_injective (c : Chart ι) : Function.Injective (twisted c) := by
  intro x y h
  funext i
  let j := Equiv.swap c.1 c.2.1 i
  have e := congr_fun h j
  have q : x (Equiv.swap c.1 c.2.1 j) = y (Equiv.swap c.1 c.2.1 j) := by
    by_cases hc : c.2.2 = true ∧ j = c.1
    · simpa only [twisted,twist,if_pos hc,neg_inj] using e
    · simpa only [twisted,twist,if_neg hc] using e
  simpa [j] using q

/-- Distinct normalized markers come from distinct actual projective labels, even
when the unit coordinate is data dependent. No projective scalar was fixed in `v,w`. -/
theorem proportional_of_marker_eq (c : Chart ι) {v w u z : Vec ι}
    (eq : marker c v w = marker c u z) : ∃ t : ℝ, u = t • v ∧ z = t • w := by
  let a := scale (diff c v w)
  let b := scale (diff c u z)
  have hb : b ≠ 0 := scale_ne_zero _
  have h (i : ι) : a * v i = b * u i ∧ a * twisted c w i = b * twisted c z i := by
    have hl := congr_fun eq (Sum.inl i)
    have hs := congr_fun eq (Sum.inr i)
    change a * (v i - twisted c w i) = b * (u i - twisted c z i) at hl
    change a * (v i + twisted c w i) = b * (u i + twisted c z i) at hs
    constructor
    · linear_combination (hl+hs)/2
    · linear_combination (hs-hl)/2
  refine ⟨b⁻¹ * a,?_,?_⟩
  · funext i
    change u i = b⁻¹ * a * v i
    rw [mul_assoc,(h i).1,← mul_assoc,inv_mul_cancel₀ hb,one_mul]
  · apply twisted_injective c
    rw [twisted_smul]
    funext i
    change twisted c z i = b⁻¹ * a * twisted c w i
    rw [mul_assoc,(h i).2,← mul_assoc,inv_mul_cancel₀ hb,one_mul]

/-- `omega ≠ 0` on an incident pair ensures that *both* displacements are nonzero. -/
lemma live_of_omega (c : Chart ι) {v w u z : Vec ι} (hg : v⬝ᵥu=w⬝ᵥz)
    (hω : omega v (twisted c w) u (twisted c z) ≠ 0) : diff c v w ≠ 0 ∧ diff c u z ≠ 0 := by
  have he : v⬝ᵥu=(twisted c w)⬝ᵥ(twisted c z) := hg.trans (twist_dot ..).symm
  constructor
  · intro h
    have h' := sub_eq_zero.mp h
    apply hω
    unfold omega
    change v = twisted c w at h'
    rw [← h'] at he ⊢
    rw [←he,dotProduct_comm u v,sub_self]
  · intro h
    have h' := sub_eq_zero.mp h
    change u = twisted c z at h'
    apply hω
    unfold omega
    rw [← h',he,dotProduct_comm (twisted c w) (twisted c z),h',sub_self]

/-- Perpendicularity iff there is a shared matrix in a common chart of NORMALIZED
markers and both labels are live there. The chart family has exactly `2*n²` elements. -/
theorem incidence_iff {v w u z : Vec ι} (hv : v ≠ 0) (hw : w ≠ 0)
    (hn : ¬ ∃ t : ℝ, u=t•v ∧ z=t•w) (hx : v⬝ᵥv=w⬝ᵥw) (hy : u⬝ᵥu=z⬝ᵥz) :
    v⬝ᵥu = w⬝ᵥz ↔ ∃ c : Chart ι, diff c v w ≠ 0 ∧ diff c u z ≠ 0 ∧
      ∃ M : Mat ι, Fiber (marker c v w) M ∧ Fiber (marker c u z) M := by
  constructor
  · intro hxy
    obtain ⟨i,j,b,hω,M,hs,hv',hu'⟩ := exists_chart hv hw hn hx hy hxy
    let c : Chart ι := (i,j,b)
    have hl := live_of_omega c hxy hω
    exact ⟨c,hl.1,hl.2,M,(fiber_iff c hx hl.1 _).mpr ⟨hs,hv'⟩,(fiber_iff c hy hl.2 _).mpr ⟨hs,hu'⟩⟩
  · rintro ⟨c,hl,hz,M,ha,hb⟩
    obtain ⟨hM,hv'⟩ := (fiber_iff c hx hl M).mp ha
    have hu' := ((fiber_iff c hy hz M).mp hb).2
    exact (compatible_of_tests hM hv' hu').trans (twist_dot ..)

end Erdos1083.BareNormalize
