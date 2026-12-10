import Submission.HNCat.BasicGeom
import Submission.HNCat.ArmDefs

/-!
# Two opposite arms from antipodal rim lists

The short perpendicular displacements are exact sums of two nearby rim vectors.
Excluding the same pure pair on an ambient neighborhood allows preconnectedness
of each open half-segment to select a single closed support on that segment.
-/

namespace HNCat

open Set Filter Topology

variable {M : OpenModel} {o : ℂ} {i j : Digit} {B C : Set Digit}

private theorem tangent_sum (v h : ℝ) :
    circleMap 0 1 (v+h) + circleMap 0 1 (v+(Real.pi-h)) =
      ((2 * Real.sin h : ℝ) : ℂ) * (Complex.I * circleMap 0 1 v) := by
  have fac (x : ℝ) : circleMap 0 1 (v+x) = circleMap 0 1 v * circleMap 0 1 x := by
    simpa using (circleMap_zero_mul 1 1 v x).symm
  have hs : circleMap 0 1 h + circleMap 0 1 (Real.pi-h) =
      ((2 * Real.sin h : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [circleMap_zero_re, circleMap_zero_im, Complex.mul_re, Complex.mul_im,
      Real.cos_pi_sub, Real.sin_pi_sub, Complex.sin_ofReal_re]
    ring
  rw [fac h, fac _, ← mul_add, hs]; ring

private theorem parent_sum_subset {t s : ℝ}
    (ht : ∀ᶠ r in 𝓝 t, allowed M (circleMap o 1 r) = B)
    (hs : ∀ᶠ r in 𝓝 s, allowed M (circleMap o 1 r) = C)
    (hlen : ‖circleMap 0 1 t + circleMap 0 1 s‖ ∈ Ioo (0:ℝ) 2) :
    allowed M (o + (circleMap 0 1 t + circleMap 0 1 s)) ⊆ (B ∪ C)ᶜ := by
  have hne : circleMap 0 1 t ≠ circleMap 0 1 s := by
    intro he
    have h := hlen.2
    rw [he, ← two_mul, norm_mul] at h
    norm_num at h
  have hnp : circleMap 0 1 t ≠ -circleMap 0 1 s := by
    intro he
    have h := hlen.1
    simp [he] at h
  have h := (two_parent_exclusion (ht.mono fun _ he => he.trans ht.self_of_nhds.symm)
    (hs.mono fun _ he => he.trans hs.self_of_nhds.symm) hne hnp).self_of_nhds
  rw [add_assoc, ht.self_of_nhds, hs.self_of_nhds] at h
  exact Set.disjoint_left.mp h

/-- Along the punctured tangent line, the parents with angle deviations `±arcsin (r/2)`
have sum `r • (I * circleMap 0 1 v)` and are nonparallel. -/
private theorem binary_tangent {v : ℝ}
    (hB : ∀ᶠ t in 𝓝 v, allowed M (circleMap o 1 t) = B)
    (hC : ∀ᶠ t in 𝓝 (v+Real.pi), allowed M (circleMap o 1 t) = C)
    (hcomp : (B ∪ C)ᶜ ⊆ ({i,j} : Set Digit)) :
    ∀ᶠ r : ℝ in 𝓝 0, r ≠ 0 → allowed M (o + (r:ℂ)*(Complex.I * circleMap 0 1 v)) ⊆ {i,j} := by
  let h (r : ℝ) := Real.arcsin (r/2)
  have hh : Continuous h := Real.continuous_arcsin.comp (continuous_id.div_const 2)
  have ht : Tendsto (fun r => v+h r) (𝓝 0) (𝓝 v) := by
    simpa [h] using (show Continuous (fun r : ℝ => v + h r) from continuous_const.add hh).tendsto (0:ℝ)
  have hs : Tendsto (fun r => v+(Real.pi-h r)) (𝓝 0) (𝓝 (v+Real.pi)) := by
    simpa [h] using (show Continuous (fun r : ℝ => v + (Real.pi - h r)) from
      continuous_const.add (continuous_const.sub hh)).tendsto (0:ℝ)
  have small : ∀ᶠ r : ℝ in 𝓝 0, r ∈ Ioo (-1:ℝ) 1 := Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [ht.eventually hB.eventually_nhds, hs.eventually hC.eventually_nhds, small]
    with r h₁ h₂ hr
  intro hr₀
  have hsin : 2 * Real.sin (h r) = r := by
    rw [show Real.sin (h r) = r/2 from Real.sin_arcsin (by linarith [hr.1]) (by linarith [hr.2])]
    ring
  have he := tangent_sum v (h r)
  rw [hsin] at he
  have hlen : ‖circleMap 0 1 (v+h r) + circleMap 0 1 (v+(Real.pi-h r))‖ ∈ Ioo (0:ℝ) 2 := by
    rw [he]
    simp only [norm_mul, Complex.norm_I, norm_circleMap_zero, abs_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact ⟨abs_pos.mpr hr₀, (abs_lt.mpr hr).trans (by norm_num)⟩
  rw [← he]
  exact (parent_sum_subset h₁ h₂ hlen).trans hcomp

private theorem no_pure_near (hsite : ∃ w : ℝ, allowed M (circleMap o 1 w) = {i,j}) :
    ∀ᶠ x in 𝓝 o, allowed M x ≠ {i,j} := by
  obtain ⟨w,hw⟩ := hsite
  have he := isOpen_unitNeighbors (isOpen_allowed_subset M ({i,j} : Set Digit))
  have ho : o ∈ {y | ∃ x ∈ {z | allowed M z ⊆ ({i,j} : Set Digit)}, dist x y = 1} :=
    ⟨circleMap o 1 w, hw.subset, by simp [dist_eq_norm]⟩
  filter_upwards [he.mem_nhds ho] with x hx
  obtain ⟨y,hy,hd⟩ := hx
  exact fun h => pure_pair_unit_exclusion h ((dist_comm x y).trans hd) hy

private theorem arm_of_binary_ray {d : ℂ} (hn : ∀ᶠ x in 𝓝 o, allowed M x ≠ {i,j})
    (hb : ∀ᶠ r : ℝ in 𝓝[>] 0, allowed M (o + (r:ℂ)*d) ⊆ {i,j}) :
    Arm M o i d ∨ Arm M o j d := by
  let f (r : ℝ) := o + (r:ℂ)*d
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf₀ : Tendsto f (𝓝[>] 0) (𝓝 o) := by
    simpa [f] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨R,hR,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hb.and (hf₀.eventually hn))
  let S (e : Digit) := f ⁻¹' supp M e
  have hcover : Ioo 0 R ⊆ S i ∪ S j := by
    intro r hr
    have hm := col_mem_allowed M (f r)
    rcases mem_insert_iff.mp ((hs hr).1 hm) with hi | hj
    · exact Or.inl (hi ▸ hm)
    · exact Or.inr (mem_singleton_iff.mp hj ▸ hm)
  have hempty : Ioo 0 R ∩ (S i ∩ S j) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro r ⟨hr,hi,hj⟩
    exact (hs hr).2 ((hs hr).1.antisymm (insert_subset hi (singleton_subset_iff.mpr hj)))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Ioo (S i) (S j)
    ((isClosed_supp M i).preimage hf) ((isClosed_supp M j).preimage hf) hcover hempty with h | h
  · exact Or.inl (mem_of_superset (Ioo_mem_nhdsGT hR) h)
  · exact Or.inr (mem_of_superset (Ioo_mem_nhdsGT hR) h)

/-- Locally constant lists at antipodal angles force an arm in each of the two
perpendicular directions, provided the residual pair occurs somewhere on the rim.
The digit choices on the two rays are independent. Angles are in radians. -/
theorem opposite_arms {v : ℝ}
    (hB : ∀ᶠ t in 𝓝 v, allowed M (circleMap o 1 t) = B)
    (hC : ∀ᶠ t in 𝓝 (v+Real.pi), allowed M (circleMap o 1 t) = C)
    (hcomp : (B ∪ C)ᶜ ⊆ ({i,j} : Set Digit))
    (hsite : ∃ w : ℝ, allowed M (circleMap o 1 w) = {i,j}) :
    (Arm M o i (Complex.I * circleMap 0 1 v) ∨ Arm M o j (Complex.I * circleMap 0 1 v)) ∧
    (Arm M o i (-(Complex.I * circleMap 0 1 v)) ∨ Arm M o j (-(Complex.I * circleMap 0 1 v))) := by
  have hb := binary_tangent hB hC hcomp
  have hn := no_pure_near hsite
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hneg : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  constructor
  · apply arm_of_binary_ray hn
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, hp] with r h hr using h hr.ne'
  · apply arm_of_binary_ray hn
    filter_upwards [hneg.eventually hb, hp] with r h hr
    simpa using h (neg_ne_zero.mpr hr.ne')

end HNCat
