import Submission.HNCat.BasicGeom

/-! # Excluding a digit on the rim using antipodal regular parents -/

namespace HNCat

open Set Filter Topology

private theorem frequently_nonparallel (v : ℂ) (t : ℝ) :
    ∃ᶠ s in 𝓝 t, circleMap 0 1 s ≠ v ∧ circleMap 0 1 s ≠ -v := by
  have hc : ({v, -v} : Set ℂ).Countable := (countable_singleton _).insert _
  have hd := (hc.preimage_circleMap 0 (R := 1) one_ne_zero).dense_compl ℝ
  simpa [not_or] using mem_closure_iff_frequently.mp (hd t)

/-- Nonparallel regular sums force the remaining digit. At a parallel sum,
perturb one parent inside its regular arc and use closedness of the support. -/
private theorem regular_sum_mem {M : OpenModel} {o : ℂ} {A B : Set Digit} {d : Digit}
    (hcomp : (A ∪ B)ᶜ ⊆ {d}) {t s : ℝ}
    (hA : ∀ᶠ r in 𝓝 t, allowed M (circleMap o 1 r) = A)
    (hB : ∀ᶠ r in 𝓝 s, allowed M (circleMap o 1 r) = B) :
    d ∈ allowed M (circleMap (circleMap o 1 s) 1 t) := by
  refine (isClosed_supp M d).mem_of_frequently_of_tendsto ?_
    ((continuous_circleMap (circleMap o 1 s) 1).tendsto t)
  refine ((frequently_nonparallel (circleMap 0 1 s) t).and_eventually hA.eventually_nhds).mono ?_
  rintro r ⟨⟨hne, hneg⟩, hr⟩
  have hdis := (two_parent_exclusion (M := M) (o := o) (t := r) (s := s)
    (by rwa [hr.self_of_nhds]) (by rwa [hB.self_of_nhds]) hne hneg).self_of_nhds
  have he : o + circleMap 0 1 r + circleMap 0 1 s = circleMap (circleMap o 1 s) 1 r := by
    simp [circleMap, add_right_comm]
  rw [he, hr.self_of_nhds, hB.self_of_nhds] at hdis
  have hcol := col_mem_allowed M (circleMap (circleMap o 1 s) 1 r)
  have heq : M.col (circleMap (circleMap o 1 s) 1 r) = d := hcomp (Set.disjoint_left.mp hdis hcol)
  exact heq ▸ hcol

/-- If antipodal regular lists leave at most one digit between them, that digit
is excluded at every point on the unit rim, even at a nonregular angle. -/
theorem antipodal_pair_exclude {M : OpenModel} {o : ℂ} {A B : Set Digit} {d : Digit}
    (hcomp : (A ∪ B)ᶜ ⊆ {d}) {t : ℝ}
    (hA : ∀ᶠ s in 𝓝 t, allowed M (circleMap o 1 s) = A)
    (hB : ∀ᶠ s in 𝓝 (t+Real.pi), allowed M (circleMap o 1 s) = B) (θ : ℝ) :
    d ∉ allowed M (circleMap o 1 θ) := by
  have hb : ∀ᶠ u in 𝓝 t, ∀ᶠ s in 𝓝 (u + Real.pi), allowed M (circleMap o 1 s) = B :=
    ((continuous_id.add_const Real.pi).tendsto t).eventually hB.eventually_nhds
  obtain ⟨u, ⟨hne, hneg⟩, hu, huπ⟩ := ((frequently_nonparallel (circleMap 0 1 θ) t).and_eventually
    (hA.eventually_nhds.and hb)).exists
  -- Fix the parent at `u + π`. The other parent sweeps a translated circle
  -- through `o` at parameter `u`, transverse to the unit circle about the target.
  have harc : ∀ᶠ s in 𝓝 u, d ∈ allowed M (circleMap (circleMap o 1 (u + Real.pi)) 1 s) :=
    hu.eventually_nhds.mono fun _ hs => regular_sum_mem hcomp hs huπ
  have hex := regular_parent_exclusion harc (v := circleMap 0 1 θ) (by simp) hne.symm
    (fun e => hneg (by rw [e, neg_neg]))
  simpa [circleMap, add_mul, Complex.exp_add] using hex

end HNCat
