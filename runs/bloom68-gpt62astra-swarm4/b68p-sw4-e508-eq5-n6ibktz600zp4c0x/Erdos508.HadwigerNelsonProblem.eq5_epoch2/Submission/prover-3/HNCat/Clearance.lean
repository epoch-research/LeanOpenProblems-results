import Submission.HNCat.BasicGeom

/-! # Unit-chord clearance for locally constant rim lists -/

namespace HNCat

open Set Filter Topology

/-- Angles at which the allowed list on the unit rim is locally equal to `A`. -/
def PairTrace (M : OpenModel) (o : ℂ) (A : Set Digit) : Set ℝ :=
  {t | ∀ᶠ s in 𝓝 t, allowed M (circleMap o 1 s) = A}

theorem isOpen_pairTrace (M : OpenModel) (o : ℂ) (A : Set Digit) : IsOpen (PairTrace M o A) :=
  isOpen_iff_mem_nhds.mpr fun t (ht : ∀ᶠ s in 𝓝 t, allowed M (circleMap o 1 s) = A) =>
    ht.eventually_nhds

private theorem dense_nonparallel_angles (v : ℂ) :
    Dense {s : ℝ | circleMap 0 1 s ≠ v ∧ circleMap 0 1 s ≠ -v} := by
  have hc : ({v, -v} : Set ℂ).Countable := (countable_singleton _).insert _
  exact ((hc.preimage_circleMap 0 (R := 1) one_ne_zero).dense_compl ℝ).mono
    (fun s hs => by simpa [not_or] using hs)

/-- Two regular nonparallel parents force the sole remaining digit at their sum.
Closedness extends this to a limit angle of the first trace, even at parallel directions. -/
theorem closure_pairTrace_sum_mem_supp {M : OpenModel} {o : ℂ} {A B : Set Digit} {d : Digit}
    (hcomp : (A ∪ B)ᶜ ⊆ {d}) {t s : ℝ} (ht : t ∈ closure (PairTrace M o A))
    (hs : s ∈ PairTrace M o B) : circleMap (circleMap o 1 t) 1 s ∈ supp M d := by
  let U := {r : ℝ | circleMap 0 1 r ≠ circleMap 0 1 s ∧ circleMap 0 1 r ≠ -circleMap 0 1 s}
  let x (r : ℝ) := o + circleMap 0 1 r + circleMap 0 1 s
  have hU : Dense U := dense_nonparallel_angles _
  have hc : IsClosed (x ⁻¹' supp M d) := (isClosed_supp M d).preimage (by dsimp [x]; fun_prop)
  have hb : ∀ᶠ b in 𝓝 s, allowed M (circleMap o 1 b) = B := hs
  have hsub : PairTrace M o A ∩ U ⊆ x ⁻¹' supp M d := by
    rintro r ⟨hr, hu⟩
    have ha : ∀ᶠ a in 𝓝 r, allowed M (circleMap o 1 a) = A := hr
    have he := (two_parent_exclusion (M := M) (o := o) (t := r) (s := s)
      (by rwa [ha.self_of_nhds]) (by rwa [hb.self_of_nhds]) hu.1 hu.2).self_of_nhds
    rw [ha.self_of_nhds, hb.self_of_nhds] at he
    have hcol := col_mem_allowed M (x r)
    have heq : M.col (x r) = d := hcomp (Set.disjoint_left.mp he hcol)
    change d ∈ allowed M (x r)
    rwa [← heq]
  have ha := hU.open_subset_closure_inter (isOpen_pairTrace M o A)
  have h : x t ∈ supp M d := closure_minimal (ha.trans (closure_minimal hsub hc)) hc ht
  simpa [x, circleMap] using h

/-- If `B` occurs on a rim arc and its union with `A` leaves at most one digit,
no two limit angles of the `A` trace can span a unit chord. -/
theorem closure_pairTrace_unitChord {M : OpenModel} {o : ℂ} {A B : Set Digit} {d : Digit}
    (hcomp : (A ∪ B)ᶜ ⊆ {d}) (hB : (PairTrace M o B).Nonempty) {t u : ℝ}
    (ht : t ∈ closure (PairTrace M o A)) (hd : dist (circleMap o 1 t) (circleMap o 1 u) = 1) :
    u ∉ closure (PairTrace M o A) := by
  intro hu
  let p := circleMap o 1 t
  let q := circleMap o 1 u
  let v := q - p
  have hv : ‖v‖ = 1 := by
    change ‖q - p‖ = 1
    rwa [← dist_eq_norm, dist_comm]
  obtain ⟨s, hs, hne, hneg⟩ := (dense_nonparallel_angles v).inter_open_nonempty _
    (isOpen_pairTrace M o B) hB
  have hloc : ∀ᶠ w in 𝓝 s, d ∈ allowed M (circleMap p 1 w) := by
    filter_upwards [(isOpen_pairTrace M o B).mem_nhds hs] with w hw
    exact closure_pairTrace_sum_mem_supp hcomp ht hw
  have hex := regular_parent_exclusion hloc hv hne.symm (fun e => hneg (by rw [e, neg_neg]))
  apply hex
  have heq : circleMap p 1 s + v = circleMap q 1 s := by unfold circleMap v; abel
  rw [heq]
  exact closure_pairTrace_sum_mem_supp hcomp hu hs

theorem closure_pairTrace_sixty {M : OpenModel} {o : ℂ} {A B : Set Digit} {d : Digit}
    (hcomp : (A ∪ B)ᶜ ⊆ {d}) (hB : (PairTrace M o B).Nonempty)
    (t : ℝ) (ht : t ∈ closure (PairTrace M o A)) :
    t + Real.pi/3 ∉ closure (PairTrace M o A) :=
  closure_pairTrace_unitChord hcomp hB ht (dist_circleMap_sixty o t)

end HNCat
