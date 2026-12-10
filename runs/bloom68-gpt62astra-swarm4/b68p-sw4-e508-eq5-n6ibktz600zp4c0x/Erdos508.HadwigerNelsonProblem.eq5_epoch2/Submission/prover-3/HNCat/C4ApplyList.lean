import Submission.HNCat.C4ApplyRim

/-! # Classifying the regular sixfold rim of an actual four-cycle -/

set_option autoImplicit false

namespace HNCat
open Set Filter Topology Wheel Wheel.Letter
noncomputable section

private def encodeList (e : Fin 5 ≃ Digit) (S : Set Digit) : Finset (Fin 5) :=
  (e ⁻¹' S).toFinite.toFinset

private theorem mem_encodeList (e : Fin 5 ≃ Digit) (S : Set Digit) (i : Fin 5) :
    i ∈ encodeList e S ↔ e i ∈ S := Set.Finite.mem_toFinset _

private theorem encodeList_subset_pair {e : Fin 5 ≃ Digit} {S : Set Digit} {i j : Fin 5}
    (h : encodeList e S ⊆ {i,j}) : S ⊆ {e i, e j} := by
  rintro d hd
  obtain ⟨k,rfl⟩ := e.surjective d
  simpa using h ((mem_encodeList e S k).2 hd)

private theorem encodeList_eq_pair (e : Fin 5 ≃ Digit) (S : Set Digit) (i j : Fin 5) :
    encodeList e S = {i,j} ↔ S = {e i, e j} := by
  constructor
  · intro h
    ext d
    obtain ⟨k,rfl⟩ := e.surjective d
    rw [← mem_encodeList, h]; simp
  · rintro rfl
    ext k
    simp [mem_encodeList]

private theorem admissible_encode {M : OpenModel} {o : ℂ} {e : Fin 5 ≃ Digit}
    (h01 : Link M o (e 0) (e 1)) (h12 : Link M o (e 1) (e 2))
    (h23 : Link M o (e 2) (e 3)) (h30 : Link M o (e 3) (e 0))
    {t : ℝ} (hcard : (allowed M (circleMap o 1 t)).ncard ≤ 2) :
    Wheel.C4.Admissible (encodeList e (allowed M (circleMap o 1 t))) := by
  let p := circleMap o 1 t
  have hd : dist o p = 1 := by rw [dist_comm]; simp [p, dist_eq_norm]
  have he {i j : Fin 5} (h : Link M o (e i) (e j)) : ¬ encodeList e (allowed M p) ⊆ {i,j} :=
    fun hs => link_unit_exclusion h hd (encodeList_subset_pair hs)
  refine ⟨⟨e.symm (M.col p), (mem_encodeList ..).2 (by simpa using col_mem_allowed M p)⟩,
    ?_, he h01, he h12, he h23, he h30⟩
  rw [encodeList, ← ncard_eq_toFinset_card, ncard_preimage_of_injective_subset_range e.injective
    (by simp [e.surjective.range_eq])]
  exact hcard

/-- Pull back the radian regular set by multiplication by `π/3`, reindex
all digits by the cycle, and classify the resulting nonempty lists. -/
theorem exists_c4Trace {M : OpenModel} {o : ℂ} (e : Fin 5 ≃ Digit)
    (h01 : Link M o (e 0) (e 1)) (h12 : Link M o (e 1) (e 2))
    (h23 : Link M o (e 2) (e 3)) (h30 : Link M o (e 3) (e 0)) :
    ∃ R : Rim Letter, C4Trace M o e R := by
  obtain ⟨G,ho,hd,hs,hr⟩ := exists_sixty_invariant_regular_angles M o (R := 1) one_ne_zero
  let f (x : ℝ) := x * (Real.pi/3)
  let L (t : ℝ) := allowed M (circleMap o 1 t)
  let classify (S : Set Digit) := Wheel.C4.classify (encodeList e S)
  let tag (x : ℝ) := classify (L (f x))
  have hf : Continuous f := continuous_id.mul continuous_const
  let R : Rim Letter := {
    G := f ⁻¹' G
    isOpen_G := ho.preimage hf
    dense := hd.preimage (Homeomorph.mulRight₀ _ (by positivity : Real.pi/3 ≠ 0)).isOpenMap
    step_mem := fun x => by simpa [f, add_mul] using hs (f x)
    tag := tag
    periodic := by
      intro x
      apply congrArg classify
      apply congrArg (allowed M)
      rw [show f (x+6) = f x + 2*Real.pi by dsimp [f]; ring]
      exact periodic_circleMap o 1 _
    locallyConstant := by
      apply (IsLocallyConstant.iff_eventually_eq _).2
      intro x
      have hc : Continuous (fun y : f ⁻¹' G => f y) := hf.comp continuous_subtype_val
      exact ((hc.tendsto x).eventually (hr _ x.2).1).mono (fun _ hy => congrArg classify hy) }
  refine ⟨R, ?_⟩
  have spec {x : ℝ} (hx : x ∈ R.G) := Wheel.C4.classify_spec _
    (admissible_encode h01 h12 h23 h30 (hr (f x) hx).2)
  exact {
    regular := fun hx => (hr _ hx).1
    diagA := fun hx => (spec hx).1.trans (encodeList_eq_pair e _ 0 2)
    diagB := fun hx => (spec hx).2.1.trans (encodeList_eq_pair e _ 1 3)
    spare := fun hx => (spec hx).2.2.trans (mem_encodeList ..) }

end
end HNCat
