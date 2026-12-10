import Submission.QuotientKernel24

/-! Consumer of the unmodified f438. `idx g x` pulls a NEW label back to the
old label. `u` is the honest full column (zero is a masked name), not a slope
or a vector already normalized in the quotient. No GL cocycle is assumed. -/
noncomputable section
namespace E101ArithmeticWork21
open Function Set MeasureTheory E101MaxFlat24 E101Minimal24 E101QuotChart24 E101Kernel24
open scoped MatrixGroups E101Minimal24

abbrev Site := ℤ × ℤ

/-- A section for acting on actual vectors. Only its projective class composes. -/
def rep {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (a : PGL(ι,K)) : GL ι K :=
  (Matrix.ProjGenLinGroup.mk_surjective a).choose

@[simp] theorem mk_rep {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (a : PGL(ι,K)) :
    Matrix.ProjGenLinGroup.mk (rep a) = a := (Matrix.ProjGenLinGroup.mk_surjective a).choose_spec

/-- Only this part of a named line/event layout is read at the quotient step.
For a countable field use its discrete σ-algebra (or any with measurable singletons). -/
structure ColumnData (X K ι : Type*) [MeasurableSpace X] [MeasurableSpace K] where
  idx : Site → X → Equiv.Perm ℕ
  u : X → ℕ → ι → K
  hidx (g : Site) (i : ℕ) : Measurable (fun x => idx g x i)
  hu (i : ℕ) : Measurable (fun x => u x i)

variable {X K ι : Type*} [MeasurableSpace X] [Field K] [Countable K]
  [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype ι] [DecidableEq ι]
variable (T : Site → X → X) (A : Site → X → PGL(ι,K)) (D : ColumnData X K ι)

/-- A simultaneous full-measure input predicate. For separate a.e. laws use
`ae_all_iff` for `Site`, `Site × Site`, and `ℕ`, then finite conjunction.
These are layout laws; f438 *by itself* requires none of them. -/
structure LawsAt (x : X) : Prop where
  base_zero : T 0 x = x
  base_add (g h : Site) : T g (T h x) = T (g+h) x
  chart_zero : A 0 x = 1
  chart_add (g h : Site) : A (g+h) x = A g (T h x) * A h x
  idx_zero : D.idx 0 x = 1
  idx_add (g h : Site) (i : ℕ) : D.idx h x (D.idx g (T h x) i) = D.idx (g+h) x i
  ray (g : Site) (i : ℕ) : ∃ j : Kˣ,
    D.u (T g x) i = (j : K) • (rep (A g x) • D.u x (D.idx g x i))

/-- Transport of the same (possibly zero) column in the countable kernel chart. -/
def projected {d : ℕ} (z : X × Flat K ι d) (i : ℕ) : Fin d → K := proj z.2 (D.u z.1 i)

omit [DecidableEq ι] in
theorem projected_measurable {d : ℕ} (i : ℕ) : Measurable (fun z : X × Flat K ι d => projected D z i) := by
  let f (p : Flat K ι d × (ι → K)) := proj p.1 p.2
  let b (z : X × Flat K ι d) := (z.2, D.u z.1 i)
  have hf : Measurable f := measurable_of_countable _
  have hb : Measurable b := measurable_snd.prodMk ((D.hu i).comp measurable_fst)
  change Measurable (f ∘ b)
  exact hf.comp hb

omit [Countable K] [MeasurableSingletonClass K] [DecidableEq ι] in
theorem projected_zero_iff {d : ℕ} (z : X × Flat K ι d) (i : ℕ) :
    projected D z i = 0 ↔ D.u z.1 i ∈ z.2.1 := by
  change D.u z.1 i ∈ (proj z.2).ker ↔ _
  rw [ker_proj]

structure ProjectedAt {d : ℕ} (z : X × Flat K ι d) : Prop where
  step_zero : qStep T A d 0 z = z
  step_add (g h : Site) : qStep T A d g (qStep T A d h z) = qStep T A d (g+h) z
  chart_add (g h : Site) : quotientChange A (g+h) z =
    quotientChange A g (qStep T A d h z) * quotientChange A h z
  /-- One and the SAME multiplier works in the honest full and projected charts. -/
  named (g : Site) (i : ℕ) : ∃ j : Kˣ,
    D.u (T g z.1) i = (j : K) • (rep (A g z.1) • D.u z.1 (D.idx g z.1 i)) ∧
    projected D (qStep T A d g z) i =
      (j : K) • (change (rep (A g z.1)) z.2 • projected D z (D.idx g z.1 i))

omit [Countable K] [MeasurableSingletonClass K] in
theorem projectedAt_of_laws {d : ℕ} (z : X × Flat K ι d) (h : LawsAt T A D z.1) :
    ProjectedAt T A D z := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Prod.ext h.base_zero (by change A 0 z.1 • z.2 = z.2; rw [h.chart_zero, one_smul])
  · intro g t
    exact Prod.ext (h.base_add g t) (by change A g (T t z.1) • (A t z.1 • z.2) = A (g+t) z.1 • z.2
                                        rw [h.chart_add, mul_smul])
  · intro g t; dsimp only [quotientChange, qStep]; rw [h.chart_add, pChange_mul]
  · intro g i
    obtain ⟨j, hj⟩ := h.ray g i
    refine ⟨j, hj, ?_⟩
    change proj (A g z.1 • z.2) (D.u (T g z.1) i) = _
    rw [hj, map_smul]
    exact congrArg ((j : K) • ·) (by simpa only [projected, mk_rep] using
      (change_apply (rep (A g z.1)) z.2 (D.u z.1 (D.idx g z.1 i))).symm)

omit [MeasurableSingletonClass K] in
/-- Construct the stationary law and keep the actual reindexed columns. The
NoFlat conclusion is about *all* stationary test laws with first-first marginal
μ. No claim of ergodicity of η or of stationarity under noninteger times. -/
theorem exists_named_quotient [Nonempty ι] (μ : Measure X) [IsProbabilityMeasure μ]
    (he : JointErgodic μ T) (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (hA : ∀ g, Measurable (A g)) (hD : ∀ᵐ x ∂μ, LawsAt T A D x) :
    ∃ (d : ℕ) (_ : 0 < d) (η : Measure (X × Flat K ι d)),
      IsLift μ (qStep T A d) η ∧ NoFlat T A μ d ∧ ∀ᵐ z ∂η, ProjectedAt T A D z := by
  obtain ⟨d, hd, η, hη, hN⟩ := exists_minimal_quotient T A μ he hT hA
  have hp : MeasurePreserving Prod.fst η μ := ⟨measurable_fst, hη.2.1⟩
  exact ⟨d, hd, η, hη, hN, (hp.quasiMeasurePreserving.ae hD).mono (fun z hz =>
    projectedAt_of_laws T A D z hz)⟩

end E101ArithmeticWork21
