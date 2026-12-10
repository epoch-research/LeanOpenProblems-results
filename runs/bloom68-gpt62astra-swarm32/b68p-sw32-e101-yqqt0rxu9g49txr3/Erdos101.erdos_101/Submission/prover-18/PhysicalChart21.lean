import Submission.ChosenCut21
import Submission.OrdinaryWindow19
import Submission.LatticeBinCut24

/-! The selected two-bin stochastic cut and minimal-quotient dust give a
synchronized chart: use the actual spatial constructor, not a `Window` premise.
Use the discrete measurable space on bases so the output can be evaluated and
recharted downstream. All probabilities and all fields in this join are under
one and the same final ordinary law. -/
noncomputable section
namespace E101PhysicalChart21
open Set Function Filter MeasureTheory NumberField Erdos101.Ordinary29 E101QuotChart24 E101Minimal24 E101Kernel24
open E101MaskedCut24 E101OrdinaryDust21 E101ChosenCut21 E101GoodReduction E101StationaryTail E101PulledFrame19
open E101DustAdapter24 (RayMap)
open scoped Topology ENNReal MatrixGroups E101Minimal24 E101Ord24
variable {K : Type*} [Field K] {d r : ℕ}

/-- Pass from f655's `∃` GL representative to the single standard forward GL section
used by every root. The unit in a line's `ray` need not be measurable. -/
theorem ray_section {p : PGL(d,K)} {u v : Fin d → K} (ray : RayMap p u v) :
    ∃ b : Kˣ, v = (b : K) • linearRep p u := by
  obtain ⟨A,hA,c,hc,hv⟩ := ray
  have he := (E101ArithmeticWork21.mk_rep p).trans hA.symm
  obtain ⟨b,hb⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp he
  refine ⟨Units.mk0 c hc * b,?_⟩
  rw [hv,← hb,mul_smul,show Matrix.GeneralLinearGroup.scalar (Fin d) b • u = (b:K) • u from by simp [Units.smul_def]]
  change c • linearRep p ((b:K) • u) = (c*(b:K)) • linearRep p u
  rw [map_smul,smul_smul]

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (O : OrdinaryModel lattice μ)
  [NumberField K] [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

/-- The weaker, lattice-only portion actually needed from f776.Selected. -/
abbrev ExactCut (q : Ω → ℕ → Fin d → K) :=
  ∃ lo hi : ℚ, lo < hi ∧ E101LatticeBinCut24.Cut μ O.layout
    (lowerMask O (outside q) lo) (upperMask O (outside q) hi)

local instance : MeasurableSpace (Module.Basis (Fin d) K (Fin d → K)) := ⊤

/-- Every requirement of the genuine f925 window (including menus, all translated
near and half rosters, and the tolerance chosen *after* cut constants) is proved.
This is f676's complete conclusion for every set-loss, not just existence of bins. -/
theorem synchronized [Nonempty (Fin d)] (p : Site → Ω → PGL(d,K)) (q : Ω → ℕ → Fin d → K)
    (hq : ∀ i, Measurable (q · i)) (hp : ∀ g, Measurable (p g))
    (hm : ∀ᵐ x ∂μ, MovesAt O p q x) (mulP : ∀ g h, ∀ᵐ x ∂μ, p (g+h) x = p g (h +ᵥ x) * p h x)
    (hc : ExactCut O q) (dust : ∀ θ > (0:ℝ), Tendsto (fun R : ℝ => μ.real (slabBad O q θ R)) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ChartResult μ (· +ᵥ ·) (pulled (Pi.basisFun K (Fin d)) (fun g x => linearRep (p g x)))
      (fun g x => linearRep (p g x)) ε := by
  obtain ⟨lo,hi,hlt,cut⟩ := hc
  have m := measurableSet_outside hq
  have c := cov_outside O hm
  have hgap : 0 < (hi : ℝ) - lo := sub_pos.mpr (Rat.cast_lt.mpr hlt)
  apply E101OrdinaryWindow19.chart_of_dust_cut O hgap (lower_meas O m lo) (upper_meas O m hi)
    (cov_lower O c lo) (cov_upper O c hi) (.of_forall fun _ _ _ h => h.1) (.of_forall fun _ _ _ h => h.1) ?_
    (fun i v => (O.layout.hline i).inter ((hq i) (measurableSet_singleton v)))
    (fun g => hm.mono fun _ h i hi => ray_section (h g i hi)) ?_
    (fun g e => (mulP e g).mono fun _ h => scalar_of_mul _ _ _ h) cut ?_ hε
  · apply Eventually.of_forall
    intro x i _ h₁ j _ h₂
    exact (sub_le_sub h₂.2 h₁.2).trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  · intro g i j
    exact (measurable_of_countable (fun a : PGL(d,K) => linearRep a (Pi.basisFun K (Fin d) j) i)).comp (hp g)
  · intro θ hθ
    apply (dust θ hθ).congr
    intro R; apply congrArg μ.real; ext x
    simp only [slabBad, E101OrdinaryWindow19.flatBad, Set.mem_ofPred_eq]
    apply exists_congr; intro W; apply and_congr_right; intro _
    apply Iff.of_eq
    apply congrArg (fun s : Finset ℕ => θ * R ≤ (s.card : ℝ))
    ext i; simp only [Finset.mem_filter]

/-- Global covariance, measurable in the *discrete* basis space; importantly the
linear maps are the section of the old quotientChange at the given location. -/
abbrev Global (p : Site → Ω → PGL(d,K)) : Prop :=
  ∃ S : Finset (FinitePlace K), ∃ b : Ω → Module.Basis (Fin d) K (Fin d → K), Measurable b ∧
    ∀ g : Site, ∀ᵐ x ∂μ, Away placeVal S ((b x).map (linearRep (p g x))) (b (g +ᵥ x))

end E101PhysicalChart21
