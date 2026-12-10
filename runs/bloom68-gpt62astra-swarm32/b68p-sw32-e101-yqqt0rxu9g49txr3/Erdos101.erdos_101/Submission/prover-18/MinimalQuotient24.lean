import Submission.MaxFlat24
import Submission.QuotientChart24

/-! The arithmetic minimal quotient in a single standard countable encoding.
No choice of a largest extension in a universe of all systems, or compactness
assumption on the countable discrete set of rational flats, is needed. -/
noncomputable section
namespace E101Minimal24
open E101MaxFlat24 E101QuotChart24 Matrix.ProjGenLinGroup Set Function MeasureTheory Filter
open scoped MatrixGroups Pointwise

variable {K ι G X : Type*} [Field K] [Countable K] [Fintype ι] [DecidableEq ι] [MeasurableSpace X]
local notation "V" => ι → K
local notation "Q" n:max => Fin n → K

-- All rational values in this file carry their discrete σ-algebras.
scoped instance flatMeas (K ι : Type*) [Field K] : MeasurableSpace (Submodule K (ι → K)) := ⊤
scoped instance flatSingles (K ι : Type*) [Field K] : MeasurableSingletonClass (Submodule K (ι → K)) := ⟨fun _ => trivial⟩
scoped instance countFlat (K ι : Type*) [Field K] [Countable K] [Fintype ι] : Countable (Submodule K (ι → K)) :=
  countable_flats
scoped instance countFlatD (K ι : Type*) [Field K] [Countable K] [Fintype ι] (d : ℕ) : Countable (Flat K ι d) :=
  Subtype.val_injective.countable
scoped instance pglMeas (K ι : Type*) [Field K] [Fintype ι] [DecidableEq ι] : MeasurableSpace (PGL(ι,K)) := ⊤
scoped instance pglSingles (K ι : Type*) [Field K] [Fintype ι] [DecidableEq ι] : MeasurableSingletonClass (PGL(ι,K)) := ⟨fun _ => trivial⟩
scoped instance countGL (K ι : Type*) [Field K] [Countable K] [Fintype ι] [DecidableEq ι] : Countable (GL ι K) := by
  let : Countable (Matrix ι ι K) := inferInstanceAs (Countable (ι → ι → K))
  exact (Units.val_injective (α := Matrix ι ι K)).countable
scoped instance countPG (K ι : Type*) [Field K] [Countable K] [Fintype ι] [DecidableEq ι] : Countable PGL(ι,K) :=
  mk_surjective.countable

private lemma act_measurable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Countable A] [MeasurableSingletonClass A] [Countable B] [MeasurableSingletonClass B] [SMul A B]
    {g : Ω → A} {b : Ω → B} (hg : Measurable g) (hb : Measurable b) : Measurable (fun z => g z • b z) :=
  (measurable_of_countable (fun z : A × B => z.1 • z.2)).comp (hg.prodMk hb)

variable (T : G → X → X) (M : G → X → PGL(ι,K))

def step (g : G) (z : X × Submodule K V) : X × Submodule K V := (T g z.1, M g z.1 • z.2)

def qStep (d : ℕ) (g : G) (z : X × Flat K ι d) : X × Flat K ι d := (T g z.1, M g z.1 • z.2)

def quotientChange {d : ℕ} (g : G) (z : X × Flat K ι d) : PGL(d,K) := pChange (M g z.1) z.2

def testStep (d : ℕ) (g : G) (z : (X × Flat K ι d) × Submodule K (Q d)) : (X × Flat K ι d) × Submodule K (Q d) :=
    (qStep T M d g z.1, quotientChange M g z.1 • z.2)

set_option maxHeartbeats 800000
lemma quotientChange_measurable {d : ℕ} (g : G) (hM : Measurable (M g)) : Measurable (quotientChange (d := d) M g) := by
  have h1 : Measurable (fun z : PGL(ι,K) × Flat K ι d => pChange z.1 z.2) := measurable_of_countable _
  have h2 : Measurable (fun z : X × Flat K ι d => (M g z.1, z.2)) := (hM.comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun z : PGL(ι,K) × Flat K ι d => pChange z.1 z.2) ∘ (fun z : X × Flat K ι d => (M g z.1, z.2)))
  exact h1.comp h2

lemma qStep_measurable (d : ℕ) (g : G) (hT : Measurable (T g)) (hM : Measurable (M g)) : Measurable (qStep T M d g) :=
  (hT.comp measurable_fst).prodMk (act_measurable (hM.comp measurable_fst) measurable_snd)

lemma testStep_measurable (d : ℕ) (g : G) (hT : Measurable (T g)) (hM : Measurable (M g)) : Measurable (testStep T M d g) :=
  ((qStep_measurable _ _ d g hT hM).comp measurable_fst).prodMk <|
    act_measurable ((quotientChange_measurable M g hM).comp measurable_fst) measurable_snd

/-- Given *just* an ergodic probability base and a countable-field projective
chart transport, there is a stationary joining carrying a proper subspace of
constant codimension `d>0`. In the resulting *k^d*-chart no stationary proper
nonzero subspace can occur, even on any further stationary extension. The last
conclusion does not require the chosen flat law `η` to be ergodic, so one can
also freely replace it by an ergodic component with the same base marginal. -/
theorem exists_minimal_quotient [Nonempty ι] (μ : Measure X) [IsProbabilityMeasure μ]
    (he : JointErgodic μ T) (hT : ∀ g, MeasurePreserving (T g) μ μ) (hM : ∀ g, Measurable (M g)) :
    ∃ (d : ℕ) (_ : 0 < d) (η : Measure (X × Flat K ι d)), IsLift μ (qStep T M d) η ∧
      ∀ (ξ : Measure ((X × Flat K ι d) × Submodule K (Q d))) [IsProbabilityMeasure ξ],
        ξ.map (fun z => z.1.1) = μ → (∀ g, MeasurePreserving (testStep T M d g) ξ ξ) →
        ∀ᵐ z ∂ξ, z.2 = ⊥ ∨ z.2 = ⊤ := by
  classical
  let rank (W : Submodule K V) := Module.finrank K W
  let codim (W : Submodule K V) := Module.finrank K (V ⧸ W)
  have rank_add (W) : codim W + rank W = Module.finrank K V := W.finrank_quotient_add_finrank
  have ru (g : G) (z : X × Submodule K V) : rank (step T M g z).2 = rank z.2 := rank_action _ _
  have cu (g : PGL(ι,K)) (W : Submodule K V) : codim (g • W) = codim W := by
    have he := rank_action g W; change rank (g • W) = rank W at he
    have := rank_add (g • W); have := rank_add W; omega
  have hstep (g : G) : Measurable (step T M g) :=
    ((hT g).measurable.comp measurable_fst).prodMk (act_measurable ((hM g).comp measurable_fst) measurable_snd)
  obtain ⟨j, ν, hν, hνr, hmax⟩ := exists_maxRank rank (fun W => W ≠ ⊤) he hT (step T M) hstep (fun _ => rfl)
    (measurable_of_countable _) ((Set.to_countable _).measurableSet) ru
    (fun _ _ => not_congr (map_top_iff _ _)) (fun W _ => W.finrank_le) ⊥ bot_ne_top (by intro g x; dsimp [step]; obtain ⟨L,hL⟩ := mk_surjective (M g x); rw [← hL, mk_smul_flat, Submodule.map_bot])
  have : IsProbabilityMeasure ν := hν.1
  obtain ⟨z₀, hz₀⟩ := hνr.exists
  obtain ⟨hproper₀, hr₀⟩ := hz₀
  let d := codim z₀.2
  have hd : 0 < d := by
    have hr := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hproper₀)
    rw [finrank_top] at hr
    change rank z₀.2 < Module.finrank K V at hr
    have := rank_add z₀.2; dsimp only [d]; omega
  have codim_iff (W : Submodule K V) : codim W = d ↔ rank W = j := by
    have h₁ := rank_add W; have h₂ := rank_add z₀.2; dsimp only [d]; omega
  let decode (W : Submodule K V) : Flat K ι d := if h : codim W = d then ⟨W,h⟩ else ⟨z₀.2,rfl⟩
  have hdec (W : Submodule K V) (h : codim W = d) : (decode W).1 = W := by simp [decode,h]
  let toQ (z : X × Submodule K V) := (z.1, decode z.2)
  have hq : Measurable toQ := measurable_fst.prodMk ((measurable_of_countable decode).comp measurable_snd)
  have hqcov (g : G) : qStep T M d g ∘ toQ =ᵐ[ν] toQ ∘ step T M g := by
    filter_upwards [hνr] with z hz
    have hdW := (codim_iff z.2).mpr hz.2
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    change (M g z.1 • decode z.2).1 = (decode (M g z.1 • z.2)).1
    rw [flat_smul_val, hdec _ hdW, hdec _ ((cu _ _).trans hdW)]
  refine ⟨d, hd, ν.map toQ, ⟨Measure.isProbabilityMeasure_map hq.aemeasurable, ?_, fun g => push_preserving (hν.2.2 g) hq (qStep_measurable _ _ _ _ (hT g).measurable (hM g)) (hqcov g)⟩, ?_⟩
  · rw [Measure.map_map measurable_fst hq]; exact hν.2.1
  · intro ξ hpro hμ hξ
    let Y := (X × Flat K ι d) × Submodule K (Q d)
    let shadow (z : Y) := (z.1.1, pre z.1.2 z.2)
    have h1 : Measurable (fun t : Flat K ι d × Submodule K (Q d) => pre t.1 t.2) := measurable_of_countable _
    have h2 : Measurable (fun z : Y => (z.1.2, z.2)) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hs : Measurable shadow := by
      apply Measurable.prodMk (measurable_fst.comp measurable_fst)
      change Measurable ((fun t : Flat K ι d × Submodule K (Q d) => pre t.1 t.2) ∘ (fun z : Y => (z.1.2, z.2)))
      exact h1.comp h2
    have hl : IsLift μ (step T M) (ξ.map shadow) := by
      refine ⟨Measure.isProbabilityMeasure_map hs.aemeasurable, ?_, ?_⟩
      · rw [Measure.map_map measurable_fst hs]; exact hμ
      · intro g; apply push_preserving (hξ g) hs (hstep g)
        exact ae_of_all _ fun z => Prod.ext rfl (pre_action (M g z.1.1) z.1.2 z.2).symm
    have hh := hmax hl
    have hp : MeasurePreserving shadow ξ (ξ.map shadow) := ⟨hs, rfl⟩
    filter_upwards [hp.quasiMeasurePreserving.ae hh] with z hz
    by_cases htop : z.2 = ⊤
    · exact Or.inr htop
    left
    have hpre : pre z.1.2 z.2 ≠ ⊤ := mt (pre_eq_top_iff _ _).mp htop
    have hb : rank (pre z.1.2 z.2) ≤ j := hz hpre
    apply (pre_eq_self_iff z.1.2 z.2).mp
    symm
    apply eq_of_le_of_not_lt (le_pre _ _)
    intro hlt
    have hgt := Submodule.finrank_lt_finrank_of_lt hlt
    have hcs : rank z.1.2.1 = j := (codim_iff _).mp z.1.2.2
    change rank z.1.2.1 < rank (pre z.1.2 z.2) at hgt
    omega

#print axioms exists_minimal_quotient
end E101Minimal24
