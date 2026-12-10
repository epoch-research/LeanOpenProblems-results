import Submission.E101.Field.PeriodsCamera

/-! # Role readings and scalar numerators

Permuting the four slots does not change which witnessed comparisons
exist. Translation changes the lab intercept, not the signed speed gain.
At a named row the normalized coefficient is a countably valued Borel
observable on the good locus (including for base-dependent selectors).
-/
namespace E101.Periods
open Process Module Submodule Gauge MeasureTheory
noncomputable section
variable {W S : Type*} {K : Subfield ℝ}

theorem rowEdges_reorder (L : S → Fin 4 → W) (σ : S → Equiv.Perm (Fin 4)) : rowEdges (fun p j => L p (σ p j)) = rowEdges L := by
  funext i j k; apply propext
  constructor
  · rintro ⟨p,a,b,d,hab,had,hbd,hi,hj,hk⟩
    exact ⟨p,σ p a,σ p b,σ p d,(σ p).injective.ne hab,(σ p).injective.ne had,(σ p).injective.ne hbd,hi,hj,hk⟩
  · rintro ⟨p,a,b,d,hab,had,hbd,hi,hj,hk⟩
    refine ⟨p,(σ p).symm a,(σ p).symm b,(σ p).symm d,(σ p).symm.injective.ne hab,(σ p).symm.injective.ne had,
      (σ p).symm.injective.ne hbd,?_,?_,?_⟩ <;> simpa only [Equiv.apply_symm_apply]

/-- The simultaneous period condition is itself a Borel base test on a
countable named graph; there is no projection over choices of real units. -/
theorem measurable_closedIn {Ω : Type*} [MeasurableSpace Ω] [Countable W] [Countable K]
    {G : Ω → Edges W} {v : Ω → W → ℝ} (hG : ∀ i j k, Measurable fun z => G z i j k)
    (hv : ∀ i, Measurable fun z => v z i) : Measurable fun z => ClosedIn K (G z) (v z) := by
  have (n : ℕ) : Countable (Critical.ComparisonCycle W n) := Function.Injective.countable
    (f := fun c : Critical.ComparisonCycle W n => (c.wire,c.third)) (by rintro ⟨a,b⟩ ⟨c,d⟩ h; cases h; rfl)
  have hK : (K : Set ℝ).Countable := ‹Countable K›
  refine Measurable.forall fun n => .forall fun c : Critical.ComparisonCycle W n => (Measurable.forall fun e => hG (c.wire e) (c.target e) (c.third e)).imp ?_
  apply measurableSet_setOfPred.mp
  have H : Measurable fun z => c.period (v z) := Finset.measurable_prod _ fun e _ =>
    ((hv (c.wire e)).sub (hv (c.third e))).div ((hv (c.target e)).sub (hv (c.third e)))
  exact hK.measurableSet.preimage H

namespace CodeGraph
local instance : BorelSpace Code := by
  let : BorelSpace (Cell → Tile) := inferInstance
  exact Prod.borelSpace

/-- Total real reading, also on codes on which the critical hypothesis fails. -/
def roleCoeff (z : Base) (p : Cell) (a b d : Role) := coeff z.1.vel (u z) (label z.1 p a) (label z.1 p b) (label z.1 p d)

theorem measurable_roleCoeff (p : Cell) (a b d : Role) : Measurable fun z => roleCoeff z p a b d := by
  have v := measurable_at_label (fun z => z.1.vel) (fun i => (Code.continuous_vel i).measurable.comp measurable_fst) p
  have U := measurable_at_label u measurable_u p
  exact ((((v a).sub (v d)).div ((v b).sub (v d))).mul (U a)).div (U b)

/-- On any Borel-parametrized good family, the *typed* `Kˣ` reading is
measurable even for the discrete σ-algebra. No measurable choice of a
critical certificate is needed. -/
theorem measurable_unit_read {Ω : Type*} [MeasurableSpace Ω] [Countable K] [MeasurableSpace Kˣ]
    (z : Ω → Base) (hz : Measurable z) (p : Cell) (a b d : Role) (c : Ω → Kˣ)
    (hc : ∀ ω, ((c ω : K) : ℝ) = roleCoeff (z ω) p a b d) : Measurable c := by
  have : Countable Kˣ := Function.Injective.countable (f := (Units.val : Kˣ → K)) Units.val_injective
  apply measurable_to_countable'; intro k
  have eqn : c ⁻¹' {k} = {ω | roleCoeff (z ω) p a b d = ((k : K) : ℝ)} := by
    ext ω; change c ω = k ↔ roleCoeff (z ω) p a b d = ((k : K) : ℝ); rw [← hc]; exact ⟨fun h => congrArg (fun w : Kˣ => ((w : K) : ℝ)) h,fun h => Units.ext (Subtype.ext h)⟩
  rw [eqn]; exact (((measurable_roleCoeff ..).comp hz).eq_const _).setOf

theorem shift_gain {x : Code} (V : NameLaw x) (g : Cell) (i j k : Flag) :
    gain (Code.shift g x).vel i j k = gain x.vel (old g x i) (old g x j) (old g x k) := by simp only [gain,old_vel V]

/-- The **common** scalar indexed by a wire: evaluate the comparison of labs
at its new component's least representative, not at that wire itself. -/
def componentFactor (g : Cell) (z : Base) (i : Flag) : ℝ := factor g z (ref (reroot g z) i)

theorem componentFactor_eq {z : Base} {g : Cell} {i j : Flag} (h : Connected (edges (reroot g z)) i j) :
    componentFactor g z i = componentFactor g z j := congrArg (factor g z) (root_eq_of_connected _ (rowEdges_symm _) h)

theorem measurable_componentFactor (g : Cell) (i : Flag) : Measurable fun z => componentFactor g z i := by
  have hf := measurable_from_prod_countable_left (f := fun p : Base × Flag => factor g p.1 p.2) (measurable_factor g)
  have hr : Measurable (fun z : Base => ref (reroot g z) i) := (measurable_ref i).comp (measurable_reroot g)
  change Measurable ((fun p : Base × Flag => factor g p.1 p.2) ∘ (fun z => (z,ref (reroot g z) i)))
  exact hf.comp (measurable_id.prodMk hr)

/-- The residual scalar is a Borel real reading, positive and in the public
field. Both the shifted name lookup and the reference lookup may vary. -/
theorem measurable_componentRatio (g : Cell) (i : Flag) :
    Measurable fun z => factor g z i / componentFactor g z i := (measurable_factor g i).div (measurable_componentFactor g i)

theorem componentRatio_public {z : Base} {gap : ℝ} (V : Valid gap z.1) (hg : 0 < gap)
    (hc : ClosedIn K (edges z) z.1.vel) (g : Cell) (i : Flag) :
    0 < factor g z i / componentFactor g z i ∧ factor g z i / componentFactor g z i ∈ K :=
  ⟨div_pos (factor_pos V hg g i) (factor_pos V hg g _),factor_ratio V hg hc g (root_connected _ _ i)⟩

end CodeGraph

/-- A common scalar numerator space for **all three** coordinates of the
unprojected homogeneous columns. Per-coordinate bounds omit the factor 3.
This does not assert any such linear bound for the quotients `h` and `v`. -/
theorem numerator_rank (X : W → Col) [FiniteDimensional K (NameSpan K X)] :
    let A := span K (Set.range fun t : W × Fin 3 => X t.1 t.2)
    FiniteDimensional K A ∧ finrank K A ≤ 3*finrank K (NameSpan K X) := by
  let m := finrank K (NameSpan K X)
  let B := finBasis K (NameSpan K X)
  let f (t : Fin 3 × Fin m) : ℝ := (B t.2).val t.1
  let U := span K (Set.range f)
  have hU := Module.Finite.span_of_finite K (Set.finite_range f)
  have h : span K (Set.range fun t : W × Fin 3 => X t.1 t.2) ≤ U := by
    apply span_le.mpr; rintro _ ⟨⟨i,d⟩,rfl⟩
    have he := congrFun (cameraMatrix_read B i) d
    change (∑ j, f (d,j) * (B.repr (upstairs K X i) j : ℝ)) = X i d at he
    change X i d ∈ U
    rw [← he]; apply sum_mem; intro j _
    rw [mul_comm]; exact U.smul_mem (B.repr (upstairs K X i) j) (subset_span ⟨(d,j),rfl⟩)
  refine ⟨Submodule.finiteDimensional_of_le h,(finrank_mono h).trans ((finrank_range_le_card f).trans ?_)⟩
  simp [m]

end
end E101.Periods
