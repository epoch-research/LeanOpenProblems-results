import Submission.E101.Model.NormalizePartners
import Submission.E101.Model.NormalizeStrip

/-! # Unconditional finite sources over the given base

For one frozen scalar on each crop, count the partners in each receiving
strip. Reindex the *names*, not the witness flags. The packing bound pays
for the probability of nonempty crops; the base is never conditioned. -/
namespace E101.Model.Normalize
open Process Core E101.Bundle Stationary Radial MeasureTheory Finset Set Filter Function
open scoped Classical
noncomputable section

/-- Lower bound in one receiving strip, in the actual new lab. -/
private theorem received {x : Code} (V : NameLaw x) (g : Cell) {u w : Flag → ℝ} {a t : ℝ}
    (named : ∀ i j, x.same i j = true → w i = w j) (carry : ∀ i, a * u i = w (Code.moveFlag g i))
    (hf : (inUnit (Code.shift g x)).Finite) (J : Finset Flag) {M : ℕ} (hM : 0 < M)
    (hJ : ∀ i ∈ J, isRep x i ∧ |w i*t| ∈ Icc (1/(M:ℝ)) M) :
    ((J.filter (fun i => ⌊x.off i+x.vel i*(g.1:ℝ)⌋ = g.2)).card : ℝ) ≤
      ∑ i ∈ unitList (Code.shift g x), weight M (u i) (finite (a*t)) := by
  let H := J.filter fun i => ⌊x.off i+x.vel i*(g.1:ℝ)⌋ = g.2
  let re (i : Flag) := repOf (Code.shift g x) (Code.moveFlag (-g) i)
  let e := V.shiftRepEquiv g
  have pre (i : Rep x) : (e.symm i).val = re i := rfl
  have eqn (i : Rep x) : x.same (Code.moveFlag g (re i)) i = true := by
    simpa only [← pre i, Equiv.apply_symm_apply,e] using V.shiftRepEquiv_same g (e.symm i)
  have ho (i : Rep x) : (Code.shift g x).off (re i) = x.off i+x.vel i*(g.1:ℝ)-g.2 := by
    simpa only [← pre i,e,Equiv.apply_symm_apply] using V.shiftRepEquiv_off g (e.symm i)
  have rep {i : Flag} (h : i ∈ H) : isRep x i := (hJ _ (mem_filter.mp h).1).1
  have inj : InjOn re H := by
    intro i hi j hj he
    have eq : e.symm ⟨i,rep hi⟩ = e.symm ⟨j,rep hj⟩ := Subtype.ext he
    exact congrArg Subtype.val (e.symm.injective eq)
  have sub : H.image re ⊆ unitList (Code.shift g x) := by
    intro i hi; obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    apply (mem_unitList hf _).mpr
    refine ⟨(e.symm ⟨k,rep hk⟩).property,?_⟩
    rw [ho ⟨k,rep hk⟩]; obtain ⟨lo,hi⟩ := Int.floor_eq_iff.mp (mem_filter.mp hk).2
    constructor <;> linarith
  let f (j : Flag) := weight M (u j) (finite (a*t))
  have one (k : Flag) (hk : k ∈ H) : f (re k) = 1 := by
    have eq : u (re k)*(a*t) = w k*t := by
      rw [← named _ _ (eqn ⟨k,rep hk⟩),← carry]; ring
    exact (weight_finite ..).trans (eq ▸ bump_one (hJ _ (mem_filter.mp hk).1).2 hM)
  calc (H.card : ℝ) = ∑ k ∈ H, f (re k) := by simp [sum_eq_card_nsmul one]
       _ = ∑ j ∈ H.image re, f j := (sum_image inj).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (weight_mem ..).1)

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {r : ℕ}
  {F : ProfileFrame Ω r} {c : Ω → Vec r} {X : Ω → Code} {gap : ℝ}

/-- A different seed may be chosen for each window, not for each origin. -/
def frozenScore (L : LineScale μ F c) (U : Ω → C(Fiber ℝ,ℝ)) (s : Ω → ℝ) (g : Cell) (z : Ω) : ℝ :=
  U (g +ᵥ z) (L.radial.transport g z (finite (s z)))

theorem integrable_frozenScore [MeasurableConstVAdd Cell Ω] (erg : ErgodicLaw μ) (L : LineScale μ F c)
    {U : Ω → C(Fiber ℝ,ℝ)} (hU : Integrable U μ) {s : Ω → ℝ} (hs : Measurable s) (g : Cell) :
    Integrable (frozenScore L U s g) μ := by
  let _ := (pairInvariant_iff_z2 μ).mp erg.toPairInvariant
  have mp := measurePreserving_vadd (α := Ω) g μ
  have h := mp.integrable_comp_of_integrable hU
  have mf : Measurable fun z => finite (L.mult g z * s z) := continuous_finite.measurable.comp ((L.measurable g).mul hs)
  apply h.norm.mono' (continuous_eval.comp_aestronglyMeasurable (h.aestronglyMeasurable.prodMk
    (show AEStronglyMeasurable (fun z => L.radial.transport g z (finite (s z))) μ by simpa only [L.radial_finite] using mf.aestronglyMeasurable)))
  exact .of_forall fun z => (U (g +ᵥ z)).norm_coe_le_norm _

/-- A Carathéodory witness vanishing at zero and at both infinities. The
lower bound concerns actual finite-window integrals under the original law. -/
structure SourceWitness (L : LineScale μ F c) where
  test : Ω → C(Fiber ℝ,ℝ)
  integrable : Integrable test μ
  vanish : ∀ z x, unscale x = 0 → test z x = 0
  seed : ℕ → Ω → ℝ
  measurable_seed : ∀ n, Measurable (seed n)
  lower : ℝ
  positive : 0 < lower
  observed : ∀ᶠ n : ℕ in atTop, lower ≤
    rootMean (3*n) (fun g => ∫ z, frozenScore L test (seed n) g z ∂μ)

variable [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

theorem exists_sourceWitness (D : IsDrawing μ gap X) (hg : 0 < gap) (phys : F.Physical μ X)
    (hc : Measurable c) (nz : ∀ᵐ z ∂μ, c z ≠ 0) (inj : ∀ᵐ z ∂μ, Injective (F.synth z)) (L : LineScale μ F c) :
    Nonempty (SourceWitness L) := by
  let _ := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  obtain ⟨B⟩ := exists_bank D hg phys hc nz inj L
  obtain ⟨Q⟩ := exists_source B.drawing hg
  let w := reading F c
  let U := observer B.M B.Y w
  let s := B.seed Q
  have mw (i : Flag) : Measurable fun z => w z i := measurable_slot hc F _
  have hi : Integrable U μ := integrable_observer B.drawing mw B.M
  have ms n : Measurable (s n) := B.measurable_seed Q mw n
  let f n g := frozenScore L U (s n) g
  have hI n g : Integrable (f n g) μ := integrable_frozenScore D.erg L hi (ms n) g
  have finiteAt (g : Cell) := (measurePreserving_vadd g μ).quasiMeasurePreserving.ae (ae_unit_finite B.drawing)
  have point : ∀ᵐ z ∂μ, ∀ n, (Q.θ/4)*((Q.cells n z).card:ℝ) ≤ ∑ g ∈ rootWindow (3*n), f n g z := by
    filter_upwards [B.partners Q,B.drawing.valid,B.named,ae_all_iff.mpr B.drawing.equivariant,
      ae_all_iff.mpr finiteAt,L.read_shift (L.slopes D phys hc)] with z partners v named hx hf carry n
    by_cases hon : (Q.cells n z).Nonempty
    · obtain ⟨J,degree,good⟩ := partners n hon
      have hit (g : Cell) : ((J.filter (fun i => ⌊(B.Y z).off i+(B.Y z).vel i*(g.1:ℝ)⌋ = g.2)).card : ℝ) ≤ f n g z := by
        change _ ≤ observer B.M B.Y w (g +ᵥ z) (L.radial.transport g z (finite (s n z)))
        rw [observer_apply,L.radial_finite,hx]
        exact received v.nameLaw g (named · ·) (carry g) (hx g ▸ hf g) J B.pos (fun i h => ⟨(good i h).1,(good i h).2.2⟩)
      have lower : (n:ℝ)*J.card ≤ ∑ g ∈ rootWindow (3*n), f n g z := by
        apply le_trans _ (sum_le_sum (fun g _ => hit g)); exact_mod_cast tubes (B.Y z) J (fun i h => (good i h).2.1)
      have pack : ((Q.cells n z).card : ℝ) ≤ (2*(n:ℝ))^2 := by
        have h := Finset.card_le_card ((Q.sub_liveRows n z).trans (filter_subset ..)); rw [card_square] at h; exact_mod_cast h
      nlinarith only [lower,mul_le_mul_of_nonneg_left degree n.cast_nonneg,mul_le_mul_of_nonneg_left pack Q.θ_pos.le]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hon,Finset.card_empty,Nat.cast_zero,mul_zero]
      exact sum_nonneg fun g _ => (observer_mem ..).1
  let A := ∫ z, liveAtZero (B.Y z) ∂μ
  have pos : 0 < A := B.drawing.active
  have hθ := Q.θ_pos
  refine ⟨⟨U,hi,?_,s,ms,Q.θ*A/882,by positivity,?_⟩⟩
  · intro z x hx; rcases finite_or_boundary x with ⟨t,rfl⟩ | ⟨e,rfl⟩
    · rw [unscale_finite] at hx; rw [hx]; exact observer_origin ..
    · exact observer_boundary ..
  · filter_upwards [Q.expected,eventually_ge_atTop 1] with n hn hn₁
    have hc' := integrable_card (μ := μ) (Q.measurable_cells n) (fun z =>
      Finset.card_le_card ((Q.sub_liveRows n z).trans (filter_subset ..)))
    have dom := integral_mono_ae (hc'.const_mul (Q.θ/4)) (integrable_finsetSum _ fun g _ => hI n g) (point.mono fun z hz => hz n)
    rw [integral_const_mul,integral_finsetSum _ (fun g _ => hI n g)] at dom
    have win : ((rootWindow (3*n)).card:ℝ) ≤ 49*(3*(n:ℝ))^2 := by exact_mod_cast (rootWindow_card_bounds (L := 3*n) (by omega)).2
    apply (le_div_iff₀ (Nat.cast_pos.mpr (rootWindow_nonempty _).card_pos)).mpr
    change (2*A)*(n:ℝ)^2 ≤ _ at hn
    calc (Q.θ*A/882) * ((rootWindow (3*n)).card:ℝ) ≤ _ := mul_le_mul_of_nonneg_left win (by positivity)
         _ = (Q.θ/4)*((2*A)*(n:ℝ)^2) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left hn (by positivity)).trans dom

end
end E101.Model.Normalize
