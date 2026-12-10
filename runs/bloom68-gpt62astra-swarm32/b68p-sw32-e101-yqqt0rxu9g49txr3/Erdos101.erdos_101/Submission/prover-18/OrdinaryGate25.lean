import Submission.OrdinaryRows25
import Submission.RosterSelect1

/-! # Eventual positivity of feasible finite-window tests
No measurable choice of a bad global velocity is needed, nor is measurability
of the set on which such a bad velocity exists assumed.
-/

namespace Erdos101.OrdinaryGate25

open Erdos101.Ordinary29 Erdos101.OrdinaryRows25 Erdos101.WindowClip25
open Erdos101.ModelResidual MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

variable {Ω Γ J : Type*} [MeasurableSpace Ω]

/-- A failure set need not be known measurable. Bad outcomes eventually belonging
to an event sequence nevertheless force positive tail masses for that sequence. -/
theorem persistent_mass {μ : Measure Ω} {good : Ω → Prop} {E : ℕ → Set Ω}
    (hfail : ¬∀ᵐ x ∂μ, good x)
    (hpersist : ∀ᵐ x ∂μ, ¬good x → ∀ᶠ n in atTop, x ∈ E n) :
    ∃ T : ℕ, 0 < μ {x | ∀ n ≥ T, x ∈ E n} := by
  classical
  by_contra! h
  have hall : ∀ᵐ x ∂μ, ∀ T : ℕ, ¬∀ n ≥ T, x ∈ E n := by
    apply ae_all_iff.2; intro T
    simpa only [ae_iff,not_not] using (nonpos_iff_eq_zero.mp (h T))
  apply hfail
  filter_upwards [hall,hpersist] with x hx hxe
  by_contra hnot
  obtain ⟨N,hn⟩ := eventually_atTop.1 (hxe hnot)
  exact hx N hn

/-- The lower bound is on a single Borel common subevent of all sufficiently
late flags. This is stronger than a separate positive limsup subsequence. -/
theorem uniform_mass {μ : Measure Ω} [IsProbabilityMeasure μ] {good : Ω → Prop} {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hfail : ¬∀ᵐ x ∂μ, good x)
    (hpersist : ∀ᵐ x ∂μ, ¬good x → ∀ᶠ n in atTop, x ∈ E n) :
    ∃ (T : ℕ) (A : Set Ω), MeasurableSet A ∧ 0 < μ.real A ∧
      ∀ n ≥ T, A ⊆ E n ∧ μ.real A ≤ μ.real (E n) := by
  obtain ⟨T,hT⟩ := persistent_mass hfail hpersist
  refine ⟨T, {x | ∀ n ≥ T, x ∈ E n},?_,ENNReal.toReal_pos hT.ne' (measure_ne_top _ _),?_⟩
  · refine Measurable.setOf ?_
    exact Measurable.forall fun k => Measurable.forall fun _h : T ≤ k => measurableSet_setOfPred.mp (hE k)
  · intro n hn
    have incl : {x | ∀ n ≥ T, x ∈ E n} ⊆ E n := fun _ h => h n hn
    exact ⟨incl,measureReal_mono incl⟩

/-- A test success for a full-name velocity. The cap constraint is imposed
on all labels, including dummies, but only the retained true roster is tested. -/
def Admits (D : Layout Ω) (W : Ω → Finset ℕ) (q : Ω → ℕ → J → ℝ) (R : Ω → ℝ)
    (K : ℝ) (x : Ω) := ∃ z : ℕ → ℝ × ℝ, Fits D W q R x z ∧
      (∀ i, i ∉ W x → z i = 0) ∧ (∑ i ∈ W x, ((z i).1^2+(z i).2^2)) = R x ∧
      ∀ i, weight z i ≤ K

variable [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace Ω] [AddAction Γ Ω]
variable {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel v P)

def Complete (q : Ω → ℕ → J → ℝ) (x : Ω) := ∀ w : O.layout.line x → ℝ × ℝ,
    Flex (geometry O x) w → w ∈ LinearMap.range (model (geometry O x) (q x ∘ Subtype.val))

/-- One obstruction roster is chosen *before* the sequence of raw measurable
windows: a nonmodel tangent forces eventual compact feasibility. In particular
the windows need not be nested and the velocities need not be jointly chosen. -/
theorem eventually_admits [Fintype J] {q : Ω → ℕ → J → ℝ} {x : Ω}
    {a C ρ : ℝ} {R : ℕ → ℝ} {W : ℕ → Ω → Finset ℕ}
    (hR : ∀ᶠ n in atTop, 0 < R n) (ha : 0 < a) (hC : 0 ≤ C) (hρ : 0 < ρ) (hsmall : 4*a*(2*|O.M|) ≤ 1)
    (hstrip : ∀ᶠ n in atTop, ∃ S : Strip (geometry O x) (R n) a C ρ, W n x = names O S.keep)
    (hfixed : ∀ i : O.layout.line x, ∀ᶠ n in atTop, i.val ∈ W n x)
    (hQ : AffineLift (geometry O x) (q x ∘ Subtype.val)) (hbad : ¬Complete O q x) :
    ∀ᶠ n in atTop, Admits O.layout (W n) q (fun _ => R n) (coordBound a O.Δ (2*|O.M|) C ρ) x := by
  classical
  unfold Complete at hbad; push Not at hbad
  obtain ⟨w,hw,hnot⟩ := hbad
  obtain ⟨F,_,_,hsetup⟩ := finite_normalization hnot
  have hail := F.eventually_all.2 (fun i _ => hfixed i)
  filter_upwards [hR,hstrip,hail] with n hn ⟨S,hW⟩ hFn
  have hFS : F ⊆ S.keep := fun i hi => (coe_mem_names O i).1 (hW ▸ hFn i hi)
  have H := hsetup _ hFS _ hn
  let zi := normalizedArray (model (geometry O x) (q x ∘ Subtype.val)) w S.keep (R n)
  let z := activate O (extendArray S.keep zi)
  have hfz : ScaledFlex (geometry O x) S.keep (R n) (extendArray S.keep zi) :=
    scaledFlex_of_correction _ H hw (model_flex _ hQ)
  have hfit : Fits O.layout (W n) q (fun _ => R n) x z := by
    apply (fits_iff_active O hW z).2; simp only [z,activate_comp]
    exact ⟨hfz,ModelRows25.rowsZero_of_arraySpec (geometry O x) _ S.keep _ H hn.ne' LinearMap.id⟩
  have hzero (i : ℕ) (hi : i ∉ W n x) : z i = 0 := by
    rw [hW] at hi
    by_cases hei : i ∈ O.layout.line x
    · have hns : (⟨i,hei⟩ : O.layout.line x) ∉ S.keep := fun he => hi ((coe_mem_names O _).2 he)
      simp [z,activate,hei,extend_notMem _ _ hns]
    · simp [z,activate,hei]
  have hen : (∑ i ∈ W n x, ((z i).1^2+(z i).2^2)) = R n := by
    rw [hW,energy_names]; simpa [z] using extend_energy H
  refine ⟨z,hfit,hzero,hen,?_⟩
  intro i; by_cases hi : i ∈ W n x
  · exact bound_fit O S hW hfit hen.le hn ha hC hρ hsmall i hi
  · simp only [weight,hzero _ hi,Prod.fst_zero,Prod.snd_zero,abs_zero,zero_add]
    have hg := O.gap_pos; unfold coordBound hitBound; positivity


/-- Compact success in the exact selector space. Coordinatewise bounds are used
for the box; the sufficient geometric `weight` bound is its stronger L¹ version. -/
def Feasible (D : Layout Ω) (W : Ω → Finset ℕ) (q : Ω → ℕ → J → ℝ) (R : Ω → ℝ)
    (K : ℝ) (x : Ω) := ∃ r : E101RosterSelect1.Mark ℕ K,
      E101RosterSelect1.Fits W (OrdinaryRows25.row D W q R) R x r

def boxOf {K : ℝ} (z : ℕ → ℝ × ℝ) (h : ∀ j, weight z j ≤ K) : E101RosterSelect1.Mark ℕ K := fun j =>
  (⟨(z j).1,abs_le.mp <| (le_add_of_nonneg_right <| abs_nonneg (z j).2).trans (h j)⟩,
   ⟨(z j).2,abs_le.mp <| (le_add_of_nonneg_left <| abs_nonneg (z j).1).trans (h j)⟩)

@[simp] theorem read_boxOf {K : ℝ} (z : ℕ → ℝ × ℝ) (h : ∀ i, weight z i ≤ K) :
    E101RosterSelect1.read (boxOf z h) = z := rfl

omit [StandardBorelSpace Ω] in
theorem feasible_of_admits {D : Layout Ω} {W : Ω → Finset ℕ} {q : Ω → ℕ → J → ℝ} {R : Ω → ℝ}
    {K : ℝ} {x : Ω} (h : Admits D W q R K x) : Feasible D W q R K x := by
  obtain ⟨z,hfit,hzero,hen,hK⟩ := h
  refine ⟨boxOf z hK,hzero,?_,hfit⟩
  simpa only [E101RosterSelect1.energy,E101RosterSelect1.dprod,read_boxOf,sq] using hen

/-- Actual sample flag+box mark ready for stable local limits. A preexisting
Borel quality event may gate it (e.g. small exception count and bounded extent).
Off the flag the *entire* output array is zero. -/
structure Selection (D : Layout Ω) (W : Ω → Finset ℕ) (q : Ω → ℕ → J → ℝ) (R : Ω → ℝ)
    (K : ℝ) (good : Set Ω) where
  flag : Set Ω
  z : Ω → E101RosterSelect1.Mark ℕ K
  meas_flag : MeasurableSet flag
  meas_z : Measurable z
  mem_iff (x : Ω) : x ∈ flag ↔ x ∈ good ∧ Feasible D W q R K x
  fits (x) : Fits D W q R x (E101RosterSelect1.read (z x))
  energy (x) (hx : x ∈ flag) : (∑ i ∈ W x, ((E101RosterSelect1.read (z x) i).1^2+
    (E101RosterSelect1.read (z x) i).2^2)) = R x
  support (x i) : i ∉ W x → E101RosterSelect1.read (z x) i = 0
  off (x) : x ∉ flag → ∀ i, E101RosterSelect1.read (z x) i = 0

noncomputable def selection [Countable J] (D : Layout Ω) {W : Ω → Finset ℕ} {q : Ω → ℕ → J → ℝ} {R : Ω → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (hW : Measurable W) (hq : ∀ i j, Measurable (fun x => q x i j))
    (hR : Measurable R) {good : Set Ω} (hgood : MeasurableSet good) : Selection D W q R K good := by
  classical
  have sel := E101RosterSelect1.select_fit hK W (fun i => hW (measurableSet_mem_finset i))
    (OrdinaryRows25.row D W q R) (OrdinaryRows25.measurable_row D hW hq hR) R hR
  let A := good ∩ {x | Feasible D W q R K x}
  have hA : MeasurableSet A := hgood.inter sel.1
  let g := sel.2.choose
  have hg := sel.2.choose_spec
  let o := E101RosterSelect1.zeroMark ℕ hK
  let z := A.piecewise g (fun _ => o)
  have hoff (x : Ω) (hx : x ∉ A) : z x = o := Set.piecewise_eq_of_notMem _ _ _ hx
  have hon (x : Ω) (hx : x ∈ A) : E101RosterSelect1.Fits W (OrdinaryRows25.row D W q R) R x (z x) := by
    rw [show z x = g x from Set.piecewise_eq_of_mem _ _ _ hx]
    exact hg.2.1 x hx.2
  refine ⟨A,z,hA,hg.1.piecewise hA measurable_const,(fun _ => Iff.rfl),?_,?_,?_,?_⟩
  · intro x; by_cases hx : x ∈ A
    · exact (hon x hx).2.2
    · intro t; rw [hoff _ hx]
      simp [o,E101RosterSelect1.zeroMark,E101RosterSelect1.read]
  · intro x hx; simpa only [E101RosterSelect1.energy,E101RosterSelect1.dprod,sq] using (hon x hx).2.1
  · intro x i h; by_cases hx : x ∈ A
    · exact (hon _ hx).1 i h
    · rw [hoff _ hx]; rfl
  · intro x hx i; rw [hoff _ hx]; rfl

omit [StandardBorelSpace Ω] in
theorem Selection.mem_of_admits {D : Layout Ω} {W : Ω → Finset ℕ} {q : Ω → ℕ → J → ℝ} {R : Ω → ℝ}
    {K : ℝ} {good : Set Ω} (T : Selection D W q R K good) {x : Ω} (hx : x ∈ good) (h : Admits D W q R K x) :
    x ∈ T.flag := (T.mem_iff x).2 ⟨hx,feasible_of_admits h⟩

/-- Positive persistent compact-selector mass from a non-negligible failure of
unrestricted velocity classification, without measurable global tangent arrays.
Only almost-sure eventual strip quality / retention / additional gates are used.
The geometry and row tests in the conclusion are actual `OrdinaryModel` reads. -/
theorem flag_mass_of_failure [Fintype J] {q : Ω → ℕ → J → ℝ} {a C ρ : ℝ}
    {R : ℕ → ℝ} {W : ℕ → Ω → Finset ℕ} {good : ℕ → Set Ω}
    (T : ∀ n, Selection O.layout (W n) q (fun _ => R n) (coordBound a O.Δ (2*|O.M|) C ρ) (good n))
    (hR : ∀ᶠ n in atTop, 0 < R n) (ha : 0 < a) (hC : 0 ≤ C) (hρ : 0 < ρ) (hsmall : 4*a*(2*|O.M|) ≤ 1)
    (hstrip : ∀ᵐ x ∂P, ∀ᶠ n in atTop, ∃ S : Strip (geometry O x) (R n) a C ρ, W n x = names O S.keep)
    (hfix : ∀ᵐ x ∂P, ∀ i : O.layout.line x, ∀ᶠ n in atTop, i.val ∈ W n x)
    (hQ : ∀ᵐ x ∂P, AffineLift (geometry O x) (q x ∘ Subtype.val)) (hcut : ∀ᵐ x ∂P, ∀ᶠ n in atTop, x ∈ good n)
    (hfail : ¬ ∀ᵐ x ∂P, Complete O q x) :
    ∃ N : ℕ, ∃ A : Set Ω, MeasurableSet A ∧ 0 < P.real A ∧ ∀ n ≥ N, A ⊆ (T n).flag ∧ P.real A ≤ P.real (T n).flag := by
  refine uniform_mass (fun n => (T n).meas_flag) hfail ?_
  filter_upwards [hstrip,hfix,hQ,hcut] with x hs hi hq hc
  intro hf
  exact (hc.and (eventually_admits O hR ha hC hρ hsmall hs hi hq hf)).mono
    fun n hn => (T n).mem_of_admits hn.1 hn.2

end
end Erdos101.OrdinaryGate25
