import Submission.QuotientKernel24
import Submission.E101CompactLattice23

/-!
# Stationary normalized seminorm packs on a quotient chart
-/

namespace Erdos101.PackBridge
noncomputable section
open MeasureTheory Function Filter E101Fiber24 E101Kernel24 E101Minimal24 E101QuotChart24
open scoped MatrixGroups E101Minimal24
open Erdos101.CompactLift

local notation "L" => ℤ × ℤ
section NumberField
open NumberField IsDedekindDomain
open scoped NumberField
variable (K : Type*) [Field K] [NumberField K]
theorem countable_allPlaces : Countable (InfinitePlace K ⊕ FinitePlace K) := by
  let : Countable K := countable_numberField K
  let : Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
  have h : Surjective (fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) :=
    fun I ↦ IsNoetherian.noetherian I
  let : Countable (Ideal (𝓞 K)) := h.countable
  let : Countable (HeightOneSpectrum (𝓞 K)) := HeightOneSpectrum.asIdeal_injective.countable
  let : Countable (FinitePlace K) := FinitePlace.equivHeightOneSpectrum.injective.countable
  infer_instance
end NumberField

variable {K P Y : Type*} [Field K]

def packSkew {I : Type*} [Fintype I] [DecidableEq I]
    (a : P → AbsoluteValue K ℝ) (S : L → Y → Y) (B : L → Y → PGL(I,K)) (g : L) :
    Y × NormPack a I → Y × NormPack a I :=
  skew (S g) (B g) (fun b ↦ packAction a b.1 b.2)

theorem exists_pack_lift {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Countable K] [Countable P] [MeasurableSpace Y] [StandardBorelSpace Y]
    (a : P → AbsoluteValue K ℝ) (ν : ProbabilityMeasure Y)
    {S : L → Y → Y} {B : L → Y → PGL(I,K)}
    (hS : ∀ g, MeasurePreserving (S g) (ν : Measure Y) ν) (hB : ∀ g, Measurable (B g))
    (h0 : S 0 =ᵐ[(ν : Measure Y)] id) (hadd : ∀ g h, S g ∘ S h =ᵐ[(ν : Measure Y)] S (g+h))
    (hc : ∀ g h, ∀ᵐ y ∂(ν : Measure Y), B (g+h) y = B g (S h y) * B h y) :
    ∃ ν' : ProbabilityMeasure (Y × NormPack a I), ν'.map measurable_fst.aemeasurable = ν ∧
      ∀ g, MeasurePreserving (packSkew a S B g) (ν' : Measure _) ν' := by
  apply exists_lattice_skew_lift (Classical.arbitrary (NormPack a I)) ν S B
    (fun b ↦ packAction a b.1 b.2) hS hB (fun b ↦ (packAction a b).continuous)
  · filter_upwards [h0, hc 0 0] with y hSy hBy
    change S 0 y = y at hSy
    have hh : B 0 y * B 0 y = 1 * B 0 y := by
      simpa only [zero_add, hSy, one_mul] using hBy.symm
    intro N
    change (S 0 y, packAction a (B 0 y) N) = (y, N)
    rw [hSy, mul_right_cancel hh, map_one]; rfl
  · intro g h
    filter_upwards [hadd g h, hc g h] with y hSy hBy
    change S g (S h y) = S (g+h) y at hSy
    intro N
    change (S g (S h y), packAction a (B g (S h y)) (packAction a (B h y) N)) =
      (S (g+h) y, packAction a (B (g+h) y) N)
    rw [hSy, hBy, map_mul]; rfl

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

def rechartChange (S : L → Y → Y) (M : L → X → PGL(ι,K)) (loc : Y → X × Flat K ι d)
    (frame : Y → PGL(d,K)) (g : L) (y : Y) : PGL(d,K) :=
  frame (S g y) * quotientChange M g (loc y) * (frame y)⁻¹

variable [Countable K] [MeasurableSpace X] [MeasurableSpace Y]
variable {S : L → Y → Y} {T : L → X → X} {M : L → X → PGL(ι,K)}
variable {loc : Y → X × Flat K ι d} {frame : Y → PGL(d,K)}

theorem rechartChange_measurable (g : L) (hS : Measurable (S g)) (hM : Measurable (M g))
    (hl : Measurable loc) (hf : Measurable frame) :
    Measurable (rechartChange S M loc frame g) := by
  have mulM {f j : Y → PGL(d,K)} (hm : Measurable f) (hn : Measurable j) :
      Measurable (fun y ↦ f y * j y) :=
    (measurable_of_countable (fun b : PGL(d,K) × PGL(d,K) ↦ b.1 * b.2)).comp (hm.prodMk hn)
  exact mulM (mulM (hf.comp hS) ((quotientChange_measurable M g hM).comp hl))
    ((measurable_of_countable (fun b : PGL(d,K) ↦ b⁻¹)).comp hf)

omit [Countable K] in
/-- Composition of the recharted quotient cocycle follows from ambient composition
on `μ`, factor equivariance, and composition on `Y`. No law on null fibers or
separate action law on `T` is required. -/
theorem rechartChange_add {ν : Measure Y} {μ : Measure X} (hl : Measurable loc)
    (hμ : ν.map (fun y ↦ (loc y).1) = μ) (hpos : ∀ h, loc ∘ S h =ᵐ[ν] qStep T M d h ∘ loc)
    (hadd : ∀ g h, S g ∘ S h =ᵐ[ν] S (g+h))
    (hMadd : ∀ g h, ∀ᵐ x ∂μ, M (g+h) x = M g (T h x) * M h x) (g h : L) :
    ∀ᵐ y ∂ν, rechartChange S M loc frame (g+h) y =
      rechartChange S M loc frame g (S h y) * rechartChange S M loc frame h y := by
  have hp : MeasurePreserving (fun y ↦ (loc y).1) ν μ := ⟨measurable_fst.comp hl, hμ⟩
  filter_upwards [hadd g h, hpos h, hp.quasiMeasurePreserving.ae (hMadd g h)] with y hS hlh hm
  change S g (S h y) = S (g+h) y at hS
  change loc (S h y) = qStep T M d h (loc y) at hlh
  change M (g+h) (loc y).1 = M g (T h (loc y).1) * M h (loc y).1 at hm
  simp only [rechartChange, quotientChange, hS, hlh, qStep, hm, pChange_mul, mul_assoc,
    inv_mul_cancel_left]

theorem positive_of_pack_lift [Countable P] (a : P → AbsoluteValue K ℝ)
    {ν : ProbabilityMeasure Y} {μ : Measure X} {B : L → Y → PGL(d,K)}
    (hN : NoFlat T M μ d) (hT : ∀ g, Measurable (T g)) (hM : ∀ g, Measurable (M g))
    (hl : Measurable loc) (hμ : (ν : Measure Y).map (fun y ↦ (loc y).1) = μ)
    (hpos : ∀ g, loc ∘ S g =ᵐ[(ν : Measure Y)] qStep T M d g ∘ loc)
    (hf : Measurable frame)
    (hB : ∀ g, B g =ᵐ[(ν : Measure Y)] rechartChange S M loc frame g)
    {ν' : ProbabilityMeasure (Y × NormPack a (Fin d))} (hmarg : ν'.map measurable_fst.aemeasurable = ν)
    (hstat : ∀ g, MeasurePreserving (packSkew a S B g) (ν' : Measure _) ν') :
    ∀ᵐ u ∂(ν' : Measure (Y × NormPack a (Fin d))), ∀ p v, v ≠ 0 → 0 < (u.2 p).val v := by
  have hp : MeasurePreserving Prod.fst (ν' : Measure (Y × NormPack a (Fin d))) (ν : Measure Y) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure hmarg⟩
  have hb : MeasurePreserving (fun y ↦ (loc y).1) (ν : Measure Y) μ := ⟨measurable_fst.comp hl, hμ⟩
  refine pack_positive a (S := packSkew a S B) (loc := loc ∘ Prod.fst) hN hT hM hstat
    (hl.comp measurable_fst) (hb.comp hp).map_eq ?_ (frame ∘ Prod.fst) (hf.comp measurable_fst)
    Prod.snd measurable_snd ?_
  · intro g
    exact hp.quasiMeasurePreserving.ae (hpos g)
  · intro g
    filter_upwards [hp.quasiMeasurePreserving.ae (hB g)] with u hu
    change packAction a (B g u.1) u.2 = packAction a (rechartChange S M loc frame g u.1) u.2
    rw [show B g u.1 = rechartChange S M loc frame g u.1 from hu]

variable [Countable P] [StandardBorelSpace Y]


theorem exists_positive_pack_lift_of_ae_rechart (a : P → AbsoluteValue K ℝ) (hd : 0 < d)
    (ν : ProbabilityMeasure Y) {μ : Measure X} {B : L → Y → PGL(d,K)}
    (hN : NoFlat T M μ d) (hT : ∀ g, Measurable (T g)) (hM : ∀ g, Measurable (M g))
    (hS : ∀ g, MeasurePreserving (S g) (ν : Measure Y) ν) (hl : Measurable loc)
    (hμ : (ν : Measure Y).map (fun y ↦ (loc y).1) = μ)
    (hpos : ∀ g, loc ∘ S g =ᵐ[(ν : Measure Y)] qStep T M d g ∘ loc) (hf : Measurable frame)
    (hmB : ∀ g, Measurable (B g)) (hB : ∀ g, B g =ᵐ[(ν : Measure Y)] rechartChange S M loc frame g)
    (h0 : S 0 =ᵐ[(ν : Measure Y)] id) (hadd : ∀ g h, S g ∘ S h =ᵐ[(ν : Measure Y)] S (g+h))
    (hc : ∀ g h, ∀ᵐ y ∂(ν : Measure Y), B (g+h) y = B g (S h y) * B h y) :
    ∃ ν' : ProbabilityMeasure (Y × NormPack a (Fin d)), ν'.map measurable_fst.aemeasurable = ν ∧
      (∀ g, MeasurePreserving (packSkew a S B g) (ν' : Measure _) ν') ∧
      ∀ᵐ u ∂(ν' : Measure (Y × NormPack a (Fin d))), ∀ p v, v ≠ 0 → 0 < (u.2 p).val v := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨ν', hmarg, hstat⟩ := exists_pack_lift a ν hS hmB h0 hadd hc
  exact ⟨ν', hmarg, hstat, positive_of_pack_lift a hN hT hM hl hμ hpos hf hB hmarg hstat⟩

theorem exists_positive_pack_lift (a : P → AbsoluteValue K ℝ) (hd : 0 < d)
    (ν : ProbabilityMeasure Y) {μ : Measure X} (hN : NoFlat T M μ d)
    (hT : ∀ g, Measurable (T g)) (hM : ∀ g, Measurable (M g))
    (hS : ∀ g, MeasurePreserving (S g) (ν : Measure Y) ν) (hl : Measurable loc)
    (hμ : (ν : Measure Y).map (fun y ↦ (loc y).1) = μ)
    (hpos : ∀ g, loc ∘ S g =ᵐ[(ν : Measure Y)] qStep T M d g ∘ loc) (hf : Measurable frame)
    (h0 : S 0 =ᵐ[(ν : Measure Y)] id) (hadd : ∀ g h, S g ∘ S h =ᵐ[(ν : Measure Y)] S (g+h))
    (hMadd : ∀ g h, ∀ᵐ x ∂μ, M (g+h) x = M g (T h x) * M h x) :
    ∃ ν' : ProbabilityMeasure (Y × NormPack a (Fin d)), ν'.map measurable_fst.aemeasurable = ν ∧
      (∀ g, MeasurePreserving (packSkew a S (rechartChange S M loc frame) g) (ν' : Measure _) ν') ∧
      ∀ᵐ u ∂(ν' : Measure (Y × NormPack a (Fin d))), ∀ p v, v ≠ 0 → 0 < (u.2 p).val v :=
  exists_positive_pack_lift_of_ae_rechart a hd ν hN hT hM hS hl hμ hpos hf
    (fun g ↦ rechartChange_measurable g (hS g).measurable (hM g) hl hf)
    (fun _ ↦ Filter.EventuallyEq.rfl) h0 hadd (rechartChange_add hl hμ hpos hadd hMadd)

end
end Erdos101.PackBridge
