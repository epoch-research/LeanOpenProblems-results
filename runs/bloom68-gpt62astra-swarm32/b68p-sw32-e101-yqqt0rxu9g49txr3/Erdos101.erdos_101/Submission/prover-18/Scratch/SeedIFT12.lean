import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Local incidence transfer for seed coordinates
-/

namespace Erdos101.SeedIFT

open Set Filter Function
open scoped Topology

section Strict

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {P E Z : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

theorem exists_nhds_injOn_of_leftInverse [CompleteSpace E] {f : E → Z} {A : E →L[𝕜] Z}
    {x : E} (hf : HasStrictFDerivAt f A x) (hA : A.HasLeftInverse) :
    ∃ V ∈ 𝓝 x, InjOn f V := by
  obtain ⟨L, hL⟩ := hA
  let e := ContinuousLinearEquiv.refl 𝕜 E
  have he : L.comp A = e.toContinuousLinearMap := ContinuousLinearMap.ext hL
  have h : HasStrictFDerivAt (fun y => L (f y)) e.toContinuousLinearMap x :=
    he ▸ L.hasStrictFDerivAt.comp x hf
  let I := h.toOpenPartialHomeomorph _
  refine ⟨I.source, I.open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro y hy z hz hyz
  exact I.injOn hy hz (congrArg L hyz)

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 P] [FiniteDimensional 𝕜 E]
  [FiniteDimensional 𝕜 Z]

theorem eventually_lift_of_hasStrictFDerivAt {F : E → Z} {Φ : P → E} {a : P} {b : Z}
    {A : E →L[𝕜] Z} {B : P →L[𝕜] E}
    (hF : HasStrictFDerivAt F A (Φ a)) (hΦ : HasStrictFDerivAt Φ B a)
    (hker : A.ker ≤ B.range) (hsol : ∀ᶠ t in 𝓝 a, F (Φ t) = b)
    {U : Set P} (hU : U ∈ 𝓝 a) :
    ∀ᶠ x in 𝓝 (Φ a), F x = b → ∃ t ∈ U, Φ t = x := by
  have := FiniteDimensional.complete 𝕜 P
  have := FiniteDimensional.complete 𝕜 E
  have := FiniteDimensional.complete 𝕜 A.ker
  obtain ⟨Q, hQ⟩ := A.ker_closedComplemented_of_finiteDimensional_range
  have hQB : (Q.comp B).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    obtain ⟨t, ht⟩ := hker y.property
    exact ⟨t, (congrArg Q (show B t = ↑y from ht)).trans (hQ y)⟩
  have hAQ : Injective (A.prod Q) := by
    apply (LinearMap.ker_eq_bot (f := (A.prod Q).toLinearMap)).mp
    apply le_antisymm _ bot_le
    intro x hx
    change (A x, Q x) = 0 at hx
    have hxK : x ∈ A.ker := congrArg Prod.fst hx
    have hxQ : Q x = 0 := congrArg Prod.snd hx
    have h := (hQ ⟨x, hxK⟩).symm.trans hxQ
    exact congrArg Subtype.val h
  obtain ⟨V, hV, hsep⟩ := exists_nhds_injOn_of_leftInverse
    (hF.prodMk Q.hasStrictFDerivAt) (.of_injective_of_finiteDimensional hAQ)
  let W := (U ∩ Φ ⁻¹' V) ∩ {t | F (Φ t) = b}
  have hW : W ∈ 𝓝 a := inter_mem (inter_mem hU (hΦ.continuousAt hV)) hsol
  have hop := (Q.hasStrictFDerivAt.comp a hΦ).map_nhds_eq_of_surj hQB
  have himage : (fun t => Q (Φ t)) '' W ∈ 𝓝 (Q (Φ a)) := hop ▸ image_mem_map hW
  filter_upwards [hV, Q.continuous.continuousAt.preimage_mem_nhds himage] with x hx hcoord
  intro hFx
  obtain ⟨t, ht, hQt⟩ := hcoord
  exact ⟨t, ht.1.1, hsep ht.1.2 hx (Prod.ext (ht.2.trans hFx.symm) hQt)⟩



theorem eventually_lift_finite {ι : Type*} [Finite ι] {F : ι → E → 𝕜} {Φ : P → E}
    {a : P} {A : ι → E →L[𝕜] 𝕜} {B : P →L[𝕜] E}
    (hF : ∀ j, HasStrictFDerivAt (F j) (A j) (Φ a)) (hΦ : HasStrictFDerivAt Φ B a)
    (hker : (⨅ j, (A j).ker) ≤ B.range) (hsol : ∀ j, ∀ᶠ t in 𝓝 a, F j (Φ t) = 0)
    {U : Set P} (hU : U ∈ 𝓝 a) :
    ∀ᶠ x in 𝓝 (Φ a), (∀ j, F j x = 0) → ∃ t ∈ U, Φ t = x := by
  let := Fintype.ofFinite ι
  have hker' : (ContinuousLinearMap.pi A).ker ≤ B.range := by
    intro v hv
    exact hker ((Submodule.mem_iInf _).mpr (fun j =>
      congrFun (show (fun i => A i v) = 0 from hv) j))
  have hsol' : ∀ᶠ t in 𝓝 a, (fun j => F j (Φ t)) = 0 :=
    (eventually_all.mpr hsol).mono fun _ ht => funext ht
  exact (eventually_lift_of_hasStrictFDerivAt (hasStrictFDerivAt_pi.mpr hF) hΦ hker'
    hsol' hU).mono fun _ hx h => hx (funext h)

omit [CompleteSpace 𝕜] in
/-- In the finite-dimensional seed space, a finite independent subfamily tests the
common kernel, even for an infinite family indexed by `ι`. -/
theorem exists_finset_gradient_test {ι : Type*} (A : ι → E →L[𝕜] 𝕜) :
    ∃ J : Finset ι, LinearIndepOn 𝕜 A (J : Set ι) ∧
      ∀ v : E, (∀ j ∈ J, A j v = 0) ↔ ∀ j, A j v = 0 := by
  obtain ⟨I, -, -, hspan, hI⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty 𝕜 A) (empty_subset (univ : Set ι))
  have hfin : I.Finite := hI.linearIndependent.finite
  refine ⟨hfin.toFinset, by simpa only [hfin.coe_toFinset] using hI, fun v => ⟨fun hv j => ?_, fun hv i _ => hv i⟩⟩
  have heval : Submodule.span 𝕜 (A '' I) ≤ (ContinuousLinearMap.apply 𝕜 𝕜 v).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hv i (hfin.mem_toFinset.mpr hi)
  exact heval (hspan (mem_image_of_mem A (mem_univ j)))

theorem exists_finset_eventually_lift {ι : Type*} {F : ι → E → 𝕜} {Φ : P → E}
    {a : P} {A : ι → E →L[𝕜] 𝕜} {B : P →L[𝕜] E}
    (hF : ∀ j, HasStrictFDerivAt (F j) (A j) (Φ a)) (hΦ : HasStrictFDerivAt Φ B a)
    (hker : (⨅ j, (A j).ker) ≤ B.range) (hsol : ∀ j, ∀ᶠ t in 𝓝 a, F j (Φ t) = 0) :
    ∃ J : Finset ι, LinearIndepOn 𝕜 A (J : Set ι) ∧
      ∀ U ∈ 𝓝 a, ∀ᶠ x in 𝓝 (Φ a), (∀ j ∈ J, F j x = 0) → ∃ t ∈ U, Φ t = x := by
  obtain ⟨J, hJ, htest⟩ := exists_finset_gradient_test A
  refine ⟨J, hJ, fun U hU => ?_⟩
  have hJker : (⨅ j : J, (A j.val).ker) ≤ B.range := by
    intro v hv
    apply hker
    exact (Submodule.mem_iInf _).mpr ((htest v).mp fun j hj =>
      (Submodule.mem_iInf _).mp hv ⟨j, hj⟩)
  exact (eventually_lift_finite (fun j : J => hF j.val) hΦ hJker (fun j => hsol j.val)
    hU).mono fun _ hx h => hx fun j => h j.val j.property

end Strict

section C1

variable {𝕂 P E Z : Type*} [RCLike 𝕂] [NormedAddCommGroup P] [NormedSpace 𝕂 P]
  [NormedAddCommGroup E] [NormedSpace 𝕂 E] [NormedAddCommGroup Z] [NormedSpace 𝕂 Z]
  [FiniteDimensional 𝕂 P] [FiniteDimensional 𝕂 E] [FiniteDimensional 𝕂 Z]




theorem exists_finset_lift_of_contDiffAt {ι : Type*} {F : ι → E → 𝕂} {Φ : P → E} {a : P}
    (hF : ∀ j, ContDiffAt 𝕂 1 (F j) (Φ a)) (hΦ : ContDiffAt 𝕂 1 Φ a)
    (hvel : ∀ v : E, (∀ j, fderiv 𝕂 (F j) (Φ a) v = 0) → ∃ w, fderiv 𝕂 Φ a w = v)
    (hsol : ∀ j, ∀ᶠ t in 𝓝 a, F j (Φ t) = 0) :
    ∃ J : Finset ι, LinearIndepOn 𝕂 (fun j => fderiv 𝕂 (F j) (Φ a)) (J : Set ι) ∧
      ∀ U ∈ 𝓝 a, ∀ᶠ x in 𝓝 (Φ a), (∀ j ∈ J, F j x = 0) → ∃ t ∈ U, Φ t = x :=
  exists_finset_eventually_lift (fun j => (hF j).hasStrictFDerivAt one_ne_zero)
    (hΦ.hasStrictFDerivAt one_ne_zero) (fun v hv => hvel v ((Submodule.mem_iInf _).mp hv)) hsol

end C1

end Erdos101.SeedIFT
