import Submission.E101.Linear.MotionChart
import Submission.E101.Linear.MotionExtend

/-! # Borel frames in actual evaluation coordinates

The ambient space is a countable product, not a Hilbert completion. On a
constant finite-dimensional stratum a Borel range graph suffices: the tuple
of profiles reading the identity on a candidate pivot list is either absent
or unique. Lusin–Souslin applies to this *injective* projection. No choice
of a measurable extension of the profiles to the parent is involved.
-/
namespace E101.Bundle
open Module Submodule LinearMap Set Function MeasureTheory
noncomputable section

abbrev Vec (r : ℕ) := Fin r → ℝ
abbrev unitVec {r : ℕ} (j : Fin r) : Vec r := Pi.single j 1

variable {Ω I : Type*} {r : ℕ}

/-- Read a list of actual slots in a subspace of the product. -/
def project (V : Submodule ℝ (I → ℝ)) (f : Fin r → I) : V →ₗ[ℝ] Vec r :=
  (funLeft ℝ ℝ f).comp V.subtype

@[simp] theorem project_apply (V : Submodule ℝ (I → ℝ)) (f : Fin r → I) (w : V) (j) :
    project V f w j = w.val (f j) := rfl

/-- Evaluations separate profiles, so in finite dimension a basis of the dual
can be picked among evaluations, including the empty basis in rank zero. -/
theorem exists_project_bijective (V : Submodule ℝ (I → ℝ)) [FiniteDimensional ℝ V]
    (hd : finrank ℝ V = r) : ∃ f : Fin r → I, Bijective (project V f) := by
  let a (i : I) : Dual ℝ V := (LinearMap.proj i).comp V.subtype
  have hz : (span ℝ (Set.range a)).dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    rw [← SetLike.mem_coe, coe_dualCoannihilator_span] at hw
    exact Subtype.ext (funext fun i => hw _ (mem_range_self i))
  have ht : span ℝ (Set.range a) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := span ℝ (Set.range a)), hz, dualAnnihilator_bot]
  obtain ⟨u, hu, hs, _⟩ := exists_fun_fin_finrank_span_eq ℝ (Set.range a)
  have e : finrank ℝ (span ℝ (Set.range a)) = r := by rw [ht, finrank_top, Subspace.dual_finrank_eq, hd]
  choose f hf using hu
  let l := f ∘ Fin.cast e.symm
  have hl : span ℝ (Set.range (a ∘ l)) = ⊤ := by
    have h : a ∘ l = u ∘ Fin.cast e.symm := funext fun j => hf _
    rw [h, (show Surjective (Fin.cast e.symm) from (finCongr e.symm).surjective).range_comp, hs, ht]
  have hi : Injective (project V l) := by
    apply ker_eq_bot.mp <| ker_eq_bot'.mpr ?_
    intro w hw
    have h : span ℝ (Set.range (a ∘ l)) ≤ ker (Dual.eval ℝ V w) := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩; exact congrFun hw j
    rw [hl] at h
    exact Subtype.ext (funext fun i => h (show a i ∈ ⊤ from trivial))
  exact ⟨l, hi, (injective_iff_surjective_of_finrank_eq_finrank (hd.trans (finrank_fin_fun ℝ).symm)).mp hi⟩

variable [MeasurableSpace Ω]

/-- A Borel linear trivialization in fixed dimension. The inverse coefficients
of any member are just its readings on `pivot`; `eval` below gives the
forward coefficients on *every* slot. -/
structure ReadFrame (V : Ω → Submodule ℝ (I → ℝ)) (r : ℕ) where
  basisMap : ∀ z, Vec r ≃ₗ[ℝ] V z
  pivot : Ω → Fin r → I
  measurable_pivot : ∀ j i, MeasurableSet {z | pivot z j = i}
  pivot_apply : ∀ z c j, (basisMap z c).val (pivot z j) = c j
  measurable_column : ∀ i j, Measurable fun z => (basisMap z (unitVec j)).val i

namespace ReadFrame
variable {V : Ω → Submodule ℝ (I → ℝ)} (F : ReadFrame V r)

def eval (z : Ω) (i : I) (j : Fin r) : ℝ := (F.basisMap z (unitVec j)).val i

theorem reconstruct (z : Ω) (c : Vec r) (i : I) :
    (F.basisMap z c).val i = ∑ j, c j * F.eval z i j := by
  have h := congrArg (fun v : Vec r => (F.basisMap z v).val i) ((Pi.basisFun ℝ (Fin r)).sum_repr c)
  simpa [eval, Pi.basisFun_apply, unitVec, Finset.sum_apply] using h.symm

theorem coords (z : Ω) (w : V z) (j : Fin r) : (F.basisMap z).symm w j = w.val (F.pivot z j) := by
  simpa using (F.pivot_apply z ((F.basisMap z).symm w) j).symm

theorem span_columns (z : Ω) : span ℝ (Set.range fun j => fun i => F.eval z i j) = V z := by
  rw [← Fintype.range_linearCombination]
  have he : Fintype.linearCombination ℝ (fun j i => F.eval z i j) = (V z).subtype ∘ₗ (F.basisMap z).toLinearMap := by
    apply LinearMap.ext; intro c; funext i
    simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (F.reconstruct z _ _).symm
  rw [he, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, range_subtype]

end ReadFrame

/-- Borel evaluation at a varying countable pivot, with no measurable-space
instance needed for the index type. -/
theorem measurable_pick [Countable I] {f : Ω → I → ℝ} {i : Ω → I}
    (hf : ∀ j, Measurable fun z => f z j) (hi : ∀ j, MeasurableSet {z | i z = j}) :
    Measurable fun z => f z (i z) := by
  intro s hs
  have he : (fun z => f z (i z)) ⁻¹' s = ⋃ j, {z | i z = j} ∩ (fun z => f z j) ⁻¹' s := by
    ext z; simp +contextual
  rw [he]; exact .iUnion fun j => (hi j).inter (hf j hs)

/-- Coordinates of a Borel section, obtained by actual pivot readings. -/
theorem ReadFrame.measurable_coords [Countable I] {V : Ω → Submodule ℝ (I → ℝ)} (F : ReadFrame V r)
    (w : ∀ z, V z) (hw : ∀ i, Measurable fun z => (w z).val i) :
    Measurable fun z => (F.basisMap z).symm (w z) := by
  apply measurable_pi_lambda; intro j; simp only [F.coords]
  exact measurable_pick hw (F.measurable_pivot j)

private theorem measurable_of_graph {B : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    [StandardBorelSpace Ω] (f : Ω → B) (h : MeasurableSet {p : Ω × B | p.2 = f p.1}) : Measurable f := by
  intro s hs
  have he : f ⁻¹' s = Prod.fst '' ({p : Ω × B | p.2 = f p.1} ∩ Prod.snd ⁻¹' s) := by
    ext x; simp
  rw [he]; apply (h.inter (measurable_snd hs)).image_of_measurable_injOn measurable_fst
  rintro ⟨x,b⟩ ⟨hb,_⟩ ⟨y,c⟩ ⟨hc,_⟩ (rfl : x = y)
  exact Prod.ext rfl (hb.trans hc.symm)

private theorem project_surj {V : Submodule ℝ (I → ℝ)} {f : Fin r → I}
    (h : ∀ j, unitVec j ∈ LinearMap.range (project V f)) : Surjective (project V f) := by
  apply range_eq_top.mp <| top_unique ?_
  rw [← (Pi.basisFun ℝ (Fin r)).span_eq]
  exact span_le.mpr (Set.forall_mem_range.mpr fun j => by simpa [Pi.basisFun_apply, unitVec] using h j)

/-- At the upper bound a surjective pivot projection must be injective.
Consequently its success set is Borel even before we know the exact rank. -/
theorem measurableSet_project_bijective [StandardBorelSpace Ω] [Countable I]
    (V : Ω → Submodule ℝ (I → ℝ)) (graph : MeasurableSet {p : Ω × (I → ℝ) | p.2 ∈ V p.1})
    (bound : ∀ z, FiniteDimensional ℝ (V z) ∧ finrank ℝ (V z) ≤ r) (f : Fin r → I) :
    MeasurableSet {z | Bijective (project (V z) f)} := by
  let N (f : Fin r → I) : Set (Ω × (Fin r → I → ℝ)) := {p | ∀ j, p.2 j ∈ V p.1 ∧ ∀ k, p.2 j (f k) = unitVec j k}
  have hm (f) : MeasurableSet (N f) := by
    apply Measurable.setOf; refine .forall fun j => Measurable.and ?_ (.forall fun k => ?_)
    · exact graph.mem.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
    · exact ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd)).eq_const _
  have bij {f} {p} (hp : p ∈ N f) : Bijective (project (V p.1) f) := by
    have h := project_surj (fun j => ⟨⟨p.2 j, (hp j).1⟩, funext (hp j).2⟩)
    let := (bound p.1).1
    have eq := le_antisymm ((bound p.1).2.trans_eq (finrank_fin_fun ℝ).symm) (finrank_le_finrank_of_surjective h)
    exact ⟨(injective_iff_surjective_of_finrank_eq_finrank eq).mpr h,h⟩
  have he : {z | Bijective (project (V z) f)} = Prod.fst '' N f := by
    ext z; constructor
    · intro h; choose w hw using fun j => h.2 (unitVec j)
      exact ⟨(z,fun j => (w j).val), fun j => ⟨(w j).property, congrFun (hw j)⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩; exact bij hp
  rw [he]; apply (hm f).image_of_measurable_injOn measurable_fst
  rintro ⟨z,w⟩ hw ⟨_,u⟩ hu (rfl : z = _)
  refine Prod.ext rfl (funext fun j => congrArg Subtype.val ((bij hw).1 (a₁ := ⟨w j,(hw j).1⟩)
    (a₂ := ⟨u j,(hu j).1⟩) (funext fun k => ((hw j).2 k).trans ((hu j).2 k).symm)))

/-- Constant-rank graph constructor. `V` need not be presented by an operator,
or admit a measurable family of lifts. Only its actual Borel graph is used. -/
theorem exists_readFrame_of_graph [StandardBorelSpace Ω] [Countable I]
    (V : Ω → Submodule ℝ (I → ℝ)) (graph : MeasurableSet {p : Ω × (I → ℝ) | p.2 ∈ V p.1})
    (hd : ∀ z, FiniteDimensional ℝ (V z) ∧ finrank ℝ (V z) = r) : Nonempty (ReadFrame V r) := by
  classical
  cases isEmpty_or_nonempty Ω with
  | inl => exact ⟨⟨isEmptyElim, isEmptyElim, fun _ _ => (measurable_of_empty _).setOf, isEmptyElim, fun _ _ => measurable_of_empty _⟩⟩
  | inr =>
    let good z (f : Fin r → I) := Bijective (project (V z) f)
    have mg f : MeasurableSet {z | good z f} := measurableSet_project_bijective V graph (fun z => ⟨(hd z).1,(hd z).2.le⟩) f
    have ex (z) : ∃ f, good z f := by let := (hd z).1; exact exists_project_bijective _ (hd z).2
    let : Nonempty (Fin r → I) := ⟨(ex (Classical.arbitrary Ω)).choose⟩
    obtain ⟨enum,hs⟩ := exists_surjective_nat (Fin r → I)
    have pass z : ∃ n, good z (enum n) := hs.exists.mp (ex z)
    let k z := Nat.find (pass z)
    have mk : Measurable k := measurable_find pass (fun n => mg (enum n))
    let f z := enum (k z)
    have mf j i : MeasurableSet {z | f z j = i} := mk (t := {n | enum n j = i}) .of_discrete
    let B z := (LinearEquiv.ofBijective (project (V z) (f z)) (Nat.find_spec (pass z))).symm
    have piv z c j : (B z c).val (f z j) = c j := congrFun ((B z).symm_apply_apply c) j
    refine ⟨⟨B, f, mf, piv, fun i j => (measurable_pi_apply i).comp (measurable_of_graph (fun z => (B z (unitVec j)).val) ?_)⟩⟩
    have he : {p : Ω × (I → ℝ) | p.2 = (B p.1 (unitVec j)).val} =
        {p | p.2 ∈ V p.1} ∩ {p | ∀ l, p.2 (f p.1 l) = unitVec j l} := by
      ext ⟨z,w⟩; constructor
      · intro hw; change w = (B z (unitVec j)).val at hw; subst w; exact ⟨(B z _).property,piv z _⟩
      · rintro ⟨hw,hc⟩; exact congrArg Subtype.val ((Nat.find_spec (pass z)).1
          (a₁ := ⟨w,hw⟩) (a₂ := B z _) (funext fun l => (hc l).trans (piv z _ l).symm))
    rw [he]; refine graph.inter <| Measurable.setOf <| .forall fun l => Measurable.eq_const ?_ _
    exact measurable_pick (fun i => (measurable_pi_apply i).comp measurable_snd) (fun i => (mf l i).preimage measurable_fst)

end
end E101.Bundle
