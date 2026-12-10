import Submission.FixedChart27
import Submission.ChartCocycle30
import Submission.OrdinaryRosterAPI29
import Submission.RayCocycle27

/-!
# A fixed-field chart cocycle for an ordinary lattice roster
-/

namespace Erdos101.FixedCocycle

open MeasureTheory Matrix Set E101FrameDescent E101ChartCocycle30
open FixedChart Ordinary29 ConullCore
open scoped MatrixGroups

section Algebra
variable {k L I J r : Type*} [Field k] [Fintype r] [DecidableEq r]

theorem rayMatch_of_change {v : Matrix r I k} {w : Matrix r J k} {p : I ≃ J}
    (h : RayChange p v w) : ∃ B, RayMatch B v.col (fun i ↦ w.col (p i)) := by
  obtain ⟨A, c, hA, hc, he⟩ := h
  obtain ⟨B, hB⟩ := RayCocycle.matchable_of_matrix (w := w.submatrix id p) A hA c hc
    (fun j i ↦ (he j i).symm)
  exact ⟨B, fun i _ ↦ hB i⟩

omit [Fintype r] [DecidableEq r] in
/-- Moving the *active subtype* along a chart gives exactly f576's extension-valued `Full`.
In particular the new root denotes the same roster name; no dummy participates in a path. -/
theorem full_of_rechart [Field L] [Algebra k L] {s : Set I} {q : I → r → k} {v : I → r → L}
    (hv : RayCocycle.Rich L (fun i : s ↦ v i)) (hm : ∀ i, i ∈ s ↔ q i ≠ 0)
    (e : (r → L) ≃ₗ[L] (r → L)) (c : I → L) (hc : ∀ i : s, c i ≠ 0)
    (he : ∀ i : s, up k L (q i) = c i • e (v i)) : Full L q := by
  let p : s ≃ Active q := Equiv.subtypeEquivRight hm
  have h : RayCocycle.Rich L (fun i : Active q ↦ up k L (q i)) :=
    hv.rechart p e (fun i ↦ c i) hc he
  obtain ⟨a, ha⟩ := h.connected
  exact ⟨a, h.span_eq, ha⟩
end Algebra

variable {Ω r : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Site Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] (O : OrdinaryModel (Ω := Ω) lattice μ)
variable [Fintype r] [DecidableEq r] {C : IntermediateField ℚ ℝ} {Q : Ω → Matrix r ℕ ℝ}

abbrev shift (g : Site) (x : Ω) : Ω := g +ᵥ x

abbrev RealChanges (Q : Ω → Matrix r ℕ ℝ) : Prop :=
  ∀ g : Site, ∀ᵐ x ∂μ, RayChange (O.lineMove.perm g x) (Q x) (Q (g +ᵥ x))

structure Geometry (Q : Ω → Matrix r ℕ ℝ) (x : Ω) : Prop where
  zero_iff : ∀ i, (Q x).col i = 0 ↔ i ∉ O.layout.line x
  rich : RayCocycle.Rich ℝ (fun i : O.layout.line x ↦ (Q x).col i)

variable (D : Realization C μ Q)

structure Good (x : Ω) : Prop where
  compare : ∀ j i, (D.point x i j : ℝ) = D.scale x i * (D.frame x * Q x) j i
  zero_iff : ∀ i, D.point x i = 0 ↔ i ∉ O.layout.line x
  full : Full ℝ (D.point x)
  change : ∀ g : Site, RayChange (O.lineMove.perm g x) (D.mat x) (D.mat (g +ᵥ x))

theorem ae_good (hg : ∀ᵐ x ∂μ, Geometry O Q x) (hm : RealChanges O Q) : ∀ᵐ x ∂μ, Good O D x := by
  have ht := D.transport (fun g ↦ (O.preserving g).quasiMeasurePreserving) hm
  filter_upwards [hg, D.compare, D.zero_iff, ae_all_iff.mpr ht] with x geo cmp hz htr
  have hmask (i) := (hz i).trans (geo.zero_iff i)
  refine ⟨cmp, hmask, ?_, htr⟩
  apply full_of_rechart geo.rich (fun i ↦ by simpa only [not_not] using (hmask i).not.symm)
    (lin (D.frame_unit x).unit) (D.scale x) (fun i ↦ D.scale_ne x i)
  intro i
  funext j
  change (D.point x i j : ℝ) = D.scale x i * (((D.frame_unit x).unit.val * Q x) j i)
  rw [IsUnit.unit_spec, cmp]

def coreReroot {p : Ω → Prop} (S : Core μ shift p) : Reroot (Multiplicative Site) S.carrier ℕ :=
  Reroot.ofAdd S.act (fun g x ↦ O.lineMove.perm g x)
    (S.act_zero (zero_vadd Site)) (S.act_add (fun g h x ↦ add_vadd g h x))
    (fun x ↦ O.lineMove.zero x) (fun g h x ↦ O.lineMove.add g h x)

abbrev DiscreteMeasurable {X Y : Type*} [m : MeasurableSpace X] (f : X → Y) := @Measurable X Y m ⊤ f

structure Cocycle where
  core : Core μ shift (Good O D)
  lift : Site → Ω → GL r C
  measurable_lift : DiscreteMeasurable (Function.uncurry lift)
  measurable_pgl : DiscreteMeasurable (fun z : Site × Ω ↦ ProjGenLinGroup.mk (lift z.1 z.2))
  off_core : ∀ g x, x ∉ core.carrier → lift g x = 1
  zero : ∀ x, ProjGenLinGroup.mk (lift 0 x) = 1
  add : ∀ g h x, ProjGenLinGroup.mk (lift (g+h) x) =
    ProjGenLinGroup.mk (lift g (h +ᵥ x)) * ProjGenLinGroup.mk (lift h x)
  carries : (coreReroot O core).Carries (fun g x ↦ lift g.toAdd x) (fun x ↦ D.point x)

theorem exists_cocycle [Countable C] (hg : ∀ᵐ x ∂μ, Geometry O Q x) (hm : RealChanges O Q) :
    Nonempty (Cocycle O D) := by
  classical
  obtain ⟨S⟩ := exists_add_core O.preserving (zero_vadd Site) (fun g h x ↦ add_vadd g h x)
    (ae_good O D hg hm)
  let T := coreReroot O S
  let : MeasurableSpace (Multiplicative Site) := ⊤
  let : Countable (Multiplicative Site) := Multiplicative.ofAdd.surjective.countable
  let : MeasurableSpace C := ⊤
  let : MeasurableSpace (GL r C) := ⊤
  let : MeasurableSpace PGL(r, C) := ⊤
  have hf (x : S.carrier) : Full ℝ (D.point x) := (S.good x).full
  obtain ⟨B, hB, hc⟩ := T.exists_measurable_GL hf
    (fun i ↦ (D.measurable_point i).comp measurable_subtype_coe)
    (fun g ↦ (S.preserving O.preserving g.toAdd).measurable)
    (fun g i ↦ (O.lineMove.joint i).comp (measurable_const.prodMk measurable_subtype_coe))
    (fun g x ↦ rayMatch_of_change ((S.good x).change g.toAdd))
  have hs := Reroot.strict_of_GL hf hc (fun g ↦ hB.of_uncurry_left (x := g))
  let A (g : Site) := Function.extend (Subtype.val : S.carrier → Ω) (B (.ofAdd g)) (fun _ ↦ 1)
  have onS (g : Site) (x : S.carrier) : A g x.val = B (.ofAdd g) x :=
    Subtype.val_injective.extend_apply _ _ _
  have offS (g : Site) (x : Ω) (hx : x ∉ S.carrier) : A g x = 1 :=
    Function.extend_apply' _ _ _ (by rintro ⟨y, rfl⟩; exact hx y.property)
  have hA : Measurable (Function.uncurry A) := measurable_from_prod_countable_right fun g ↦
    (MeasurableEmbedding.subtype_coe S.measurableSet).measurable_extend hB.of_uncurry_left measurable_const
  refine ⟨⟨S, A, hA, Measurable.of_discrete.comp hA, offS, ?_, ?_, ?_⟩⟩
  · intro x
    by_cases hx : x ∈ S.carrier
    · exact (congrArg ProjGenLinGroup.mk (onS 0 ⟨x,hx⟩)).trans (hs.one ⟨x,hx⟩)
    · rw [offS _ _ hx, map_one]
  · intro g h x
    by_cases hx : x ∈ S.carrier
    · let y : S.carrier := ⟨x,hx⟩
      change ProjGenLinGroup.mk (A (g+h) y.val) =
        ProjGenLinGroup.mk (A g (S.act h y).val) * ProjGenLinGroup.mk (A h y.val)
      rw [onS, onS, onS]
      exact hs.mul (.ofAdd g) (.ofAdd h) y
    · have hn : h +ᵥ x ∉ S.carrier := fun h' ↦ hx ((S.preimage_eq h).le h')
      rw [offS _ _ hx, offS _ _ hn, offS _ _ hx, map_one, mul_one]
  · intro g x
    change RayMatch (A g.toAdd x.val) _ _
    rw [onS]
    exact hc g x

namespace Cocycle
variable {O D} (J : Cocycle O D)

noncomputable abbrev pgl (g : Site) (x : Ω) : PGL(r, C) := ProjGenLinGroup.mk (J.lift g x)


theorem ae_pullback : ∀ᵐ x ∂μ, ∀ (g : Site) (j : ℕ), ∃ b : C, b ≠ 0 ∧
    D.point (g +ᵥ x) j = b • lin (J.lift g x) (D.point x ((O.lineMove.perm g x).symm j)) := by
  filter_upwards [J.core.conull] with x hx g j
  exact Reroot.new_to_old J.carries (.ofAdd g) ⟨x,hx⟩ j

end Cocycle

theorem exists_fixed_cocycle (he : JointErgodic μ shift) (hq : ∀ j i, Measurable fun x ↦ Q x j i)
    (ha : ∀ᵐ x ∂μ, ∃ F : IntermediateField ℚ ℝ, NumberField F ∧ MeasChart.Chartable F (Q x))
    (hg : ∀ᵐ x ∂μ, Geometry O Q x) (hm : RealChanges O Q) :
    ∃ F : IntermediateField ℚ ℝ, NumberField F ∧ ∃ D : Realization F μ Q, Nonempty (Cocycle O D) := by
  obtain ⟨F, hF, ⟨D⟩⟩ := exists_realization he hq ha hm
  let : Countable F := NumberMenu27.numberField_carrier_countable ℝ F hF
  exact ⟨F, hF, D, exists_cocycle O D hg hm⟩

end Erdos101.FixedCocycle
