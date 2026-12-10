import Mathlib
import Submission.FrameDescent19

/-!
# Measurable PGL cocycles of connected labelled rays
-/

namespace Erdos101.RayCocycle

open Matrix Set MeasureTheory E101FrameDescent
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {R k I : Type*} [Fintype R] [DecidableEq R] [Field k]













structure Rich {V : Type*} (k : Type*) [Field k] [AddCommGroup V] [Module k V]
    (v : I → V) : Prop where
  span_eq : Submodule.span k (Set.range v) = ⊤
  connected : ∃ s : I, ∀ i, Relation.ReflTransGen (Joined (k := k) v) s i


def Matchable (v w : I → R → k) : Prop := ∃ M : GL R k, ∀ i, ∃ c : k, c ≠ 0 ∧ M • v i = c • w i



theorem matchable_of_matrix {v w : Matrix R I k} (B : Matrix R R k) (hB : IsUnit B)
    (d : I → k) (hd : ∀ i, d i ≠ 0) (he : ∀ j i, d i * (B * v) j i = w j i) :
    Matchable v.col w.col := by
  obtain ⟨M, rfl⟩ := hB
  refine ⟨M, fun i ↦ ⟨(d i)⁻¹, inv_ne_zero (hd i), ?_⟩⟩
  have hi : d i • (M • v.col i) = w.col i := funext fun j ↦ he j i
  rw [← hi, smul_smul, inv_mul_cancel₀ (hd i), one_smul]

theorem Rich.rechart {V W J : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    {v : I → V} {w : J → W} (hv : Rich k v) (p : I ≃ J) (e : V ≃ₗ[k] W)
    (c : I → k) (hc : ∀ i, c i ≠ 0) (hw : ∀ i, w (p i) = c i • e (v i)) : Rich k w := by
  constructor
  · have htop : Submodule.span k (range (e ∘ v)) = ⊤ := by
      rw [Set.range_comp, Submodule.span_image_linearEquiv, hv.span_eq, Submodule.map_top, e.range]
    apply eq_top_iff.mpr
    rw [← htop, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ((Submodule.span k (range w)).smul_mem_iff_of_isUnit (hc i).isUnit).mp
      (hw i ▸ Submodule.subset_span (mem_range_self (p i)))
  · have edge (i j : I) (h : Joined (k := k) v i j) : Joined (k := k) w (p i) (p j) := by
      obtain ⟨hind, l, a, b, ha, hb, hl⟩ := h
      refine ⟨?_, p l, c l * a / c i, c l * b / c j, div_ne_zero (mul_ne_zero (hc l) ha) (hc i),
        div_ne_zero (mul_ne_zero (hc l) hb) (hc j), ?_⟩
      · rw [hw, hw, LinearIndependent.pair_smul_smul_iff (hc i).isUnit (hc j).isUnit]
        exact LinearIndependent.pair_iff.mpr fun s t hst ↦
          LinearIndependent.pair_iff.mp hind s t (e.injective (by simpa using hst))
      · rw [hw, hw, hw, hl, map_add, map_smul, map_smul, smul_add]
        simp only [smul_smul, div_mul_cancel₀ _ (hc _)]
    obtain ⟨s, hs⟩ := hv.connected
    refine ⟨p s, fun t ↦ ?_⟩
    obtain ⟨i, rfl⟩ := p.surjective t
    exact Relation.ReflTransGen.lift p edge s i (hs i)



section Extension
omit [Fintype R] [DecidableEq R]

variable {L : Type*} [Field L] [Algebra k L]





end Extension

section Selection

variable [Countable k]








variable {X : Type*} [MeasurableSpace X] [MeasurableSpace k] [MeasurableSingletonClass k]
  [Countable I] {v w : X → I → R → k}




end Selection

section Action

variable {G X : Type*} (T : G → X → X) (ρ : G → X → Equiv.Perm I) (q : X → I → R → k)

abbrev target (g : G) (x : X) (i : I) : R → k := q (T g x) (ρ g x i)


omit [Fintype R] [DecidableEq R] [Field k] in
/-- Only coordinate fibres of the label permutation are needed, not a discrete measurable
structure on the generally uncountable permutation group of a countable set. -/
theorem measurable_target [MeasurableSpace X] [MeasurableSpace k] [Countable I] {g : G}
    (hT : Measurable (T g)) (hρ : ∀ i j, MeasurableSet {x | ρ g x i = j})
    (hq : ∀ i, Measurable fun x ↦ q x i) (i : I) : Measurable fun x ↦ target T ρ q g x i := by
  intro s hs
  rw [show (fun x ↦ target T ρ q g x i) ⁻¹' s =
    ⋃ j, {x | ρ g x i = j} ∩ (fun x ↦ q (T g x) j) ⁻¹' s by ext x; simp]
  exact MeasurableSet.iUnion fun j ↦ (hρ i j).inter (((hq j).comp hT) hs)


variable [Group G]





variable [MeasurableSpace X]



variable [Countable k] [MeasurableSpace k] [MeasurableSingletonClass k] [Countable I]



end Action


section Versions

variable {G X : Type*} [Group G] [MeasurableSpace X] {T : G → X → X}
  {ρ : G → X → Equiv.Perm I} {q : X → I → R → k} {μ : Measure X} {A B : G → X → PGL(R, k)}



noncomputable def unitVersion (A : G → X → PGL(R, k)) (g : G) (x : X) : PGL(R, k) := by
  classical exact if g = 1 then 1 else A g x

omit [MeasurableSpace X] in
@[simp] theorem unitVersion_one (A : G → X → PGL(R, k)) (x : X) : unitVersion A 1 x = 1 := by
  simp [unitVersion]


end Versions

end Erdos101.RayCocycle
