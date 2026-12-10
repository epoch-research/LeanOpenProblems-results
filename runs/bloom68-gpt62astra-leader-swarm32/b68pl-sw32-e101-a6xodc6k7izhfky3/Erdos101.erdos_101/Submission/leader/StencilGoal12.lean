import Submission.CoreWitness12
import Submission.RealPlace20

/-! Eliminate positive nonalgebraic stationary holonomy mass by an
actual arithmetic obstruction tested on the physical families. This
restates the last argument so that neither an extra measurability of a
chosen chart nor a simultaneous selection of finite embeddings is needed. -/
namespace Erdos101.StencilHits12
open PrimaryType8 MeasureTheory Filter Plot12 AffineSource12 WindowScene12
open scoped Classical
variable {Ω κ:Type*} [MeasurableSpace Ω] [Countable κ] {A:FieldFamily Ω κ}

/-- The original component field is finitely generated; the *full*
primary ambient fraction field need not be finitely generated. -/
theorem real_subfield {ι:Type*} (d:Diagram ι) (B:IntermediateField ℚ d.CoordField)
    [Algebra.EssFiniteType ℚ B] : Nonempty (B→+*ℝ) := by
  obtain ⟨u,⟨f⟩⟩ := d.exists_ultra_embedding
  exact RealPlace20.exists_real_embedding_of_ultrapower u (f.comp (algebraMap B d.CoordField))

/-- No choice of a Borel witness of a *good* set: reject each proposed
witness on the full-measure source subset and deduce intrinsic a.e.
algebraicity, which is the predicate required by the number-field atlas. -/
theorem ae_alg (C:Stencil8.Coordinates A Rank) (μ:Measure Ω) [IsProbabilityMeasure μ]
    (τ:Rank→Ω→Ω) (ht:∀z,MeasurePreserving (τ z) μ μ) (e:Rank→κ≃κ)
    (he:∀z w,(A.D (τ z w)).Preserves (A.D w) (e z))
    (hn:∀z z' i c,e z (C.name z' i c)=C.name (z+z') i c)
    (hm:∀z z',C.marked (z+z')=τ z ⁻¹' C.marked z')
    (reject:∀ᵐ w ∂μ, ¬ Nonempty (Witness C w)) : ∀ᵐ w ∂μ,C.system.alg w := by
  by_contra h
  have H : 0<μ {w | ¬C.system.alg w} := pos_iff_ne_zero.mpr (fun a=>h (ae_iff.mpr a))
  obtain ⟨w,hn,hw⟩ := extract C μ τ ht e he hn hm H reject
  exact hn hw

section Core
open Board12 RankRows12 PrimaryGeo12 SeedCoords12 GainWords13
variable {E L O D K Y J :Type*} [Nonempty Y]
variable {ax:Fin 4→Fin 2→K} {go back:Fin 4→D} {ω:World O D K} {t:Fin 4→Board12.Rank→ℤ}
variable {leg:Codes.Legal t (rowCode ax go back ω) Y J} {cov:Codes.Covered (rowCode ax go back ω)}
variable {atSite:E↪Occ ax go back ω} {Q:Set E}

/-- In particular the permanent label universe is genuinely nonempty
before using f-520 .forbidden_of_all (which needs this to make the sizes
of arbitrarily late rank stages tend to infinity). -/
theorem hasSite (c:Core L leg cov atSite Q) {C:Stencil8.Coordinates A Board12.Rank} {w:Ω} (U:Witness C w)
    (mark:∀t,w∈C.marked t→∃e∈Q,(atSite e).val=t) : Nonempty (Subtype c.keep) := by
  obtain ⟨e,he,_⟩ := mark _ ((U.valid (0:U.Idx)).1)
  exact ⟨⟨c.label (e,0),(c.supp _).2 ⟨e,he,(c.listed _ _).2 ⟨0,rfl⟩⟩⟩⟩

/-- The remaining `terminal` may be discharged independently of the
probability law, in particular by f-520 plus arbitrary-rate arithmetic.
It is supplied one fixed real embedding on the ENTIRE component field. -/
theorem deny {ι:Type*} (d:Diagram ι) [LinearOrder d.CoordField] [IsStrictOrderedRing d.CoordField]
    (c:Core L leg cov atSite Q) (v:Board12.Rank×K→d.CoordField) (sv:Agrees (sig ω) v) (ad:Admits {x | hot ω x=1} ax v)
    {C:Stencil8.Coordinates A Board12.Rank} {w:Ω} (φ:(A.D w).CoordField→ₐ[ℚ]d.CoordField)
    (read:∀t,w∈C.marked t→∀i,map2 φ.toRingHom (StencilHits12.point C w t i)=valuation ax v t i)
    (mark:∀t,w∈C.marked t→∃e∈Q,(atSite e).val=t)
    (disk:∀e∈Q,∀R:ℝ,‖Plot12.pos (atSite e).val‖≤2*R→e∈c.O R)
    (terminal:∀(P:c.Family v) (_emb:Core.masked atSite Q v→+*ℝ) [Nonempty (Subtype c.keep)]
      (m:ℕ) (roots:ℕ→Finset Board12.Rank),¬Nonempty (Motifs P.scene.liftData (Fin (m+1)) (fun n=>↥(roots n)))) :
    ¬Nonempty (Witness C w) := by
  rintro ⟨U⟩
  obtain ⟨P,roots,G,_,_⟩ := c.witness v sv ad U φ read mark disk
  let B:=Core.masked atSite Q v
  have : Algebra.EssFiniteType ℚ B := P.fg
  have := hasSite c U mark
  obtain ⟨u,⟨f⟩⟩ := d.exists_ultra_embedding
  obtain ⟨emb⟩ := RealPlace20.exists_real_embedding_of_ultrapower u (f.comp (algebraMap B d.CoordField))
  exact terminal P emb U.k.1 roots ⟨G⟩

end Core
end Erdos101.StencilHits12
