import Submission.SupportMonodromy
import Submission.SupportContactCover
namespace Erdos104.SupportMonodromy
noncomputable section
open Polynomial IntermediateField SplitFoldJet
open scoped IntermediateField
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
variable [Algebra (CenterField k) L] [IsScalarTower k (CenterField k) L]
theorem folded_pair [CharZero k] {K : Type*} [Field K] [CharZero K] [Algebra k K]
    {D : Derivation k K K} {f : Plane k} {z w t c : K} (n : SplitFoldJet.Normal D f z w t)
    (b : FoldBranches (deformed f (z+t) (w+t⁻¹)) (-t) c)
    (hf : Irreducible f) (hd : 0 < (nest k f).natDegree) [IsDomain (ProductRing (nest k f))]
    (hn : ¬ IsSquare (discriminant (nest k f))) {x d : L}
    (hx : x ∈ (ordinary f).rootSet L) (hd' : d ∈ (ordinary f).rootSet L) (hxd : x ≠ d) :
    ∃ e : (CenterField k)⟮x,d⟯ →ₐ[k] ArcFrac K,
      e.domRestrict (CenterField k) = centerEmbedding (w+t⁻¹) n.generic_residues.1 ∧
      e (AdjoinPair.gen₁ (CenterField k) x d) = algebraMap _ (ArcFrac K) b.plus ∧
      e (AdjoinPair.gen₂ (CenterField k) x d) = algebraMap _ (ArcFrac K) b.minus := by
  let η := centerEmbedding (w+t⁻¹) n.generic_residues.1
  let : Algebra (CenterField k) (ArcFrac K) := η.toRingHom.toAlgebra
  have : IsScalarTower k (CenterField k) (ArcFrac K) := .of_algebraMap_eq fun a ↦ (η.commutes a).symm
  let j := algebraMap (PowerSeries K) (ArcFrac K)
  have embed {u : PowerSeries K} (hu : (deformed f (z+t) (w+t⁻¹)).IsRoot u) : j u ∈ (ordinary f).rootSet (ArcFrac K) := by
    refine mem_rootSet'.mpr ⟨(Polynomial.map_ne_zero_iff η.injective).mpr (ne_zero_of_mem_rootSet hx),?_⟩
    rw [aeval_def,eval₂_eq_eval_map]
    change ((ordinary f).map η.toRingHom).eval (j u) = 0
    rw [ordinary_map]; exact hu.map
  obtain ⟨e,h₁,h₂⟩ := pair_equiv (genericCenter k) (nest k f) ((MulEquiv.irreducible_iff (nest k)).2 hf) hd hn
    (ordinary_contact f hf.ne_zero hx) (ordinary_contact f hf.ne_zero hd') hxd
    (ordinary_contact f hf.ne_zero (embed b.plus_root)) (ordinary_contact f hf.ne_zero (embed b.minus_root))
    ((IsFractionRing.injective _ _).ne b.distinct)
  let g := ((CenterField k)⟮j b.plus,j b.minus⟯.val).comp e.toAlgHom
  exact ⟨g.restrictScalars k,AlgHom.ext (fun a ↦ g.commutes a),congrArg Subtype.val h₁,congrArg Subtype.val h₂⟩
end
end Erdos104.SupportMonodromy
