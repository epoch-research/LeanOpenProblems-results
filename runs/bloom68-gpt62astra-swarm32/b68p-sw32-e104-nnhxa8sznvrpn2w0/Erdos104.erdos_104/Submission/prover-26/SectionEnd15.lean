import Submission.SlotRealization19
import Submission.PureField15
import Submission.SectionCert15
import Submission.SectionRank15
import Submission.SectionUnary15
/-! The Hall/Galois endpoint applied directly to three algebraic primaries on a
real split-unit section. The ambient field may have any transcendence degree;
the only normal extension used is standard, and the irreducible support and
section hypotheses have been discharged. -/
open Polynomial Polynomial.Bivariate IntermediateField
open scoped Polynomial.Bivariate
namespace Erdos104.Section
open SectionJoin19 SlotRealization19
noncomputable section
variable {k E Ω : Type*} [Field k] [Field E] [Algebra k E] [Field Ω]
variable [Algebra (RatFunc k) Ω] [Algebra k Ω] [IsScalarTower k (RatFunc k) Ω]
variable [IsAlgClosed Ω] [Algebra.IsAlgebraic (RatFunc k) Ω] [CharZero k] [CharZero E]

/-- The three independently paired Taylor residue tests used by `SlotRealization19`.
No joint three-way residue embedding is being assumed. -/
def AllAt (k Ω : Type*) [Field k] [Field Ω] [Algebra (RatFunc k) Ω] [Algebra k Ω]
    {E : Type*} [Field E] [Algebra k E] (z w a : Fin 3 → E) : Prop :=
  ∀ (i j : Fin 3), i ≠ j →
    ∀ (e : slotField k (z i) (w i) (a i) →ₐ[k] Ω) (f : slotField k (z j) (w j) (a j) →ₐ[k] Ω),
    e (slotZ k (z i) (w i) (a i)) = algebraMap (RatFunc k) Ω RatFunc.X →
    f (slotZ k (z j) (w j) (a j)) = algebraMap (RatFunc k) Ω RatFunc.X →
    e (slotW k (z i) (w i) (a i)) ≠ f (slotW k (z j) (w j) (a j)) →
    e (slotA k (z i) (w i) (a i)) + f (slotA k (z j) (w j) (a j)) = 0

/-- No supplied ambient normality, embedding, relative-closure hypothesis, or
section certificates. Irreducibility is preserved on adjoining the extra independent
parameters needed to get a true normal extension. -/
theorem not_all_at_of_symmetric {u v : E} (hgen : AlgebraicIndependent k ![u,v])
    (z w a : Fin 3 → E) (hz : ∀ i, Transcendental k (z i)) (hinj : Function.Injective z)
    (hunit : ∀ i, (z i-u)*(w i-v)=1) (Γ : Fin 3 → k[X][Y]) (hir : ∀ i, Irreducible (Γ i))
    (hd : ∀ i, (Γ i).natDegree ≠ 0) (hroot : ∀ i, curveVal (algebraMap k E) (z i) (w i) (Γ i)=0)
    (hrd : ∀ i, (swap (Γ i)).natDegree = (Γ i).natDegree) (halg : ∀ i, IsAlgebraic k⟮z i⟯ (a i))
    (ha : ∀ i, a i ≠ 0) (hrel : ∀ D : Derivation k E E, ∑ i, a i*D (z i) = 0) : ¬ AllAt k Ω z w a := by
  let K := k⟮u,v⟯
  let u' : K := ⟨u,mem_adjoin_pair_left k u v⟩
  let v' : K := ⟨v,mem_adjoin_pair_right k u v⟩
  obtain ⟨ι,b,hb⟩ := exists_isTranscendenceBasis' K E
  let B := adjoin K (Set.range b)
  let L := AlgebraicClosure E
  let φ := IsScalarTower.toAlgHom k E L
  have : IsScalarTower k B E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k B L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K B L := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic B E := hb.isAlgebraic_field
  have : Algebra.IsAlgebraic B L := Algebra.IsAlgebraic.trans B E L
  have : IsAlgClosure B L := ⟨inferInstance,inferInstance⟩
  let uB := algebraMap K B u'; let vB := algebraMap K B v'
  have hg : AlgebraicIndependent k ![algebraMap B L uB,algebraMap B L vB] := by
    convert hgen.map' φ.injective using 1
    ext i; fin_cases i <;> rfl
  have hs i : (φ (z i) - algebraMap B L uB) * (φ (w i) - algebraMap B L vB) = 1 := by
    change (φ (z i)-φ u)*(φ (w i)-φ v)=1
    simpa using congrArg φ (hunit i)
  have cert i : Nonempty (SectionCert uB vB (Γ i) L) := by
    obtain ⟨q,hi,hd',hf⟩ := exists_section_cert L hgen (hir i) (hd i) (hrd i)
    refine ⟨⟨q.map (algebraMap K B),irreducible_adjoin_pure hb.1 hi,?_,?_⟩⟩
    · exact (natDegree_map_eq_of_injective (algebraMap K B).injective _).trans hd'
    · intro x; rw [aeval_map_algebraMap]; exact hf x
  exact not_all_at_of_section (Ω:=Ω) φ hg z w a hz hinj hs Γ hir hd hroot
    (fun i ↦ Classical.choice (cert i)) halg ha hrel

/-- Geometric endpoint from unary algebraicity and real structure. Only one
transcendental center coordinate and one independent primary pair are needed for
the needed center rank; the support equations and their bidegrees are constructed. -/
theorem not_all_at_of_real {u v : E} (hu : Transcendental k u)
    (z w a : Fin 3 → E) (hpair : AlgebraicIndependent k ![z 0,z 1])
    (hz : ∀ i, Transcendental k (z i)) (hinj : Function.Injective z)
    (hunit : ∀ i, (z i-u)*(w i-v)=1) (hw : ∀ i, IsAlgebraic k⟮z i⟯ (w i))
    (c : k ≃+* k) (τ : E ≃+* E) (hC : τ.toRingHom.comp (algebraMap k E) = (algebraMap k E).comp c.toRingHom)
    (hzw : ∀ i, τ (z i) = w i) (hwz : ∀ i, τ (w i) = z i)
    (halg : ∀ i, IsAlgebraic k⟮z i⟯ (a i)) (ha : ∀ i, a i ≠ 0)
    (hrel : ∀ D : Derivation k E E, ∑ i, a i*D (z i) = 0) : ¬ AllAt k Ω z w a := by
  choose Γ hir hd hroot using fun i ↦ exists_irreducible_support (hz i) (hw i)
  have hgen := algebraicIndependent_center_of_supported_pair hu hpair (hir 0).ne_zero
    (show (z 0,w 0) ∈ fiber u v (Γ 0) from ⟨hunit _,hroot _⟩) (hir 1).ne_zero
    (show (z 1,w 1) ∈ fiber u v (Γ 1) from ⟨hunit _,hroot _⟩)
  exact not_all_at_of_symmetric hgen z w a hz hinj hunit Γ hir hd hroot
    (fun i ↦ (real_bidegree (hir i) (hz i) (hroot i) c τ hC (hzw i) (hwz i)).symm) halg ha hrel

end
end Erdos104.Section
