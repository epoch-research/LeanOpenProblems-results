import Submission.FoldReadout
open Filter Polynomial Erdos104.ContactCount Erdos104.PhysicalTags Erdos104.PhysicalDictionary
open Erdos104.ScalarAxis Erdos104.TaggedScalar
namespace Erdos104.DictReceiver
noncomputable section
abbrev T := FractionRing (MvPolynomial (Fin 2) ℂ)
abbrev L := AlgebraicClosure T
def generic : Fin 2 → L := fun i ↦ algebraMap T L (algebraMap (MvPolynomial (Fin 2) ℂ) T (MvPolynomial.X i))
theorem generic_pair : AlgebraicIndependent ℂ ![generic 0,generic 1] := by
  let j := IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin 2) ℂ) T
  let k := IsScalarTower.toAlgHom ℂ T L
  have h := ((MvPolynomial.algebraicIndependent_X (Fin 2) ℂ).map' (f := j) (IsFractionRing.injective _ _)).map' (f := k) k.injective
  convert h using 1
  funext i; fin_cases i <;> rfl
theorem scalar_dictionary (f : Fin 3 → ℂ[X][X]) (hf : ∀ i, Irreducible (f i))
    (hpos : ∀ i, 0 < (f i).natDegree) {D : ℕ} (hd : ∀ i,(Bivariate.equivMvPolynomial ℂ (f i)).totalDegree ≤ D)
    {extra : ℝ → Prop} (addTests : ∀ᶠ t in cofinite, extra t) (sites : Finset ℂ) :
    let TTag := Tag f (generic 0) (generic 1)
    Finite TTag ∧ Nat.card TTag ≤ (2*D)^3 ∧
    ∃ B : Finset ℂ, B.card ≤ 6*D ∧ ∃ t : ℝ, extra t ∧ Set.InjOn (fun p : ℂ ↦ p.re+t*p.im) sites ∧
      ∃ eq : (y : TTag) → Equation ℂ (TaggedScalar.read (fun _ ↦ a t) (fun _ ↦ b t) (generic 0) (generic 1) y.val) D,
        ∀ q : ℂ, q ∉ B → ∀ p : Fin 3 → ℂ, Function.Injective p →
          (∀ i, ‖p i-q‖ = 1) → (∀ i, UnaryCurve.OnCurve (f i) (p i) (star (p i))) →
          ∃ y : TTag, MvPolynomial.eval (fun i ↦ (((p i).re+t*(p i).im:ℝ):ℂ)) (eq y).H = 0 := by
  obtain ⟨hfT,hcard,B,hB,h⟩ := eventually_dictionary f hf hpos hd generic_pair (fun _ ↦ IsAlgClosed.splits _)
  refine ⟨hfT,hcard,B,hB,?_⟩
  have Hinj : ∀ᶠ t in cofinite, Set.InjOn (fun p : ℂ ↦ p.re+t*p.im) sites := by
    have ht (i j : sites) : ∀ᶠ t in cofinite, i ≠ j → i.1.re+t*i.1.im ≠ j.1.re+t*j.1.im := by
      by_cases h : i = j
      · exact .of_forall fun _ hn ↦ (hn h).elim
      · exact (separates (Subtype.val_injective.ne h)).mono fun _ h _ ↦ h
    refine (eventually_all.mpr fun i ↦ eventually_all.mpr (ht i)).mono fun t ht x hx y hy he ↦ ?_
    exact Classical.byContradiction (fun ne ↦ ht ⟨x,hx⟩ ⟨y,hy⟩ (fun h ↦ ne (congrArg Subtype.val h)) he)
  obtain ⟨t,⟨eq,he⟩,hex,ht⟩ := (h.and (addTests.and Hinj)).exists
  refine ⟨t,hex,ht,eq,fun q hq p hp dist hc ↦ he q hq p hp (fun i ↦ ?_) hc⟩
  change (p i-q)*((starRingEnd ℂ) (p i-q))=1
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,dist]; norm_num
end
end Erdos104.DictReceiver
