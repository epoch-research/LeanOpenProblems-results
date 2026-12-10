import Submission.Proof.SeedSeparatorRoot
import Mathlib.Data.Finsupp.Weight
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Descent from sheet interpolation to a monomial basis over the coefficient field -/
namespace Audit104.SeedSeparator
noncomputable section
open MvPolynomial Module Submodule
open scoped Classical

/-- Exponents through *total*, not partial, degree `a`. -/
abbrev Exponents (h a : ℕ) := { m : Fin h →₀ ℕ // ∑ i, m i ≤ a }

def monomialValue {R : Type*} [CommMonoid R] {h : ℕ} (s : Fin h → R) (m : Fin h →₀ ℕ) : R :=
  ∏ i, s i ^ m i

def boundedValues {R : Type*} [CommMonoid R] {h : ℕ} (s : Fin h → R) (a : ℕ) : Set R :=
  Set.range fun m : Exponents h a ↦ monomialValue s m.1

private theorem weight_le {h : ℕ} {L : Type*} [CommSemiring L] {p : Poly h L}
    {m : Fin h →₀ ℕ} (hm : m ∈ p.support) : ∑ i, m i ≤ p.totalDegree := by
  rw [← Finsupp.degree_eq_sum]; exact le_totalDegree hm

/-- The evaluation columns of bounded monomials interpolate *arbitrary* data
on any finite selected set of distinct isolated roots. -/
theorem span_on_sheets {ι J L : Type*} [Fintype ι] [Finite J] [Field L] [IsAlgClosed L] {h D : ℕ}
    (f : ι → Poly h L) (hd : ∀ l, (f l).totalDegree ≤ D) (v : J → Fin h → L)
    (hinj : Function.Injective v) (hv : ∀ j, IsIsolatedRoot f (v j)) :
    span L (boundedValues (fun i j ↦ v j i) (h * (D-1))) = ⊤ := by
  let S := span L (boundedValues (fun i j ↦ v j i) (h * (D-1)))
  apply top_unique; rw [← (Pi.basisFun L J).span_eq]; apply span_le.mpr
  rintro _ ⟨j, rfl⟩
  obtain ⟨p, hp, h₁, h₀⟩ := exists_separator f hd _ (hv j)
  have he : (Pi.basisFun L J) j = ∑ m ∈ p.support, coeff m p •
      monomialValue (fun i j ↦ v j i) m := by
    funext k
    calc
      (Pi.basisFun L J) j k = eval (v k) p := by
        rw [Pi.basisFun_apply, Pi.single_apply]; split
        · next hk => simpa only [hk] using h₁.symm
        · next hk => exact (h₀ _ (hv k).1 (hinj.ne hk)).symm
      _ = _ := by simp [eval_eq', monomialValue, Finset.sum_apply, Finset.prod_apply]
  rw [he]; apply S.sum_mem
  intro m hm; apply S.smul_mem
  exact subset_span ⟨⟨m, (weight_le hm).trans hp⟩, rfl⟩

section Field
variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]

private theorem sheet_injective {h : ℕ} (s : Fin h → F) (hg : IntermediateField.adjoin K (Set.range s) = ⊤) :
    Function.Injective (fun (e : F →ₐ[K] L) ↦ (fun i ↦ e (s i))) := by
  intro e e' he; ext x
  have hx : x ∈ IntermediateField.adjoin K (Set.range s) := hg ▸ IntermediateField.mem_top
  refine IntermediateField.adjoin_induction K (p := fun x _ ↦ e x = e' x) ?_ (fun c ↦ by simp)
    (fun _ _ _ _ ha hb ↦ by simp [ha,hb]) (fun _ _ ha ↦ by simp [ha])
    (fun _ _ _ _ ha hb ↦ by simp [ha,hb]) hx
  rintro _ ⟨i, rfl⟩; exact congrFun he i

variable [FiniteDimensional K F] [Algebra.IsSeparable K F] [IsAlgClosed L]

/-- A generating set after evaluating in the product of the embeddings contains
an actual basis *before* extending scalars. -/
theorem basis_in_of_embedding_span (t : Set F)
    (ht : span L ((fun x (e : F →ₐ[K] L) ↦ e x) '' t) = ⊤) :
    ∃ b : Basis (Fin (finrank K F)) K F, ∀ i, b i ∈ t := by
  let ψ := LinearMap.pi (fun (e : F →ₐ[K] L) ↦ e.toLinearMap)
  obtain ⟨z,hz,hsp,hli⟩ := exists_linearIndependent L (ψ '' t)
  let B : Basis z L ((F →ₐ[K] L) → L) := .mk hli (by simpa using (hsp.trans ht).ge)
  let := FiniteDimensional.fintypeBasisIndex B
  have hc : Fintype.card z = finrank K F := (finrank_eq_card_basis B).symm.trans
    ((finrank_pi L).trans (AlgHom.card K F L))
  choose x hx he using fun j : z ↦ hz j.2
  have hli' : LinearIndependent K x := .of_comp ψ (by
    have eq : ψ ∘ x = Subtype.val := funext he
    rw [eq]; exact hli.restrict_scalars' K)
  let b := basisOfLinearIndependentOfCardEqFinrank' x hli' hc
  exact ⟨b.reindex (Fintype.equivFinOfCardEq hc), fun i ↦ by simpa [b] using hx ((Fintype.equivFinOfCardEq hc).symm i)⟩

/-- Finite separable form, usable for instance for `K = k(T)` in characteristic
zero. All degree hypotheses apply to the given equations, not to an eliminant. -/
theorem exists_monomial_basis {ι : Type*} [Fintype ι] {h D : ℕ} (f : ι → Poly h K)
    (hd : ∀ l, (f l).totalDegree ≤ D) (s : Fin h → F)
    (hg : IntermediateField.adjoin K (Set.range s) = ⊤)
    (hiso : ∀ e : F →ₐ[K] L, IsIsolatedRoot (fun l ↦ map (algebraMap K L) (f l)) (fun i ↦ e (s i))) :
    ∃ b : Basis (Fin (finrank K F)) K F, ∀ i, b i ∈ boundedValues s (h * (D-1)) := by
  have hs := span_on_sheets _ (fun l ↦ (show (map (algebraMap K L) (f l)).totalDegree ≤ (f l).totalDegree
    from Finset.sup_mono (support_map_subset ..)).trans (hd l)) _ (sheet_injective s hg) hiso
  apply basis_in_of_embedding_span (L := L)
  convert hs using 2
  ext y
  constructor
  · rintro ⟨_, ⟨m,rfl⟩,rfl⟩; exact ⟨m, by ext e; simp [monomialValue, Finset.prod_apply]⟩
  · rintro ⟨m,rfl⟩; exact ⟨_, ⟨m,rfl⟩, by ext e; simp [monomialValue, Finset.prod_apply]⟩

theorem span_boundedValues {ι : Type*} [Fintype ι] {h D : ℕ} (f : ι → Poly h K)
    (hd : ∀ l, (f l).totalDegree ≤ D) (s : Fin h → F)
    (hg : IntermediateField.adjoin K (Set.range s) = ⊤)
    (hiso : ∀ e : F →ₐ[K] L, IsIsolatedRoot (fun l ↦ map (algebraMap K L) (f l)) (fun i ↦ e (s i))) :
    span K (boundedValues s (h * (D-1))) = ⊤ := by
  obtain ⟨b,hb⟩ := exists_monomial_basis f hd s hg hiso
  apply top_unique; rw [← b.span_eq]; exact span_mono (Set.range_subset_iff.mpr hb)

end Field
end
end Audit104.SeedSeparator
