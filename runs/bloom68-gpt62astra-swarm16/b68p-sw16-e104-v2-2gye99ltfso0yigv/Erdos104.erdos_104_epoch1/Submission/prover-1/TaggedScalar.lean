import Submission.TaggedDegree
import Submission.ScalarEquation
open Polynomial IntermediateField
open Erdos104.ContactCount Erdos104.TaggedDegree Erdos104.ScalarEquation
namespace Erdos104.TaggedScalar
variable {k L : Type*} [Field k] [Field L] [Algebra k L]
def read (a b : Fin 3 → k) (Q R : L) (h : Fin 3 → L) (i : Fin 3) : L :=
  lin (a i) (b i) (Q+h i) (R+(h i)⁻¹)
structure Equation (k : Type*) [Field k] {L : Type*} [Field L] [Algebra k L]
    (s : Fin 3 → L) (D : ℕ) where
  H : MvPolynomial (Fin 3) k
  irreducible : Irreducible H
  vanish : MvPolynomial.aeval s H = 0
  totalDegree_le : H.totalDegree ≤ 12*D^3
  degree_le : ∀ i, H.degreeOf i ≤ 4*D^3
  pos_degree : ∀ i, 0 < H.degreeOf i
  kernel : ∀ p : MvPolynomial (Fin 3) k, MvPolynomial.aeval s p = 0 ↔ H ∣ p
theorem tag (f : Fin 3 → k[X][X]) (hf : ∀ i, f i ≠ 0) {D : ℕ}
    (hd : ∀ i, (Bivariate.equivMvPolynomial k (f i)).totalDegree ≤ D)
    (a b : Fin 3 → k) (hb : ∀ i, b i ≠ 0) (Q R : L) (hi : AlgebraicIndependent k ![Q,R])
    (h : Fin 3 → L) (dist : Function.Injective h) (hc : ∀ i, Contact (f i) Q R (h i))
    (hs : ∀ i, Transcendental k (read a b Q R h i)) : Nonempty (Equation k (read a b Q R h) D) := by
  let s := read a b Q R h
  obtain hh := deletion_bounds f hf D hd a b hb Q R hi h dist hc hs
  have indep (i : Fin 3) : AlgebraicIndependent k (fun j : {j // j ≠ i} ↦ s j) := (hh i).1
  have isAlg (i : Fin 3) : IsAlgebraic (rest k s i) (s i) := (hh i).2.1
  have hdep : ¬AlgebraicIndependent k s := by
    intro HI
    have htr := ((AlgebraicIndependent.iff_transcendental_adjoin_image (0:Fin 3)).mp HI).2
    apply htr
    rw [show s '' ({0}:Set (Fin 3))ᶜ = Set.range (fun j : {j:Fin 3 // j ≠ 0} ↦ s j) by ext; simp]
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (isAlg 0)
  obtain ⟨H,irr,van,nd,ker⟩ := exists_equation s indep hdep
  have leD i : H.degreeOf i ≤ 4*D^3 := (nd i).le.trans (hh i).2.2
  refine ⟨⟨H,irr,van,?_,leD,fun i ↦ (nd i).symm ▸ minpoly.natDegree_pos (isAlg i).isIntegral,ker⟩⟩
  apply Finset.sup_le
  intro m hm
  rw [Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ j:Fin 3, 4*D^3 := Finset.sum_le_sum (fun i _ ↦ (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (leD i))
    _ = _ := by simp; ring
end Erdos104.TaggedScalar
