import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
noncomputable section
open Polynomial
namespace Erdos104.FoldConvention
variable {R : Type*} [CommSemiring R]
section Layer
variable {n : ℕ} {A : Type*} [CommSemiring A] [Algebra R A]
  (e : MvPolynomial (Fin n) R ≃ₐ[R] A)
private def layer : MvPolynomial (Fin (n + 1)) R ≃ₐ[R] A[X] :=
  (MvPolynomial.finSuccEquiv R n).trans (Polynomial.mapAlgEquiv e)
private theorem layer_X_zero : layer e (MvPolynomial.X 0) = X := by
  simp [layer, MvPolynomial.finSuccEquiv_X_zero]
private theorem layer_X_succ (j : Fin n) :
    layer e (MvPolynomial.X j.succ) = C (e (MvPolynomial.X j)) := by
  simp [layer, MvPolynomial.finSuccEquiv_X_succ]
private theorem coeff_layer (p : MvPolynomial (Fin (n + 1)) R) (i : ℕ) :
    (layer e p).coeff i = e ((MvPolynomial.finSuccEquiv R n p).coeff i) :=
  Polynomial.coeff_map ..
private theorem natDegree_layer (p : MvPolynomial (Fin (n + 1)) R) :
    (layer e p).natDegree = p.degreeOf 0 :=
  (Polynomial.natDegree_map_eq_of_injective (f := e.toRingHom) e.injective _).trans
    (MvPolynomial.natDegree_finSuccEquiv p)
private theorem degreeOf_succ_le_iff (p : MvPolynomial (Fin (n + 1)) R) (j : Fin n) (d : ℕ) :
    p.degreeOf j.succ ≤ d ↔ ∀ i, ((MvPolynomial.finSuccEquiv R n p).coeff i).degreeOf j ≤ d := by
  constructor
  · exact fun h i => (MvPolynomial.degreeOf_coeff_finSuccEquiv p j i).trans h
  · intro h
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro m hm
    have ht : m.tail ∈ ((MvPolynomial.finSuccEquiv R n p).coeff (m 0)).support :=
      MvPolynomial.mem_support_coeff_finSuccEquiv.mpr (by simpa only [Finsupp.cons_tail] using hm)
    exact MvPolynomial.degreeOf_le_iff.mp (h (m 0)) m.tail ht
end Layer
def pack (R : Type*) [CommSemiring R] : MvPolynomial (Fin 3) R ≃ₐ[R] R[X][X][X] :=
  layer (layer (layer (MvPolynomial.isEmptyAlgEquiv R (Fin 0))))
@[simp] theorem pack_C (r : R) : pack R (MvPolynomial.C r) = C (C (C r)) :=
  (pack R).commutes r
@[simp] theorem pack_X_zero : pack R (MvPolynomial.X 0) = X := layer_X_zero _
@[simp] theorem pack_X_one : pack R (MvPolynomial.X 1) = C X := by
  rw [pack, show (1 : Fin 3) = (0 : Fin 2).succ from rfl, layer_X_succ, layer_X_zero]
@[simp] theorem pack_X_two : pack R (MvPolynomial.X 2) = C (C X) := by
  rw [pack, show (2 : Fin 3) = (0 : Fin 1).succ.succ from rfl, layer_X_succ, layer_X_succ,
    layer_X_zero]
theorem irreducible_pack_iff (H : MvPolynomial (Fin 3) R) :
    Irreducible (pack R H) ↔ Irreducible H := MulEquiv.irreducible_iff (pack R)
variable (H : MvPolynomial (Fin 3) R)
theorem natDegree_pack : (pack R H).natDegree = H.degreeOf 0 := natDegree_layer _ H
theorem degreeOf_one_le_iff (d : ℕ) :
    H.degreeOf 1 ≤ d ↔ ∀ i, ((pack R H).coeff i).natDegree ≤ d := by
  simp only [pack, coeff_layer, natDegree_layer]
  exact degreeOf_succ_le_iff H (0 : Fin 2) d
theorem degreeOf_two_le_iff (d : ℕ) :
    H.degreeOf 2 ≤ d ↔ ∀ i j, (((pack R H).coeff i).coeff j).natDegree ≤ d := by
  simp only [pack, coeff_layer, natDegree_layer]
  exact (degreeOf_succ_le_iff H (1 : Fin 2) d).trans
    (forall_congr' fun i => degreeOf_succ_le_iff ((MvPolynomial.finSuccEquiv R 2 H).coeff i)
      (0 : Fin 1) d)
theorem positive_outer (h : H.degreeOf 0 ≠ 0) : 0 < (pack R H).natDegree :=
  (natDegree_pack H).symm ▸ Nat.pos_of_ne_zero h
theorem positive_middle (h : H.degreeOf 1 ≠ 0) : ∃ i, 0 < ((pack R H).coeff i).natDegree := by
  have hn := mt (degreeOf_one_le_iff H 0).mpr (Nat.not_le.mpr (Nat.pos_of_ne_zero h))
  simpa only [not_forall, not_le] using hn
theorem bounds_of_totalDegree_le {d : ℕ} (h : H.totalDegree ≤ d) :
    (pack R H).natDegree ≤ d ∧ (∀ i, ((pack R H).coeff i).natDegree ≤ d) ∧
      ∀ i j, (((pack R H).coeff i).coeff j).natDegree ≤ d :=
  ⟨(natDegree_pack H).le.trans ((H.degreeOf_le_totalDegree 0).trans h),
   (degreeOf_one_le_iff H d).mp ((H.degreeOf_le_totalDegree 1).trans h),
   (degreeOf_two_le_iff H d).mp ((H.degreeOf_le_totalDegree 2).trans h)⟩
variable {S : Type*} [CommSemiring S] [Algebra R S]
theorem eval₂RingHom_comp_pack (a b c : S) :
    (eval₂RingHom (eval₂RingHom (eval₂RingHom (algebraMap R S) a) b) c).comp (pack R).toRingHom =
      (MvPolynomial.aeval ![c,b,a]).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro i
    fin_cases i <;> simp
theorem eval₂RingHom_pack (a b c : S) :
    (eval₂RingHom (eval₂RingHom (eval₂RingHom (algebraMap R S) a) b) c) (pack R H) =
      MvPolynomial.aeval ![c,b,a] H :=
  RingHom.congr_fun (eval₂RingHom_comp_pack (R := R) a b c) H
end Erdos104.FoldConvention
