import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Scalar solutions of a presentation by finitely supported relations
-/

namespace Erdos101.ScalarPresentation

open Module

noncomputable section

variable {E I : Type*} (R : E → I →₀ ℝ)

def relationSpan : Submodule ℝ (I →₀ ℝ) := Submodule.span ℝ (Set.range R)

abbrev U := (I →₀ ℝ) ⧸ relationSpan R

def u (i : I) : U R := (relationSpan R).mkQ (Finsupp.single i 1)

def Y : Submodule ℝ (I → ℝ) :=
  ((relationSpan R).dualAnnihilator.comap (Finsupp.llift ℝ ℝ ℝ I).toLinearMap).copy
    {z | ∀ e, (R e).sum (fun i a => a * z i) = 0} (by
      ext z
      change _ ↔ Finsupp.llift ℝ ℝ ℝ I z ∈
        ((Submodule.span ℝ (Set.range R)).dualAnnihilator : Set _)
      rw [Submodule.coe_dualAnnihilator_span]
      change _ ↔ Set.range R ⊆ (Finsupp.llift ℝ ℝ ℝ I z).ker
      rw [Set.range_subset_iff]
      rfl)


def dualEquivY : Dual ℝ (U R) ≃ₗ[ℝ] Y R :=
  (relationSpan R).dualQuotEquivDualAnnihilator ≪≫ₗ
    ((Finsupp.llift ℝ ℝ ℝ I).ofSubmodule' (relationSpan R).dualAnnihilator).symm ≪≫ₗ
    LinearEquiv.ofEq _ _ (Submodule.copy_eq _ _ _).symm

@[simp] theorem dualEquivY_apply (φ : Dual ℝ (U R)) (i : I) :
    (dualEquivY R φ : I → ℝ) i = φ (u R i) := rfl

@[simp] theorem dualEquivY_symm_apply_u (z : Y R) (i : I) :
    (dualEquivY R).symm z (u R i) = (z : I → ℝ) i := by
  rw [← dualEquivY_apply, LinearEquiv.apply_symm_apply]

theorem finiteDimensional_U_iff : FiniteDimensional ℝ (U R) ↔ FiniteDimensional ℝ (Y R) :=
  (Module.finite_dual_iff ℝ).symm.trans (Module.Finite.equiv_iff (dualEquivY R))

theorem finiteDimensional_U [FiniteDimensional ℝ (Y R)] : FiniteDimensional ℝ (U R) :=
  (finiteDimensional_U_iff R).mpr inferInstance

theorem finrank_U : finrank ℝ (U R) = finrank ℝ (Y R) :=
  Subspace.dual_finrank_eq.symm.trans (dualEquivY R).finrank_eq

theorem span_u : Submodule.span ℝ (Set.range (u R)) = ⊤ := by
  change Submodule.span ℝ (Set.range ((relationSpan R).mkQ ∘
    (Finsupp.basisSingleOne : Basis I ℝ (I →₀ ℝ)))) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
    Submodule.range_mkQ]

variable {d : ℕ}

structure IsPivot (p : Fin d → I) : Prop where
  linearIndependent : LinearIndependent ℝ (u R ∘ p)
  span_eq : Submodule.span ℝ (Set.range (u R ∘ p)) = ⊤

variable {R} {p : Fin d → I}

def IsPivot.basis (hp : IsPivot R p) : Basis (Fin d) ℝ (U R) :=
  Basis.mk hp.linearIndependent hp.span_eq.ge

@[simp] theorem IsPivot.basis_apply (hp : IsPivot R p) (j : Fin d) :
    hp.basis j = u R (p j) := Basis.mk_apply ..


theorem isPivot_iff_linearIndependent [FiniteDimensional ℝ (Y R)]
    (hd : finrank ℝ (Y R) = d) : IsPivot R p ↔ LinearIndependent ℝ (u R ∘ p) := by
  let := finiteDimensional_U R
  exact ⟨IsPivot.linearIndependent, fun hi => ⟨hi, hi.span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, finrank_U, hd])⟩⟩

variable (R)

theorem exists_isPivot_of_finrank_eq [FiniteDimensional ℝ (Y R)] (hd : finrank ℝ (Y R) = d) :
    ∃ p : Fin d → I, IsPivot R p := by
  let := finiteDimensional_U R
  obtain ⟨κ, a, -, hs, hi⟩ := exists_linearIndependent' ℝ (u R)
  let b : Basis κ ℝ (U R) := Basis.mk hi (hs.trans (span_u R)).ge
  let e := (Module.finBasisOfFinrankEq ℝ (U R) ((finrank_U R).trans hd)).indexEquiv b
  exact ⟨a ∘ e, (isPivot_iff_linearIndependent hd).mpr (hi.comp e e.injective)⟩

theorem exists_isPivot [FiniteDimensional ℝ (Y R)] :
    ∃ p : Fin (finrank ℝ (Y R)) → I, IsPivot R p := exists_isPivot_of_finrank_eq R rfl




def Represents (p : Fin d → I) (i : I) (c : Fin d → ℝ) : Prop :=
  ∑ j, c j • u R (p j) = u R i

variable {R} {i : I} {c : Fin d → ℝ}

theorem represents_iff_sub_mem : Represents R p i c ↔
    Finsupp.single i 1 - (∑ j, c j • Finsupp.single (p j) 1) ∈ relationSpan R := by
  calc
    Represents R p i c ↔ (relationSpan R).mkQ (Finsupp.single i 1) =
        (relationSpan R).mkQ (∑ j, c j • Finsupp.single (p j) 1) := by
      simp only [Represents, u, map_sum, map_smul, eq_comm]
    _ ↔ _ := Submodule.Quotient.eq _


theorem mem_relationSpan_iff_exists_block {r : I →₀ ℝ} : r ∈ relationSpan R ↔
    ∃ (n : ℕ) (t : Fin n → E) (a : Fin n → ℝ), ∑ k, a k • R (t k) = r := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
    let e := (Fintype.equivFin a.support).symm
    refine ⟨_, fun k => e k, fun k => a (e k), ?_⟩
    exact (e.sum_comp (fun k : a.support => a k • R k)).trans
      ((a.support.sum_coe_sort (fun k => a k • R k)).trans ha)
  · rintro ⟨n, t, a, rfl⟩
    exact (relationSpan R).sum_mem fun k _ =>
      (relationSpan R).smul_mem _ (Submodule.subset_span ⟨t k, rfl⟩)

theorem represents_iff_exists_block : Represents R p i c ↔
    ∃ (n : ℕ) (t : Fin n → E) (a : Fin n → ℝ), ∀ l : I,
      (∑ j, c j * Finsupp.single (p j) (1 : ℝ) l) + ∑ k, a k * R (t k) l =
        Finsupp.single i 1 l := by
  rw [represents_iff_sub_mem, mem_relationSpan_iff_exists_block]
  simp only [eq_sub_iff_add_eq', Finsupp.ext_iff, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]

def IsPivot.coeff (hp : IsPivot R p) (i : I) : Fin d → ℝ := hp.basis.repr (u R i)

theorem IsPivot.represents_coeff (hp : IsPivot R p) (i : I) : Represents R p i (hp.coeff i) := by
  simpa only [Represents, IsPivot.coeff, hp.basis_apply] using hp.basis.sum_repr (u R i)

theorem IsPivot.represents_iff (hp : IsPivot R p) : Represents R p i c ↔ c = hp.coeff i := by
  constructor
  · intro hc
    have h : ∑ j, c j • hp.basis j = u R i := by simpa only [hp.basis_apply, Represents] using hc
    exact (hp.basis.repr_sum_self c).symm.trans
      (congrArg (fun q : U R => (hp.basis.repr q : Fin d → ℝ)) h)
  · rintro rfl
    exact hp.represents_coeff i


theorem isPivot_iff_forall_exists_represents (hd : finrank ℝ (Y R) = d) :
    IsPivot R p ↔ ∀ i, ∃ c, Represents R p i c := by
  constructor
  · exact fun hp i => ⟨hp.coeff i, hp.represents_coeff i⟩
  · intro hc
    have hs : Submodule.span ℝ (Set.range (u R ∘ p)) = ⊤ := by
      apply top_unique
      rw [← span_u R, Submodule.span_le, Set.range_subset_iff]
      exact fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).mpr (hc i)
    exact ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hs.ge
      (by rw [Fintype.card_fin, finrank_U, hd]), hs⟩


def IsPivot.rowBasis (hp : IsPivot R p) : Basis (Fin d) ℝ (Y R) :=
  hp.basis.dualBasis.map (dualEquivY R)

@[simp] theorem IsPivot.rowBasis_apply (hp : IsPivot R p) (j : Fin d) (i : I) :
    (hp.rowBasis j : I → ℝ) i = hp.coeff i j := by
  rw [IsPivot.rowBasis, Basis.map_apply, dualEquivY_apply, Basis.dualBasis_apply]
  rfl

@[simp] theorem IsPivot.rowBasis_repr (hp : IsPivot R p) (z : Y R) (j : Fin d) :
    hp.rowBasis.repr z j = (z : I → ℝ) (p j) := by
  rw [IsPivot.rowBasis, Basis.map_repr, LinearEquiv.trans_apply, Basis.dualBasis_repr,
    hp.basis_apply, dualEquivY_symm_apply_u]


variable {x : I → Fin d → ℝ}

theorem IsPivot.rowBasis_apply_of_represents (hp : IsPivot R p)
    (hx : ∀ i, Represents R p i (x i)) (j : Fin d) (i : I) :
    (hp.rowBasis j : I → ℝ) i = x i j :=
  (hp.rowBasis_apply j i).trans (congrFun (hp.represents_iff.mp (hx i)).symm j)

theorem IsPivot.basisRows_eq (hp : IsPivot R p) (hx : ∀ i, Represents R p i (x i)) :
    Matrix.of (fun j => (hp.rowBasis j : I → ℝ)) = Matrix.of (fun j i => x i j) :=
  Matrix.ext (hp.rowBasis_apply_of_represents hx)


theorem IsPivot.reconstruct (hp : IsPivot R p) (hx : ∀ i, Represents R p i (x i))
    (z : Y R) (i : I) : (z : I → ℝ) i = ∑ j, (z : I → ℝ) (p j) * x i j := by
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, hp.rowBasis_repr, hp.rowBasis_apply_of_represents hx] using
    congrArg (fun w : Y R => (w : I → ℝ) i) (hp.rowBasis.sum_repr z).symm





end

end Erdos101.ScalarPresentation
