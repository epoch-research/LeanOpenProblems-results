import Submission.Proof.Work.ResectionReadout8
import Submission.Proof.Work.SplitShore32
import Submission.Proof.Work.RootSlice

/-! # A fresh red section in its own affine coordinates





-/

noncomputable section
namespace Erdos1083.FreshRed28

open Module Set PolarClaims5 SplitShore32 ResectionReadout8 RealResection RQE

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {J : Type*} [Fintype J] {n e : ℕ}


abbrev unitChart (Z : Set (J → ℝ)) (j : J) : Set (J → ℝ) := Z ∩ {x | x j = 1}

section LinearReadout
variable {ℓ : V →ₗ[ℝ] ℝ} {U : Space V} (c : RootSlice.Chart ℓ U n)



def numerator : V →ₗ[ℝ] (Fin n → ℝ) :=
  c.A.leftInverse - ℓ.smulRight (c.A.leftInverse c.x0)

@[simp] theorem numerator_F (z : Fin n → ℝ) : numerator c (c.F z) = z := by
  rw [numerator, LinearMap.sub_apply, LinearMap.smulRight_apply, c.ell_F, one_smul,
    RootSlice.Chart.F, map_add, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr c.A_injective)]
  exact add_sub_cancel_left _ _

theorem numerator_slice (v : RootSlice.Slice ℓ U) : numerator c v.val = c.equiv.symm v :=
  (congrArg (numerator c) (c.F_equiv_symm v)).symm.trans (numerator_F c _)


theorem affine_basis (b : Basis J ℝ V) (q : V →ₗ[ℝ] ℝ) (v : V) :
    affine (fun j ↦ q (b j)) 0 (b.equivFun v) = q v := by
  simpa only [affine, add_zero, Basis.equivFun_apply, map_sum, map_smul, smul_eq_mul, mul_comm] using
    congrArg (fun y : V ↦ q y) (b.sum_repr v)


theorem readout_basis {D : Type*} (b : Basis J ℝ V) (q : V →ₗ[ℝ] (D → ℝ)) (g : V →ₗ[ℝ] ℝ) (v : V) :
    readout (fun d j ↦ q (b j) d) 0 (fun j ↦ g (b j)) 0 (b.equivFun v) = fun d ↦ q v d / g v := by
  funext d
  change affine (fun j ↦ q (b j) d) 0 (b.equivFun v) / affine _ 0 (b.equivFun v) = _
  rw [affine_basis b g]
  exact congrArg (· / g v) (affine_basis b ((LinearMap.proj d).comp q) v)



theorem readout_eq_coord (b : Basis J ℝ V) (v : RootSlice.Slice ℓ U) :
    readout (fun d j ↦ numerator c (b j) d) 0 (fun j ↦ ℓ (b j)) 0 (b.equivFun v.val) =
      c.equiv.symm v := by
  rw [readout_basis, numerator_slice, v.property.2]
  simp only [div_one]

end LinearReadout

section Shore
variable {B : LinearMap.BilinForm ℝ V} {X Y : Finset (Space V)} (s : Shore B X Y e)
  (c : RootSlice.Chart s.ell s.g.ker n)


def site (i : X) : Fin n → ℝ := c.equiv.symm ⟨s.x i, (s.x_mem i).2, s.x_grade i⟩



def support (b : Basis J ℝ V) (Z : Set (J → ℝ)) : Set (Fin n → ℝ) :=
  sectionImage (cutMatrix b s.g) (fun d j ↦ numerator c (b j) d) 0 (fun j ↦ s.ell (b j)) 0
    (⋃ j, unitChart Z j)



theorem coord_mem_support (b : Basis J ℝ V) {Z : Set (J → ℝ)} {U : Space V}
    (hU : b.equivFun '' (U : Set V) ⊆ Z) (v : RootSlice.Slice s.ell s.g.ker) (hv : v.val ∈ U) :
    c.equiv.symm v ∈ support s c b Z := by
  have hit : Hit (cutMatrix b s.g) (b.equivFun v.val) :=
    (mem_ker_iff_rows b s.g v.val).mp v.property.1
  have hp : affine (fun j ↦ s.ell (b j)) 0 (b.equivFun v.val) ≠ 0 := by
    rw [affine_basis, v.property.2]; exact one_ne_zero
  rw [← readout_eq_coord c b v]
  exact mem_sectionImage_of_old_submodule (U := U.map b.equivFun.toLinearMap)
    (fun d j ↦ numerator c (b j) d) hU (Submodule.mem_map_of_mem hv) hit hp

theorem site_mem_support (b : Basis J ℝ V) {Z : Set (J → ℝ)} (i : X)
    (hi : b.equivFun '' (i.val : Set V) ⊆ Z) : site s c i ∈ support s c b Z :=
  coord_mem_support s c b hi _ (s.x_mem i).1

end Shore

section NativeChart
variable {B : LinearMap.BilinForm ℝ V} {X Y : Finset (Space V)}
  (s : Shore B X Y e)



theorem ker_finrank (he : e < finrank ℝ V) (hn : finrank ℝ V - e - 1 = n) :
    finrank ℝ s.g.ker = n + 1 := by
  have hr := s.reg_top.1
  rw [top_inf_eq, finrank_top] at hr
  omega

variable [FiniteDimensional ℝ V]



def nativeChart (hr : finrank ℝ s.g.ker = n + 1) : RootSlice.Chart s.ell s.g.ker n :=
  RootSlice.chartOf s.ell s.g.ker hr s.x0 s.x0_mem s.x0_grade

end NativeChart

universe v




theorem exists_fresh_chart_bound (J : Type*) [Fintype J] (e n m : ℕ) :
    ∃ B' : ℕ, ∀ (k : Subfield ℝ) [Countable k] (Z : Set (J → ℝ)),
      (∀ j, HasFormat (RingHom.id ℝ) (unitChart Z j) m) →
      ∃ K : Subfield ℝ, k ≤ K ∧ Countable K ∧
        ∀ (h : ℕ), (∀ j, RealRank.dim (unitChart Z j) ≤ h) →
        ∀ {V : Type v} [AddCommGroup V] [Module ℝ V] (b : Basis J ℝ V)
          {B : LinearMap.BilinForm ℝ V} {X Y : Finset (Space V)} (s : Shore B X Y e),
          AlgebraicIndependent K (cutMatrix b s.g) → ∀ c : RootSlice.Chart s.ell s.g.ker n,
          RealRank.dim (support s c b Z) ≤ h - e ∧ Format ℝ (support s c b Z) B' := by
  obtain ⟨B', H⟩ := uniform_resection_charts (Fin e) J (Fin n) J m
  refine ⟨B', fun k _ Z hf ↦ ?_⟩
  obtain ⟨F, hc, go⟩ := H k (unitChart Z) hf
  refine ⟨F.toSubfield, fun x hx ↦ F.algebraMap_mem (⟨x, hx⟩ : k), hc, ?_⟩
  intro h hd V _ _ b B X Y s hi c
  simpa only [support, Fintype.card_fin] using
    go h hd (cutMatrix b s.g) hi (fun d j ↦ numerator c (b j) d) 0 (fun j ↦ s.ell (b j)) 0









theorem exists_fresh_shore (J : Type*) [Fintype J] (e n m : ℕ) :
    ∃ B' : ℕ, ∀ (k : Subfield ℝ) [Countable k] (Z : Set (J → ℝ)),
      (∀ j, HasFormat (RingHom.id ℝ) (unitChart Z j) m) →
      ∃ K : Subfield ℝ, k ≤ K ∧ Countable K ∧
        ∀ (h : ℕ), (∀ j, RealRank.dim (unitChart Z j) ≤ h) →
        ∀ {V : Type v} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
          (b : Basis J ℝ V) (B : LinearMap.BilinForm ℝ V), B.IsSymm →
          ∀ X Y : Finset (Space V), (∀ U ∈ X, finrank ℝ U = e + 1) →
          e < finrank ℝ V → finrank ℝ V - e - 1 = n →
          ∃ s : Shore B X Y e, AlgebraicIndependent K (cutMatrix b s.g) ∧
          ∃ (hr : finrank ℝ s.g.ker = n + 1) (S : Set (Fin n → ℝ)),
            RealRank.dim S ≤ h - e ∧ Format ℝ S B' ∧
            ∀ i : X, b.equivFun '' (i.val : Set V) ⊆ Z → site s (nativeChart s hr) i ∈ S := by
  obtain ⟨B', H⟩ := exists_fresh_chart_bound J e n m
  refine ⟨B', fun k _ Z hf ↦ ?_⟩
  obtain ⟨K, hle, hc, go⟩ := H k Z hf
  refine ⟨K, hle, hc, ?_⟩
  intro h hd V _ _ _ b B hB X Y hX he hn
  let : Countable K := hc
  obtain ⟨s, hi⟩ := exists_matrix_shore K b B hB X Y hX he
  have hr := ker_finrank s he hn
  let c := nativeChart s hr
  obtain ⟨hdim, hfmt⟩ := go h hd b s hi c
  exact ⟨s, hi, hr, support s c b Z, hdim, hfmt, site_mem_support s c b⟩

end Erdos1083.FreshRed28
