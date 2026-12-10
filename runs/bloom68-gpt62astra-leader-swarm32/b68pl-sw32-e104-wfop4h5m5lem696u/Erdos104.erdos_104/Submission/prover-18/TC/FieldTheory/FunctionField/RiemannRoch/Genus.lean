/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Submission.TC.FieldTheory.FunctionField.Divisor.ProductFormula

public section

open scoped IntermediateField

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private theorem exists_growth_ladder (hF : IsFunctionField k F) :
    ∃ (B C : Divisor k F) (n : ℕ), 0 < n ∧ Divisor.degree B = n ∧ 0 ≤ C ∧
      ∀ l : ℕ, n * (l + 1) ≤ Divisor.dim (l • B + C) := by
  classical
  obtain ⟨x, hx⟩ := hF.exists_transcendental
  have hfin : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx isAlgebraic_zero
  obtain ⟨n, hnrank⟩ : ∃ n : ℕ, Module.finrank k⟮x⟯ F = n := ⟨_, rfl⟩
  have hn : 0 < n := hnrank ▸ Module.finrank_pos
  obtain ⟨u⟩ : Nonempty (Module.Basis (Fin n) k⟮x⟯ F) :=
    ⟨Module.finBasisOfFinrankEq k⟮x⟯ F hnrank⟩
  obtain ⟨c, hcval⟩ : ∃ w : Fin n → Fˣ, ∀ i, (w i : F) = u i :=
    ⟨fun i ↦ Units.mk0 (u i) (u.ne_zero i), fun _ ↦ rfl⟩
  refine ⟨Divisor.poles hF (Units.mk0 x hx0), ∑ i : Fin n, Divisor.poles hF (c i), n, hn,
    ?_, ?_, ?_⟩
  · have h := Divisor.degree_poles hF (Units.mk0 x hx0) hx
    rwa [Units.val_mk0, hnrank] at h
  · exact Finset.sum_nonneg fun i _ ↦
      WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF (c i))
  · intro l
    have hC : ∀ i, Divisor.poles hF (c i) ≤ ∑ j : Fin n, Divisor.poles hF (c j) :=
      fun i ↦ Finset.single_le_sum
        (f := fun j : Fin n ↦ Divisor.poles hF (c j))
        (fun j _ ↦ WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF (c j)))
        (Finset.mem_univ i)
    have hli : LinearIndependent k⟮x⟯ fun i ↦ (c i : F) := by
      have hfun : (fun i ↦ (c i : F)) = ⇑u := funext hcval
      rw [hfun]
      exact u.linearIndependent
    have hgrowth :=
      Divisor.card_mul_succ_le_dim_nsmul_poles_add hF (Units.mk0 x hx0) hx c hli hC l
    simpa using hgrowth

private theorem dim_sub_degree_le_of_riemannRochSpace_ne_bot (hF : IsFunctionField k F)
    {A E : Divisor k F} (h : riemannRochSpace (E - A) ≠ ⊥) :
    (Divisor.dim E : ℤ) - Divisor.degree E ≤ Divisor.dim A - Divisor.degree A := by
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp h
  have hzmem : (0 : Divisor k F) ≤ Divisor.principal hF (Units.mk0 z hz0) + (E - A) :=
    (mem_riemannRochSpace_units_iff hF (z := Units.mk0 z hz0)).mp hz
  have hAle : A - Divisor.principal hF (Units.mk0 z hz0) ≤ E := by
    refine sub_le_iff_le_add'.mpr (sub_nonneg.mp ?_)
    rw [add_sub_assoc]
    exact hzmem
  have hstep := Divisor.dim_le_dim_add_degree_sub hF hAle
  rw [Divisor.dim_sub_principal hF (Units.mk0 z hz0) A, Divisor.degree_sub,
    Divisor.degree_principal, sub_zero] at hstep
  linarith

theorem Divisor.bddAbove_range_degree_sub_dim (hF : IsFunctionField k F) :
    BddAbove (Set.range fun D : Divisor k F ↦ Divisor.degree D - (Divisor.dim D : ℤ)) := by
  obtain ⟨B, C, n, hn, hdegB, hC, hladder⟩ := exists_growth_ladder hF
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hdeg : ∀ l : ℕ, Divisor.degree (l • B) = (l : ℤ) * n := fun l ↦ by
    rw [map_nsmul, hdegB, nsmul_eq_mul]
  -- `ℓ(l • B)` grows at least as fast as `n (l + 1) - deg C`.
  have hlow : ∀ l : ℕ, (n : ℤ) * (l + 1) - Divisor.degree C ≤ Divisor.dim (l • B) := by
    intro l
    have hmono := Divisor.dim_le_dim_add_degree_sub hF
      (le_add_of_nonneg_right hC : l • B ≤ l • B + C)
    have hgrow : ((n : ℤ) * (l + 1)) ≤ (Divisor.dim (l • B + C) : ℤ) := by
      exact_mod_cast hladder l
    rw [Divisor.degree_add, hdeg l] at hmono
    linarith
  refine ⟨Divisor.degree C - n, ?_⟩
  rintro _ ⟨A, rfl⟩
  -- Choose `l` large enough that `L(l • B - A⁺)` is nonzero.
  obtain ⟨l, hlge⟩ : ∃ l : ℕ, Divisor.degree C + Divisor.degree A⁺ ≤ (l : ℤ) :=
    ⟨(Divisor.degree C + Divisor.degree A⁺).toNat, Int.self_le_toNat _⟩
  have hposA : (0 : Divisor k F) ≤ A⁺ :=
    WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_posPart A)
  have hdrop := Divisor.dim_le_dim_add_degree_sub hF (sub_le_self (l • B) hposA)
  rw [Divisor.degree_sub, hdeg l] at hdrop
  have hbig : (l : ℤ) + 1 ≤ (n : ℤ) * (l + 1) :=
    le_mul_of_one_le_left (by positivity) hn'
  have hpos : 1 ≤ Divisor.dim (l • B - A⁺) := by
    have h : (1 : ℤ) ≤ Divisor.dim (l • B - A⁺) := by linarith [hlow l]
    exact_mod_cast h
  -- Move `A` below `l • B` by a linear equivalence, and compare there.
  have hne : riemannRochSpace (l • B - A) ≠ ⊥ :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp
      (hpos.trans (Divisor.dim_mono hF (sub_le_sub_left (le_posPart A) (l • B))))
  have hfinal := dim_sub_degree_le_of_riemannRochSpace_ne_bot hF hne
  rw [hdeg l] at hfinal
  linarith [hlow l]

variable (k F) in

noncomputable def genus : ℕ :=
  sSup (Set.range fun D : Divisor k F ↦ (Divisor.degree D + 1 - Divisor.dim D).toNat)

private theorem bddAbove_range_genusValue (hF : IsFunctionField k F) :
    BddAbove (Set.range fun D : Divisor k F ↦ (Divisor.degree D + 1 - Divisor.dim D).toNat) := by
  obtain ⟨γ, hγ⟩ := Divisor.bddAbove_range_degree_sub_dim hF
  refine ⟨(γ + 1).toNat, ?_⟩
  rintro _ ⟨D, rfl⟩
  have h : Divisor.degree D - (Divisor.dim D : ℤ) ≤ γ := hγ ⟨D, rfl⟩
  have hbound : (Divisor.degree D + 1 - (Divisor.dim D : ℤ)).toNat ≤ (γ + 1).toNat := by omega
  exact hbound

theorem Divisor.degree_add_one_sub_dim_le_genus (hF : IsFunctionField k F) (D : Divisor k F) :
    Divisor.degree D + 1 - Divisor.dim D ≤ (genus k F : ℤ) := by
  refine Int.self_le_toNat _ |>.trans ?_
  exact_mod_cast le_csSup (bddAbove_range_genusValue hF) (Set.mem_range_self D)

theorem Divisor.degree_add_one_sub_genus_le_dim (hF : IsFunctionField k F) (D : Divisor k F) :
    Divisor.degree D + 1 - (genus k F : ℤ) ≤ Divisor.dim D := by
  have h := Divisor.degree_add_one_sub_dim_le_genus hF D
  linarith

theorem exists_degree_add_one_sub_dim_eq_genus (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    ∃ D : Divisor k F, Divisor.degree D + 1 - Divisor.dim D = (genus k F : ℤ) := by
  rcases Nat.eq_zero_or_pos (genus k F) with hg | hg
  · refine ⟨0, ?_⟩
    rw [Divisor.degree_zero, Divisor.dim_zero_of_isIntegrallyClosedIn hF hex, hg]
    norm_num
  · have hmem : genus k F ∈ Set.range fun D : Divisor k F ↦
        (Divisor.degree D + 1 - Divisor.dim D).toNat :=
      Nat.sSup_mem (Set.range_nonempty _) (bddAbove_range_genusValue hF)
    obtain ⟨D, hD⟩ := hmem
    have hD' : (Divisor.degree D + 1 - (Divisor.dim D : ℤ)).toNat = genus k F := hD
    exact ⟨D, by omega⟩

theorem exists_forall_dim_eq_degree_add_one_sub_genus (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    ∃ c : ℤ, ∀ D : Divisor k F, c ≤ Divisor.degree D →
      (Divisor.dim D : ℤ) = Divisor.degree D + 1 - genus k F := by
  obtain ⟨A, hA⟩ := exists_degree_add_one_sub_dim_eq_genus hF hex
  refine ⟨Divisor.degree A + genus k F, fun D hD ↦ ?_⟩
  -- `L(D - A)` is nonzero, so `A ≤ D + div z` for some `z`.
  have hgap : (1 : ℤ) ≤ Divisor.dim (D - A) := by
    have := Divisor.degree_add_one_sub_genus_le_dim hF (D - A)
    rw [Divisor.degree_sub] at this
    linarith
  have hne : riemannRochSpace (D - A) ≠ ⊥ :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF _).mp (by exact_mod_cast hgap)
  have hstep := dim_sub_degree_le_of_riemannRochSpace_ne_bot hF hne
  have hupper := Divisor.degree_add_one_sub_dim_le_genus hF D
  linarith

end TauCeti
