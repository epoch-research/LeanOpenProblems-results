import Mathlib
/-! Paired circumcircles. -/
namespace Erdos104.TwinSquareRank
section Galois
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
private lemma apply_sq_sign {u : E} (hu : u^2 ∈ Set.range (algebraMap F E))
    (σ : E ≃ₐ[F] E) : σ u = u ∨ σ u = -u := by
  obtain ⟨v,hv⟩ := hu
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, ← hv, σ.commutes]
noncomputable def signChar {u : E} (h : u ≠ 0) (hu : u^2 ∈ Set.range (algebraMap F E)) :
    (E ≃ₐ[F] E) →* E where
  toFun σ := σ u / u
  map_one' := by simpa using div_self h
  map_mul' σ τ := by
    change σ (τ u) / u = (σ u / u) * (τ u / u)
    rcases apply_sq_sign hu τ with e | e
    · simp [e,h]
    · simp [e,h,neg_div]
theorem linearIndependent_roots_galois {ι : Type*} [IsGalois F E] (u : ι → E)
    (hne : ∀ i, u i ≠ 0) (hsq : ∀ i, (u i)^2 ∈ Set.range (algebraMap F E))
    (hd : ∀ i j, i ≠ j → u i / u j ∉ Set.range (algebraMap F E)) : LinearIndependent F u := by
  classical
  let χ := fun i => signChar (hne i) (hsq i)
  have hχ : Function.Injective χ := by
    intro i j eq
    by_contra neq
    apply hd i j neq
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2
    intro σ
    have e : σ (u i) / u i = σ (u j) / u j := congrArg (fun f : (E ≃ₐ[F] E) →* E => f σ) eq
    rw [map_div₀]
    apply (div_eq_div_iff (by simpa using hne j) (hne j)).2
    simpa [mul_comm] using (div_eq_div_iff (hne i) (hne j)).1 e
  have hli := (linearIndependent_monoidHom (E ≃ₐ[F] E) E).comp χ hχ
  apply linearIndependent_iff'.2
  intro s c he i hi
  have hz : ∑ j ∈ s, (algebraMap F E (c j) * u j) • (fun σ : E ≃ₐ[F] E => χ j σ) = 0 := by
    ext σ
    have eq := congrArg σ he
    simp only [map_zero,map_sum,Algebra.smul_def,map_mul,σ.commutes] at eq
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,χ,signChar,MonoidHom.coe_mk,
      OneHom.coe_mk]
    convert eq using 1
    apply Finset.sum_congr rfl
    intro j _
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hne]
  have hf := (linearIndependent_iff'.1 hli) s (fun j => algebraMap F E (c j) * u j) hz i hi
  exact (map_eq_zero (algebraMap F E)).mp ((mul_eq_zero.mp hf).resolve_right (hne i))
end Galois
theorem linearIndependent_roots {F K ι : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (v : ι → F) (r : ι → K) (hr : ∀ i, (r i)^2 = algebraMap F K (v i))
    (hn : ∀ i, v i ≠ 0) (hd : ∀ i j, i≠j → ¬IsSquare (v i * v j)) : LinearIndependent F r := by
  let g : K →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  have hh (i) : (g (r i))^2 = algebraMap F _ (v i) := by rw [← map_pow, hr, g.commutes]
  have ne (i) : g (r i) ≠ 0 := fun e => (hn i) ((map_eq_zero (algebraMap F _)).mp (by rw [←hh,e]; norm_num))
  have hli := linearIndependent_roots_galois (fun i => g (r i)) ne (fun i => ⟨_, (hh i).symm⟩)
    (fun i j h hij => by
      obtain ⟨u,hu⟩ := hij
      apply hd i j h
      apply (isSquare_iff_exists_sq _).mpr
      refine ⟨u*v j,(algebraMap F (AlgebraicClosure F)).injective ?_⟩
      rw [map_pow, map_mul, map_mul, ← hh, ← hh, hu]
      field_simp [ne])
  exact LinearIndependent.of_comp g.toLinearMap hli
theorem card_le_finrank {F K ι : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Fintype ι] (v : ι → F) (hn : ∀ i, v i ≠ 0)
    (hd : ∀ i j, i≠j → ¬IsSquare (v i * v j))
    (hs : ∀ i, IsSquare (algebraMap F K (v i))) : Fintype.card ι ≤ Module.finrank F K := by
  choose r hr using fun i => (hs i).exists_sq
  exact (linearIndependent_roots v r (fun i => (hr i).symm) hn hd).fintype_card_le_finrank
open scoped symmDiff
theorem pow_card_le_finrank {F K ι : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [Fintype ι] (v : ι → F)
    (hn : ∀ s : Finset ι, s.Nonempty → ¬IsSquare (∏ i ∈ s, v i))
    (hs : ∀ i, IsSquare (algebraMap F K (v i))) : 2^Fintype.card ι ≤ Module.finrank F K := by
  classical
  have hv (i) : v i ≠ 0 := by
    have hh := hn {i} (Finset.singleton_nonempty i)
    intro e
    apply hh
    simp [e]
  have nn (s : Finset ι) : (∏ i ∈ s, v i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hv i
  have nd (s t : Finset ι) (ne : s ≠ t) : ¬ IsSquare ((∏ i ∈ s, v i)*(∏ i ∈ t, v i)) := by
    intro h
    have dis : Disjoint (s \ t) (t \ s) := Finset.disjoint_left.mpr (by simp_all [Finset.mem_sdiff])
    have e : (∏ i ∈ s, v i)*(∏ i ∈ t, v i) = (∏ i ∈ s ∆ t, v i)*(∏ i ∈ s ∩ t, v i)^2 := by
      rw [← s.prod_inter_mul_prod_sdiff t v, ← t.prod_inter_mul_prod_sdiff s v,
        Finset.inter_comm t s, Finset.symmDiff_def, Finset.prod_union dis]
      ring
    apply hn _ (Finset.symmDiff_nonempty.mpr ne)
    simpa only [e,mul_div_cancel_right₀ _ (pow_ne_zero 2 (nn _))] using h.div (IsSquare.sq (∏ i ∈ s ∩ t, v i))
  have h := card_le_finrank (K := K) (fun s : Finset ι => ∏ i ∈ s, v i) nn nd (fun s => by
    rw [map_prod]; exact Finset.isSquare_prod _ (fun i _ => hs i))
  simpa using h
end Erdos104.TwinSquareRank
