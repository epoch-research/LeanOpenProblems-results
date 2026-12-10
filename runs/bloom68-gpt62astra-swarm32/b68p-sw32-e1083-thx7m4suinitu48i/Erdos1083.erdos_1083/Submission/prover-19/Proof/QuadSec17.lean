import Submission.Proof.QSec17Peel

/-! .                                               

                                                                                 
                                                                             
                                                                            
                                                                               
                                                                                 
                                                                
-/
noncomputable section
namespace Erdos1083.QuadSec17
open Module LinearMap Submodule MvPolynomial

section Algebra
variable {K V σ ι : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]

/-- .                                                                           
                      -/
theorem nonflat_of_rank [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hs : B.IsSymm)
    (hr : 3 ≤ finrank K B.range) (l : Dual K V) (hl : l ≠ 0) : ∃ z, l z = 0 ∧ B z z ≠ 0 := by
  classical
  by_contra! h
  have hxy {x y : V} (hx : l x = 0) (hy : l y = 0) : B x y = 0 := by
    have h0 := h (x+y) (by simp [hx,hy])
    simp only [map_add,LinearMap.add_apply,h x hx,h y hy,hs.eq y x] at h0
    exact (mul_eq_zero.mp (show (2 : K) * B x y = 0 by linear_combination h0)).resolve_left
      (NeZero.ne 2)
  obtain ⟨u,hu⟩ := surjective_iff_ne_zero.mpr hl 1
  let a : Finset (Dual K V) := {B u,l}
  have hle : B.range ≤ span K (a : Set (Dual K V)) := by
    rintro _ ⟨x,rfl⟩
    have he : B x = l x • B u + (B x u - l x * B u u) • l := by
      ext y
      have hz := hxy (x := x-l x • u) (y := y-l y • u) (by simp [hu]) (by simp [hu])
      simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hz
      simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
      linear_combination hz
    rw [he]
    exact add_mem (smul_mem _ _ (subset_span (by simp [a]))) (smul_mem _ _ (subset_span (by simp [a])))
  have hsmall := (Submodule.finrank_mono hle).trans ((finrank_span_finset_le_card a).trans
    (show a.card ≤ 2 from Finset.card_le_two))
  omega

/-- .                                                                                 
                                               -/
theorem SectionCondition.of_regular_rank [FiniteDimensional K V]
    {B : LinearMap.BilinForm K V} (hs : B.IsSymm) (hr : 3 ≤ finrank K B.range)
    (he : ∃ e v : V, B e e = 0 ∧ B e v ≠ 0) : SectionCondition B :=
  ⟨he,nonflat_of_rank B hs hr⟩

/-- .                                                                           
                                                                        -/
theorem sections_le [Infinite K] [FiniteDimensional K V] [Fintype ι]
    (B : LinearMap.BilinForm K V) (hs : B.IsSymm) (A : V →ₗ[K] (σ → K))
    (L : ι → Submodule K V) (hL : Function.Injective L)
    (hd : ∀ i, finrank K (L i) + 1 = finrank K V)
    (hc : ∀ i, SectionCondition (B.restrict (L i))) (f : MvPolynomial σ K)
    (hz : ∀ i, ∀ x ∈ L i, B x x = 0 → eval (A x) f = 0)
    (hw : ∃ b, B b b = 0 ∧ eval (A b) f ≠ 0) : Fintype.card ι ≤ f.totalDegree := by
  let E := (Module.finBasis K V).equivFun
  let Q : LinearMap.BilinForm K (Fin (finrank K V) → K) := B.compl₁₂ E.symm.toLinearMap E.symm.toLinearMap
  let M i := (L i).map E.toLinearMap
  let C := A.comp E.symm.toLinearMap
  have hC i : SectionCondition (Q.restrict (M i)) := by
    let I := (E.submoduleMap (L i)).symm
    have hI (x : M i) : ((I x : L i) : V) = E.symm x := E.submoduleMap_symm_apply (L i) x
    have he : (B.restrict (L i)).compl₁₂ I.toLinearMap I.toLinearMap = Q.restrict (M i) := by
      ext x y
      change B (I x) (I y) = B (E.symm x) (E.symm y)
      rw [hI,hI]
    exact he ▸ (hc i).comap_equiv I
  apply le_trans (b := (pull C f).totalDegree) _ (totalDegree_pull_le C f)
  refine sections_le_coordinates Q ⟨fun x y ↦ hs.eq (E.symm x) (E.symm y)⟩ M
    ((Submodule.map_injective_of_injective E.injective).comp hL) ?_ hC (pull C f) ?_ ?_
  · intro i
    change finrank K ((L i).map E.toLinearMap) + 1 = _
    rw [E.finrank_map_eq,← E.finrank_eq,hd]
  · rintro i _ ⟨x,hx,rfl⟩ hxx
    change B (E.symm (E x)) (E.symm (E x)) = 0 at hxx
    simpa [C] using hz i x hx (by simpa using hxx)
  · obtain ⟨b,hbb,hbf⟩ := hw
    exact ⟨E b,by change B (E.symm (E b)) (E.symm (E b)) = 0; simpa using hbb,
      by simpa [C] using hbf⟩

end Algebra

section Real
variable {V σ ι : Type*} [AddCommGroup V] [Module ℝ V]

/-- .                                                                                -/
theorem regular_of_signs (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm)
    (hp : ∃ p : V, 0 < B p p) (hn : ∃ n : V, B n n < 0) :
    ∃ e v : V, B e e = 0 ∧ B e v ≠ 0 := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨n,hn⟩ := hn
  have hd : 0 < discrim (B p p) (2 * B p n) (B n n) := by
    unfold discrim
    nlinarith [sq_nonneg (2 * B p n), mul_neg_of_pos_of_neg hp hn]
  obtain ⟨t,ht⟩ := exists_quadratic_eq_zero hp.ne' ⟨_,(Real.mul_self_sqrt hd.le).symm⟩
  refine ⟨t • p + n,p,?_,?_⟩
  · simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hs.eq n p]
    linear_combination ht
  · intro hh
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hs.eq n p] at hh
    have he : B n n = B p p * t^2 := by linear_combination ht - 2*t*hh
    exact (not_lt_of_ge (he ▸ mul_nonneg hp.le (sq_nonneg t))) hn

/-- .                                                                             -/
theorem SectionCondition.of_rank_signs [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V}
    (hs : B.IsSymm) (hr : 3 ≤ finrank ℝ B.range)
    (hp : ∃ p : V, 0 < B p p) (hn : ∃ n : V, B n n < 0) : SectionCondition B :=
  .of_regular_rank hs hr (regular_of_signs B hs hp hn)

/-- .                                                                            
                                                -/
theorem real_sections_le [FiniteDimensional ℝ V] [Fintype ι]
    (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm) (A : V →ₗ[ℝ] (σ → ℝ))
    (L : ι → Submodule ℝ V) (hL : Function.Injective L)
    (hd : ∀ i, finrank ℝ (L i) + 1 = finrank ℝ V)
    (hr : ∀ i, 3 ≤ finrank ℝ (B.restrict (L i)).range)
    (hp : ∀ i, ∃ x ∈ L i, 0 < B x x) (hn : ∀ i, ∃ x ∈ L i, B x x < 0)
    (f : MvPolynomial σ ℝ) (hz : ∀ i, ∀ x ∈ L i, B x x = 0 → eval (A x) f = 0)
    (hw : ∃ b, B b b = 0 ∧ eval (A b) f ≠ 0) : Fintype.card ι ≤ f.totalDegree := by
  apply sections_le B hs A L hL hd _ f hz hw
  intro i
  obtain ⟨p,hip,hpp⟩ := hp i
  obtain ⟨n,hin,hnn⟩ := hn i
  exact .of_rank_signs ⟨fun x y ↦ hs.eq x.val y.val⟩ (hr i) ⟨⟨p,hip⟩,hpp⟩ ⟨⟨n,hin⟩,hnn⟩

/-- .                                                                         
                                                                              
                                                                                   -/
theorem real_sections_le_in [Finite σ] [Fintype ι] (B : LinearMap.BilinForm ℝ (σ → ℝ))
    (hs : B.IsSymm) (W : Submodule ℝ (σ → ℝ)) (L : ι → Submodule ℝ (σ → ℝ))
    (hL : Function.Injective L) (hle : ∀ i, L i ≤ W)
    (hd : ∀ i, finrank ℝ (L i) + 1 = finrank ℝ W)
    (hr : ∀ i, 3 ≤ finrank ℝ (B.restrict (L i)).range)
    (hp : ∀ i, ∃ x ∈ L i, 0 < B x x) (hn : ∀ i, ∃ x ∈ L i, B x x < 0)
    (f : MvPolynomial σ ℝ) (hz : ∀ i, ∀ x ∈ L i, B x x = 0 → eval x f = 0)
    (hw : ∃ b ∈ W, B b b = 0 ∧ eval b f ≠ 0) : Fintype.card ι ≤ f.totalDegree := by
  let H i := (L i).submoduleOf W
  have hH : Function.Injective H := by
    intro i j he
    apply hL
    ext x
    constructor
    · intro hx
      exact (he ▸ (show (⟨x,hle i hx⟩ : W) ∈ H i from hx) : _ ∈ H j)
    · intro hx
      exact (he.symm ▸ (show (⟨x,hle j hx⟩ : W) ∈ H j from hx) : _ ∈ H i)
  refine sections_le (B.restrict W) ⟨fun x y ↦ hs.eq x.val y.val⟩ W.subtype H hH
    (fun i ↦ ((submoduleOfEquivOfLe (hle i)).finrank_eq) ▸ hd i) ?_ f
    (fun i x hx ↦ hz i x.val hx) ?_
  · intro i
    obtain ⟨p,hip,hpp⟩ := hp i
    obtain ⟨n,hin,hnn⟩ := hn i
    have hc : SectionCondition (B.restrict (L i)) := .of_rank_signs
      ⟨fun x y ↦ hs.eq x.val y.val⟩ (hr i) ⟨⟨p,hip⟩,hpp⟩ ⟨⟨n,hin⟩,hnn⟩
    exact hc.comap_equiv (U := ↥(H i)) (submoduleOfEquivOfLe (hle i))
  · obtain ⟨b,hb,hbb,hbf⟩ := hw
    exact ⟨⟨b,hb⟩,hbb,hbf⟩

/-- .                                                                                
                                                                                -/
theorem sections_le_or_full [Finite σ] [Fintype ι] (D : ℕ) (S : Set (MvPolynomial σ ℝ))
    (deg : ∀ p ∈ S, p.totalDegree ≤ D) (B : LinearMap.BilinForm ℝ (σ → ℝ))
    (hs : B.IsSymm) (W : Submodule ℝ (σ → ℝ)) (L : ι → Submodule ℝ (σ → ℝ))
    (hL : Function.Injective L) (hle : ∀ i, L i ≤ W)
    (hd : ∀ i, finrank ℝ (L i) + 1 = finrank ℝ W)
    (hr : ∀ i, 3 ≤ finrank ℝ (B.restrict (L i)).range)
    (hp : ∀ i, ∃ x ∈ L i, 0 < B x x) (hn : ∀ i, ∃ x ∈ L i, B x x < 0)
    (hz : ∀ i, ∀ x ∈ L i, B x x = 0 → ∀ p ∈ S, eval x p = 0) :
    Fintype.card ι ≤ D ∨ ∀ x ∈ W, B x x = 0 → ∀ p ∈ S, eval x p = 0 := by
  by_cases h : ∀ x ∈ W, B x x = 0 → ∀ p ∈ S, eval x p = 0
  · exact Or.inr h
  push Not at h
  obtain ⟨x,hW,hxx,p,hpS,hp'⟩ := h
  exact Or.inl <| (real_sections_le_in B hs W L hL hle hd hr hp hn p
    (fun i z hl hzz ↦ hz i z hl hzz p hpS) ⟨x,hW,hxx,hp'⟩).trans (deg p hpS)

end Real
end Erdos1083.QuadSec17
