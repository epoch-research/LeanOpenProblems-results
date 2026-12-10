import Mathlib


namespace Erdos101.KernelRedraw
open Set
variable {F V ι κ ρ : Type*} [Field F] [AddCommGroup V] [Module F V]


structure HeightRules (h : F → ℝ) : Prop where
  sub_le : ∀ x y, h (x - y) ≤ h x + h y
  mul_le : ∀ x y, h (x*y) ≤ h x + h y
  inv_le : ∀ x, h x⁻¹ ≤ h x


theorem eliminate (h : F → ℝ) (hh : HeightRules h) (L : (ι → F) →ₗ[F] V)
    (J : Finset ι) (w : ρ → ι → F) (s : ℝ) (hs : 0 ≤ s)
    (hL : ∀ e, L (w e) = 0) (hJ : ∀ e i, i ∉ J → w e i = 0) (hw : ∀ e i, h (w e i) ≤ s) :
    ∃ T : (ι → F) →ₗ[F] (ι → F), (∀ e, T (w e) = 0) ∧ L.comp T = L ∧
      ∀ x : ι → F, (∀ i, h (x i) ≤ s) → ∀ i, h (T x i) ≤ 4 ^ J.card * s := by
  classical
  induction J using Finset.strongInductionOn generalizing w s with
  | _ J ih =>
    by_cases hz : ∀ e, w e = 0
    · refine ⟨LinearMap.id, hz, rfl, ?_⟩
      intro x hx i
      exact (hx i).trans (le_mul_of_one_le_left hs (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)))
    · push Not at hz
      obtain ⟨e,he⟩ := hz
      obtain ⟨j,hj⟩ : ∃ j, w e j ≠ 0 := by simpa [funext_iff] using he
      have hjJ : j ∈ J := by_contra fun hn => hj (hJ e j hn)
      let P : (ι → F) →ₗ[F] (ι → F) := LinearMap.id -
        (LinearMap.proj j).smulRight ((w e j)⁻¹ • w e)
      have hP (x : ι → F) (k : ι) : (P x) k = x k - x j * ((w e j)⁻¹ * w e k) := rfl
      have hLP (x : ι → F) : L (P x) = L x := by
        change L (x - x j • ((w e j)⁻¹ • w e)) = L x
        rw [map_sub, map_smul, map_smul, hL]
        simp
      have hhp (x : ι → F) (hx : ∀ i, h (x i) ≤ s) (i : ι) : h (P x i) ≤ 4*s := by
        rw [hP]
        calc
          _ ≤ _ := hh.sub_le ..
          _ ≤ h (x i) + (h (x j) + (h ((w e j)⁻¹) + h (w e i))) := by
            gcongr
            exact (hh.mul_le ..).trans (add_le_add_right (hh.mul_le ..) _)
          _ ≤ 4*s := by linarith [hx i, hx j, hh.inv_le (w e j), hw e j, hw e i]
      have hsup (f : ρ) (i : ι) (hi : i ∉ J.erase j) : P (w f) i = 0 := by
        rw [hP]
        by_cases hji : i = j
        · subst i; simp [hj]
        · have hi' : i ∉ J := fun hm => hi (Finset.mem_erase.mpr ⟨hji,hm⟩)
          simp [hJ f i hi', hJ e i hi']
      obtain ⟨T,hT,hLT,hht⟩ := ih (J.erase j) (Finset.erase_ssubset hjJ) (P ∘ w) (4*s)
        (by positivity) (fun f => (hLP _).trans (hL f)) hsup (fun f => hhp _ (hw f))
      refine ⟨T.comp P, hT, ?_, ?_⟩
      · ext x
        change L (T (P x)) = L x
        exact (LinearMap.congr_fun hLT (P x)).trans (hLP x)
      · intro x hx i
        have H := hht (P x) (hhp x hx) i
        rw [← Finset.card_erase_add_one hjJ, pow_succ, mul_assoc]
        exact H


theorem coordinate_chart [Fintype ι] (U : Submodule F (ι → F)) :
    ∃ (j : Fin (Module.finrank F U) → ι) (C : U ≃ₗ[F] (Fin (Module.finrank F U) → F)),
      ∀ x : U, ∀ m, C x m = (x : ι → F) (j m) := by
  classical
  let v : ι → Module.Dual F U := fun i => (LinearMap.proj i).comp U.subtype
  obtain ⟨μ,t,ht,hs,hi⟩ := exists_linearIndependent' F v
  let _ := Fintype.ofInjective t ht
  let Z : U →ₗ[F] (μ → F) := LinearMap.pi (v ∘ t)
  have hinj : Function.Injective Z := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let D := Module.Dual.eval F U x
    have hk : Submodule.span F (range (v ∘ t)) ≤ D.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact congrFun hx i
    rw [hs] at hk
    apply Subtype.ext
    ext i
    exact hk (Submodule.subset_span (mem_range_self i))
  have heq : Module.finrank F U = Module.finrank F (μ → F) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) ?_
    rw [Module.finrank_fintype_fun_eq_card, ← Subspace.dual_finrank_eq]
    exact hi.fintype_card_le_finrank
  let Z' := LinearEquiv.ofBijective Z ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj⟩
  let a := (Fintype.equivFin μ).trans (finCongr (by simpa using heq.symm) : Fin (Fintype.card μ) ≃ Fin (Module.finrank F U))
  exact ⟨t ∘ a.symm, Z'.trans (LinearEquiv.funCongrLeft F F a.symm), fun _ _ => rfl⟩


theorem stable_redraw [Fintype ι] [FiniteDimensional F V] (h : F → ℝ) (hh : HeightRules h)
    (L : (ι → F) →ₗ[F] V) (w : ρ → ι → F) (c : κ → ι → F) (s : ℝ) (hs : 0 ≤ s)
    (hw : ∀ e i, h (w e i) ≤ s) (hc : ∀ k i, h (c k i) ≤ s) (hL : ∀ e, L (w e) = 0)
    (hspan : Submodule.span F (range (fun k => L (c k))) = ⊤)
    (hmax : ∀ T : (ι → F) →ₗ[F] (ι → F), (∀ e, T (w e) = 0) →
      Module.finrank F ↥(Submodule.span F (range (fun k => T (c k)))) ≤ Module.finrank F V) :
    ∃ A : V ≃ₗ[F] (Fin (Module.finrank F V) → F),
      ∀ k i, h (A (L (c k)) i) ≤ 4 ^ Fintype.card ι * s := by
  classical
  obtain ⟨T, hT, hLT, ht⟩ := eliminate h hh L Finset.univ w s hs hL (by simp) hw
  let U := Submodule.span F (range (fun k => T (c k)))
  let u (k : κ) : U := ⟨T (c k), Submodule.subset_span ⟨k,rfl⟩⟩
  let e := L.domRestrict U
  have he (k : κ) : e (u k) = L (c k) := LinearMap.congr_fun hLT _
  have sur : Function.Surjective e := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [←hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨u k,he k⟩
  have hdim : Module.finrank F U = Module.finrank F V :=
    le_antisymm (hmax T hT) (LinearMap.finrank_le_finrank_of_surjective sur)
  let e' := LinearEquiv.ofBijective e ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr sur,sur⟩
  obtain ⟨j,C,hC⟩ := coordinate_chart U
  let b := (finCongr hdim).symm
  refine ⟨(e'.symm.trans C).trans (LinearEquiv.funCongrLeft F F b), ?_⟩
  intro k i
  change h (C (e'.symm (L (c k))) (b i)) ≤ _
  rw [← he k]
  change h (C (e'.symm (e' (u k))) (b i)) ≤ _
  rw [e'.symm_apply_apply, hC]
  simpa [u] using ht (c k) (hc k) (j (b i))


theorem ternary_redraw [Fintype ι] [FiniteDimensional F V] (h : F → ℝ) (hh : HeightRules h)
    (L : (ι → F) →ₗ[F] V) (c : κ → ι → F) (u v w : ρ → κ) (α β : ρ → F)
    (s : ℝ) (hs : 0 ≤ s) (hc : ∀ k i, h (c k i) ≤ s) (hα : ∀ e, h (α e) ≤ s)
    (hβ : ∀ e, h (β e) ≤ s)
    (hL : ∀ e, L (c (u e)) = α e • L (c (v e)) + β e • L (c (w e)))
    (hspan : Submodule.span F (range (fun k => L (c k))) = ⊤)
    (hmax : ∀ T : (ι → F) →ₗ[F] (ι → F),
      (∀ e, T (c (u e)) = α e • T (c (v e)) + β e • T (c (w e))) →
      Module.finrank F ↥(Submodule.span F (range (fun k => T (c k)))) ≤ Module.finrank F V) :
    ∃ A : V ≃ₗ[F] (Fin (Module.finrank F V) → F),
      ∀ k i, h (A (L (c k)) i) ≤ 4 ^ Fintype.card ι * (5*s) := by
  classical
  let z := fun e => (c (u e) - α e • c (v e)) - β e • c (w e)
  apply stable_redraw h hh L z c (5*s) (by positivity) ?_ ?_ ?_ hspan ?_
  · intro e i
    change h ((c (u e) i - α e * c (v e) i) - β e * c (w e) i) ≤ _
    linarith [hh.sub_le (c (u e) i - α e * c (v e) i) (β e * c (w e) i),
      hh.sub_le (c (u e) i) (α e * c (v e) i), hh.mul_le (α e) (c (v e) i),
      hh.mul_le (β e) (c (w e) i), hc (u e) i, hc (v e) i, hc (w e) i, hα e, hβ e]
  · intro k i; linarith [hc k i]
  · intro e; simp [z, hL e]
  · intro T ht
    apply hmax T
    intro e
    simpa [z, sub_sub, sub_eq_zero] using ht e

end Erdos101.KernelRedraw
