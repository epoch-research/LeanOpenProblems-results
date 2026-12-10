import Mathlib

/-! Coefficient-wise invariant ideals descend to the joint constant field.
No Gröbner basis is needed: normalize one coefficient to 1 and induct on support size. -/

namespace Erdos1083.DifferentialDescent

open MvPolynomial

variable {σ K τ : Type*} [Field K]

/-- Membership stability under a family of coefficient-wise operations.
An existential formulation allows any choice of lifting operations to the ambient ring. -/
def CoeffStable (D : τ → K → K) (L : Submodule K (MvPolynomial σ K)) : Prop :=
  ∀ i : τ, ∀ p ∈ L, ∃ q ∈ L, ∀ m, coeff m q = D i (coeff m p)

/-- A stable polynomial relation space is spanned by relations with constant coefficients.
In fact the reduction is triangular in the support of the original polynomial. -/
theorem le_of_coeffStable (D : τ → K → K) (D0 : ∀ i, D i 0 = 0)
    (D1 : ∀ i, D i 1 = 0) (L M : Submodule K (MvPolynomial σ K))
    (hs : CoeffStable D L)
    (hconst : ∀ p ∈ L, (∀ i m, D i (coeff m p) = 0) → p ∈ M) : L ≤ M := by
  classical
  intro p hp
  induction hn : p.support.card using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hz : p = 0
    · simp [hz]
    obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.mpr hz
    have hpa : coeff a p ≠ 0 := MvPolynomial.mem_support_iff.mp ha
    let w : MvPolynomial σ K := (coeff a p)⁻¹ • p
    have hwL : w ∈ L := L.smul_mem _ hp
    have hwa : coeff a w = 1 := by simp [w, coeff_smul, hpa]
    by_cases hw : ∀ i m, D i (coeff m w) = 0
    · have hwm := M.smul_mem (coeff a p) (hconst w hwL hw)
      simpa [w, smul_smul, hpa] using hwm
    push Not at hw
    obtain ⟨i, b, hb⟩ := hw
    obtain ⟨q, hqL, hq⟩ := hs i w hwL
    have hqa : coeff a q = 0 := by rw [hq a, hwa, D1]
    have hqb : coeff b q ≠ 0 := by rwa [hq b]
    have hsub : q.support ⊆ p.support := by
      intro m hm
      by_contra hmp
      have hpm : coeff m p = 0 := notMem_support_iff.mp hmp
      have hqm := MvPolynomial.mem_support_iff.mp hm
      simp [hq m, w, coeff_smul, hpm, D0] at hqm
    have hqc := Finset.card_lt_card <| (Finset.ssubset_iff_of_subset hsub).mpr
      ⟨a, ha, notMem_support_iff.mpr hqa⟩
    have hqM : q ∈ M := ih q.support.card (hn ▸ hqc) hqL rfl
    let c : K := coeff b p / coeff b q
    let v : MvPolynomial σ K := p - c • q
    have hvL : v ∈ L := L.sub_mem hp (L.smul_mem c hqL)
    have hvb : coeff b v = 0 := by simp [v, c, coeff_sub, coeff_smul, div_mul_cancel₀ _ hqb]
    have hvs : v.support ⊆ p.support :=
      (MvPolynomial.support_sub σ _ _).trans (Finset.union_subset (fun _ h ↦ h)
        (MvPolynomial.support_smul.trans hsub))
    have hvc := Finset.card_lt_card <| (Finset.ssubset_iff_of_subset hvs).mpr
      ⟨b, hsub (MvPolynomial.mem_support_iff.mpr hqb), notMem_support_iff.mpr hvb⟩
    have hvM : v ∈ M := ih v.support.card (hn ▸ hvc) hvL rfl
    simpa [v] using M.add_mem hvM (M.smul_mem c hqM)

/-- An ideal invariant under coefficient-wise operators is extended from the constant
subfield, provided all elements killed by every operator belong to that subfield. -/
theorem ideal_map_comap_eq {C : Type*} [Field C] (j : C →+* K)
    (I : Ideal (MvPolynomial σ K)) (D : τ → K → K)
    (D0 : ∀ i, D i 0 = 0) (D1 : ∀ i, D i 1 = 0)
    (hker : ∀ c : K, (∀ i, D i c = 0) → c ∈ Set.range j)
    (hs : CoeffStable D (I.restrictScalars K)) :
    Ideal.map (MvPolynomial.map j) (Ideal.comap (MvPolynomial.map j) I) = I := by
  classical
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl)
  change I.restrictScalars K ≤ (Ideal.map (MvPolynomial.map j)
    (Ideal.comap (MvPolynomial.map j) I)).restrictScalars K
  apply le_of_coeffStable D D0 D1 _ _ hs
  intro p hp hpconst
  obtain ⟨q, rfl⟩ : p ∈ Set.range (MvPolynomial.map j) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    change c ∈ p.coeffs at hc
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc
    exact hker _ (fun i ↦ hpconst i m)
  exact Ideal.mem_map_of_mem _ hp

/-- The full space is the span of its horizontal elements. This also applies to a
fixed-degree (or weighted support) filtered piece, provided it is `CoeffStable`. -/
theorem span_horizontal_eq (D : τ → K → K) (D0 : ∀ i, D i 0 = 0)
    (D1 : ∀ i, D i 1 = 0) (L : Submodule K (MvPolynomial σ K)) (hs : CoeffStable D L) :
    Submodule.span K {p | p ∈ L ∧ ∀ i m, D i (coeff m p) = 0} = L := by
  apply le_antisymm (Submodule.span_le.mpr fun p hp ↦ hp.1)
  exact le_of_coeffStable D D0 D1 L _ hs fun p hp h ↦ Submodule.subset_span ⟨hp,h⟩

/-- A lift of a coefficient derivation that fixes all variables acts coefficient by coefficient. -/
theorem coeff_lift_derivation {k : Type*} [Field k] [Algebra k K]
    (d : Derivation k K K) (d' : Derivation k (MvPolynomial σ K) (MvPolynomial σ K))
    (hC : ∀ c : K, d' (C c) = C (d c)) (hX : ∀ i : σ, d' (X i) = 0)
    (p : MvPolynomial σ K) (m : σ →₀ ℕ) : coeff m (d' p) = d (coeff m p) := by
  classical
  induction p using MvPolynomial.induction_on generalizing m with
  | C c => by_cases hm : 0 = m <;> simp [hC, coeff_C, hm]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [d'.leibniz, hX, smul_zero, zero_add, smul_eq_mul, mul_comm (X i)]
    by_cases hm : i ∈ m.support <;> simp [coeff_mul_X', hm, hp]

/-- Differentially invariant ideals descend to the field of constants. -/
theorem ideal_map_comap_derivations {k : Type*} [Field k] [Algebra k K]
    (d : τ → Derivation k K K)
    (hker : ∀ c : K, (∀ i, d i c = 0) → c ∈ Set.range (algebraMap k K))
    (d' : τ → Derivation k (MvPolynomial σ K) (MvPolynomial σ K))
    (hC : ∀ i c, d' i (C c) = C (d i c)) (hX : ∀ i a, d' i (X a) = 0)
    (I : Ideal (MvPolynomial σ K)) (hI : ∀ i p, p ∈ I → d' i p ∈ I) :
    (I.comap (MvPolynomial.map (algebraMap k K))).map (MvPolynomial.map (algebraMap k K)) = I := by
  apply ideal_map_comap_eq _ _ (fun i ↦ d i) (fun i ↦ (d i).map_zero)
    (fun i ↦ (d i).map_one_eq_zero) hker
  intro i p hp
  exact ⟨_, hI i p hp, coeff_lift_derivation (d i) (d' i) (hC i) (hX i) p⟩

end Erdos1083.DifferentialDescent

