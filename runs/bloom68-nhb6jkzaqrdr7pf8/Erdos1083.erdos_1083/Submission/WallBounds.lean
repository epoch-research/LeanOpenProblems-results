import Submission.Partitioning

/-!
# Zero-Locus Sign-Cell Bounds and Wall Reduction for Cayley $(d-1)$-Flats

This file establishes the sign-cell bound on algebraic hypersurfaces `{x ∈ ℝ^(s + 1) | q x = 0}`
(`card_sign_cells_on_zero_le`) via the Lagrange multiplier cancellation identity for
`F(x) = (∂_s q(x)) ^ 2 * P(x) ^ 2` and Noether shear normalization (`exists_shear_monic`), together
with the wall reduction for the Cayley $(d-1)$-flats `Flat a p`.
-/

suppress_compilation

namespace Erdos1083

open scoped EuclideanGeometry Finset InnerProductSpace BigOperators
open Finset

/-
## Section 1: Two-Step Power-Reduction Bound on Monic Hypersurfaces (`#Y ≤ d₀ * (E + 1) ^ s`)
-/

/-- The monomial `y ↦ (∏ i : Fin s, (y i.castSucc) ^ (β.1 i)) * (y (Fin.last s)) ^ β.2` on
`Y ⊆ ℝ^(s + 1)` with first `s` exponents `< E + 1` and last exponent `< d₀`. -/
def monicCubeMonomOn {s : ℕ} (Y : Finset (Fin (s + 1) → ℝ)) (E d₀ : ℕ)
    (β : (Fin s → Fin (E + 1)) × Fin d₀) (y : Y) : ℝ :=
  monomOn Y (Fin.lastCases β.2.1 (fun i ↦ (β.1 i).1)) y

/-- The subspace of `Y → ℝ` spanned by `monicCubeMonomOn Y E d₀`. -/
noncomputable def monicCubeSpan {s : ℕ} (Y : Finset (Fin (s + 1) → ℝ)) (E d₀ : ℕ) :
    Submodule ℝ (Y → ℝ) :=
  Submodule.span ℝ (Set.range (monicCubeMonomOn Y E d₀))

/-- The subspace of `Y → ℝ` spanned by monomials of total degree `≤ k` and last-coordinate
degree `< d₀`. -/
noncomputable def lowDegSpanLastLt {s : ℕ} (Y : Finset (Fin (s + 1) → ℝ)) (k d₀ : ℕ) :
    Submodule ℝ (Y → ℝ) :=
  Submodule.span ℝ {f : Y → ℝ | ∃ δ : Fin (s + 1) → ℕ,
    (∑ j : Fin (s + 1), δ j ≤ k) ∧ δ (Fin.last s) < d₀ ∧ f = monomOn Y δ}

lemma lowDegSpanLastLt_le_lowDegSpan {s k d₀ : ℕ} (Y : Finset (Fin (s + 1) → ℝ)) :
    lowDegSpanLastLt Y k d₀ ≤ lowDegSpan Y k := by
  refine Submodule.span_mono ?_
  rintro _ ⟨δ, hδ, _, rfl⟩
  exact ⟨δ, hδ, rfl⟩

lemma mul_mem_lowDegSpanLastLt {s c k d₀ : ℕ} (Y : Finset (Fin (s + 1) → ℝ))
    {γ : Fin (s + 1) → ℕ} (hγ : ∑ j : Fin (s + 1), γ j ≤ c) (hγ_last : γ (Fin.last s) = 0)
    {g : Y → ℝ} (hg : g ∈ lowDegSpanLastLt Y k d₀) :
    monomOn Y γ * g ∈ lowDegSpanLastLt Y (c + k) d₀ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨δ, hδ, hδ_last, rfl⟩
    rw [monomOn_mul]
    refine Submodule.subset_span ⟨γ + δ, ?_, ?_, rfl⟩
    · calc ∑ j : Fin (s + 1), (γ + δ) j
          = ∑ j : Fin (s + 1), γ j + ∑ j : Fin (s + 1), δ j := Finset.sum_add_distrib
        _ ≤ c + k := Nat.add_le_add hγ hδ
    · simp [hγ_last, hδ_last]
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ hf₁ hf₂; rw [mul_add]; exact Submodule.add_mem _ hf₁ hf₂
  · intro a f _ hf; rw [mul_smul_comm]; exact Submodule.smul_mem _ a hf

open Classical in
/-- Inner reduction: if `(y (Fin.last s)) ^ d₀ ∈ lowDegSpanLastLt Y d₀ d₀`, then every monomial of
total degree `≤ k` belongs to `lowDegSpanLastLt Y k d₀`. -/
lemma monomOn_mem_lowDegSpanLastLt {s d₀ : ℕ} (Y : Finset (Fin (s + 1) → ℝ))
    (hlast : (fun y : Y ↦ (y.1 (Fin.last s)) ^ d₀) ∈ lowDegSpanLastLt Y d₀ d₀)
    {k : ℕ} {α : Fin (s + 1) → ℕ} (hα : ∑ j : Fin (s + 1), α j ≤ k) :
    monomOn Y α ∈ lowDegSpanLastLt Y k d₀ := by
  suffices ∀ r : ℕ, ∀ α : Fin (s + 1) → ℕ, α (Fin.last s) = r →
      ∑ j : Fin (s + 1), α j ≤ k → monomOn Y α ∈ lowDegSpanLastLt Y k d₀ from
    this (α (Fin.last s)) α rfl hα
  intro r
  induction r using Nat.strong_induction_on with
  | h r ihr =>
    intro α hr hα_sum
    by_cases hlt : r < d₀
    · exact Submodule.subset_span ⟨α, hα_sum, hr ▸ hlt, rfl⟩
    · have hd₀_le : d₀ ≤ r := le_of_not_gt hlt
      let γ : Fin (s + 1) → ℕ := Function.update α (Fin.last s) (r - d₀)
      have hα_eq : α = γ + Pi.single (Fin.last s) d₀ := by
        ext j
        by_cases hj : j = Fin.last s
        · subst hj
          simp only [γ, Pi.add_apply, Function.update_self, Pi.single_eq_same]
          omega
        · simp [γ, hj]
      have hsingle : monomOn Y (Pi.single (Fin.last s) d₀) =
          fun y : Y ↦ (y.1 (Fin.last s)) ^ d₀ := by
        ext y
        simp only [monomOn]
        rw [Finset.prod_eq_single (Fin.last s)]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hγ_sum : ∑ j : Fin (s + 1), γ j + d₀ ≤ k := by
        have h1 : ∑ j : Fin (s + 1), α j =
            ∑ j : Fin (s + 1), γ j + ∑ j : Fin (s + 1), (Pi.single (Fin.last s) d₀ : Fin (s + 1) → ℕ) j := by
          conv_lhs => rw [hα_eq]
          exact Finset.sum_add_distrib
        have h2 : ∑ j : Fin (s + 1), (Pi.single (Fin.last s) d₀ : Fin (s + 1) → ℕ) j = d₀ := by
          rw [Finset.sum_eq_single (Fin.last s)]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        omega
      rw [hα_eq, ← monomOn_mul, hsingle]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hlast
      · rintro _ ⟨δ, hδ_sum, hδ_lt, rfl⟩
        rw [monomOn_mul]
        have h_last_lt : (γ + δ) (Fin.last s) < r := by
          simp only [γ, Pi.add_apply, Function.update_self]
          omega
        have h_sum_le : ∑ j : Fin (s + 1), (γ + δ) j ≤ k := by
          simp only [Pi.add_apply, Finset.sum_add_distrib]
          omega
        exact ihr ((γ + δ) (Fin.last s)) h_last_lt (γ + δ) rfl h_sum_le
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro f₁ f₂ _ _ hf₁ hf₂; rw [mul_add]; exact Submodule.add_mem _ hf₁ hf₂
      · intro a f _ hf; rw [mul_smul_comm]; exact Submodule.smul_mem _ a hf

open Classical in
/-- Outer reduction: if `(y i.castSucc) ^ (E + 1) ∈ lowDegSpan Y E` for all `i : Fin s` and
`(y (Fin.last s)) ^ d₀ ∈ lowDegSpanLastLt Y d₀ d₀`, then every `lowDegSpan Y k` is contained in
`monicCubeSpan Y E d₀`. -/
theorem lowDegSpan_le_monicCubeSpan {s E d₀ : ℕ} (Y : Finset (Fin (s + 1) → ℝ))
    (hpow : ∀ i : Fin s, (fun y : Y ↦ (y.1 i.castSucc) ^ (E + 1)) ∈ lowDegSpan Y E)
    (hlast : (fun y : Y ↦ (y.1 (Fin.last s)) ^ d₀) ∈ lowDegSpanLastLt Y d₀ d₀) :
    ∀ k : ℕ, lowDegSpan Y k ≤ monicCubeSpan Y E d₀ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hsub : lowDegSpanLastLt Y k d₀ ≤ monicCubeSpan Y E d₀ := by
      rw [lowDegSpanLastLt, Submodule.span_le]
      rintro _ ⟨α, hα, hα_last, rfl⟩
      by_cases hlt : ∀ i : Fin s, α i.castSucc < E + 1
      · refine Submodule.subset_span ⟨(fun i ↦ ⟨α i.castSucc, hlt i⟩, ⟨α (Fin.last s), hα_last⟩), ?_⟩
        ext y
        simp only [monicCubeMonomOn, monomOn]
        congr 1
        ext j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp
      · push Not at hlt
        rcases hlt with ⟨i, hi⟩
        let γ : Fin (s + 1) → ℕ := Function.update α i.castSucc (α i.castSucc - (E + 1))
        have hα_eq : α = γ + Pi.single i.castSucc (E + 1) := by
          ext j
          by_cases hj : j = i.castSucc
          · subst hj
            simp only [γ, Pi.add_apply, Function.update_self, Pi.single_eq_same]
            omega
          · simp [γ, hj]
        have hsingle : monomOn Y (Pi.single i.castSucc (E + 1)) =
            fun y : Y ↦ (y.1 i.castSucc) ^ (E + 1) := by
          ext y
          simp only [monomOn]
          rw [Finset.prod_eq_single i.castSucc]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hγ_sum : ∑ j : Fin (s + 1), γ j + (E + 1) = ∑ j : Fin (s + 1), α j := by
          have h1 : ∑ j : Fin (s + 1), α j =
              ∑ j : Fin (s + 1), γ j + ∑ j : Fin (s + 1), (Pi.single i.castSucc (E + 1) : Fin (s + 1) → ℕ) j := by
            conv_lhs => rw [hα_eq]
            exact Finset.sum_add_distrib
          have h2 : ∑ j : Fin (s + 1), (Pi.single i.castSucc (E + 1) : Fin (s + 1) → ℕ) j = E + 1 := by
            rw [Finset.sum_eq_single i.castSucc]
            · simp
            · intro j _ hj; simp [hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          omega
        have h_in_low : monomOn Y α ∈ lowDegSpan Y ((∑ j : Fin (s + 1), γ j) + E) := by
          rw [hα_eq, ← monomOn_mul, hsingle]
          exact mul_mem_lowDegSpan Y le_rfl (hpow i)
        have hdeg_lt : (∑ j : Fin (s + 1), γ j) + E < k := by omega
        exact ih ((∑ j : Fin (s + 1), γ j) + E) hdeg_lt h_in_low
    rw [lowDegSpan, Submodule.span_le]
    rintro _ ⟨α, hα, rfl⟩
    exact hsub (monomOn_mem_lowDegSpanLastLt Y hlast hα)

/-- **Two-Step Power-Reduction Bound on Monic Hypersurfaces**: If `Y ⊆ ℝ^(s + 1)` satisfies
`(y i.castSucc) ^ (E + 1) ∈ lowDegSpan Y E` for all `i : Fin s` and
`(y (Fin.last s)) ^ d₀ ∈ lowDegSpanLastLt Y d₀ d₀`, then `#Y ≤ d₀ * (E + 1) ^ s`. -/
theorem card_le_mul_pow_of_pow_mem_lowDegSpan {s E d₀ : ℕ} (Y : Finset (Fin (s + 1) → ℝ))
    (hpow : ∀ i : Fin s, (fun y : Y ↦ (y.1 i.castSucc) ^ (E + 1)) ∈ lowDegSpan Y E)
    (hlast : (fun y : Y ↦ (y.1 (Fin.last s)) ^ d₀) ∈ lowDegSpanLastLt Y d₀ d₀) :
    #Y ≤ d₀ * (E + 1) ^ s := by
  have hall : ∀ α : Fin (s + 1) → ℕ, monomOn Y α ∈ monicCubeSpan Y E d₀ := fun α ↦
    lowDegSpan_le_monicCubeSpan Y hpow hlast (∑ j, α j) (monomOn_mem_lowDegSpan Y le_rfl)
  have hspan_eq : Submodule.span ℝ (Set.range (monomOn Y)) = monicCubeSpan Y E d₀ := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨α, rfl⟩; exact hall α
    · rw [monicCubeSpan, Submodule.span_le]
      rintro _ ⟨β, rfl⟩
      exact Submodule.subset_span ⟨Fin.lastCases β.2.1 (fun i ↦ (β.1 i).1), rfl⟩
  have hmul : ∀ {f g : Y → ℝ}, f ∈ monicCubeSpan Y E d₀ → g ∈ monicCubeSpan Y E d₀ →
      f * g ∈ monicCubeSpan Y E d₀ := by
    intro f g hf hg
    rw [← hspan_eq] at hf hg ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨α, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨β, rfl⟩
        rw [monomOn_mul]
        exact Submodule.subset_span ⟨α + β, rfl⟩
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro g₁ g₂ _ _ hg₁ hg₂; rw [mul_add]; exact Submodule.add_mem _ hg₁ hg₂
      · intro a g₁ _ hg₁; rw [mul_smul_comm]; exact Submodule.smul_mem _ a hg₁
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro f₁ f₂ _ _ hf₁ hf₂; rw [add_mul]; exact Submodule.add_mem _ hf₁ hf₂
    · intro a f₁ _ hf₁; rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hf₁
  have hone : (1 : Y → ℝ) ∈ monicCubeSpan Y E d₀ := by
    rw [← monomOn_zero Y]
    exact hall 0
  have hcoord : ∀ j : Fin (s + 1), (fun y : Y ↦ y.1 j) ∈ monicCubeSpan Y E d₀ := by
    intro j
    classical
    have h1 : (fun y : Y ↦ y.1 j) = monomOn Y (Pi.single j 1) := by
      ext y
      simp only [monomOn]
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [h1]
    exact hall (Pi.single j 1)
  have htop : monicCubeSpan Y E d₀ = ⊤ := by
    classical
    rw [eq_top_iff]
    intro f _
    have hf_sum : f = ∑ y₀ : Y, f y₀ • Pi.single y₀ (1 : ℝ) := by
      ext y
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_boole]
      rw [Finset.sum_eq_single y]
      · simp
      · intro y₀ _ hy₀; simp [hy₀.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    rw [hf_sum]
    refine Submodule.sum_mem _ fun y₀ _ ↦ Submodule.smul_mem _ (f y₀) ?_
    have hsep : ∀ z : Y, ∃ g ∈ monicCubeSpan Y E d₀, z ≠ y₀ → g y₀ = 1 ∧ g z = 0 := by
      intro z
      by_cases hz : z = y₀
      · exact ⟨1, hone, fun h ↦ absurd hz h⟩
      · have hne : z.1 ≠ y₀.1 := Subtype.coe_ne_coe.mpr hz
        obtain ⟨j, hj⟩ : ∃ j : Fin (s + 1), z.1 j ≠ y₀.1 j := Function.ne_iff.mp hne
        have hdiff_ne : y₀.1 j - z.1 j ≠ 0 := sub_ne_zero.mpr hj.symm
        let g : Y → ℝ := (y₀.1 j - z.1 j)⁻¹ • ((fun y : Y ↦ y.1 j) - z.1 j • (1 : Y → ℝ))
        refine ⟨g, Submodule.smul_mem _ _ (Submodule.sub_mem _ (hcoord j) (Submodule.smul_mem _ _ hone)),
          fun _ ↦ ⟨?_, ?_⟩⟩
        · simp [g, inv_mul_cancel₀ hdiff_ne]
        · simp [g]
    choose g hg_mem hg_sep using hsep
    let χ : Y → ℝ := ∏ z ∈ (Finset.univ : Finset Y).erase y₀, g z
    have hχ_mem : χ ∈ monicCubeSpan Y E d₀ := by
      dsimp [χ]
      refine Finset.prod_induction _ (fun h ↦ h ∈ monicCubeSpan Y E d₀) (fun _ _ ↦ hmul) hone ?_
      intro z _
      exact hg_mem z
    have hχ_eq : χ = Pi.single y₀ (1 : ℝ) := by
      ext y
      simp only [χ, Finset.prod_apply, Pi.single_apply]
      by_cases hy : y = y₀
      · subst hy
        rw [if_pos rfl]
        exact Finset.prod_eq_one fun z hz ↦ (hg_sep z (Finset.mem_erase.mp hz).1).1
      · rw [if_neg hy]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
          (hg_sep y hy).2
    rwa [← hχ_eq]
  have hfinrank_top : Module.finrank ℝ (monicCubeSpan Y E d₀) = #Y := by
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_coe]
  have hfinrank_le : Module.finrank ℝ (monicCubeSpan Y E d₀) ≤ d₀ * (E + 1) ^ s := by
    classical
    rw [monicCubeSpan]
    refine (finrank_span_le_card (Set.range (monicCubeMonomOn Y E d₀))).trans ?_
    rw [Set.toFinset_range]
    refine Finset.card_image_le.trans ?_
    simp [mul_comm]
  omega

/-
## Section 2: Monic Hypersurface Polynomials (`polySpanLastLt`) and Cauchy Root Bound
-/

/-- The subspace of `(Fin (s + 1) → ℝ) → ℝ` spanned by monomials of total degree `≤ k` and
last-coordinate degree `< d₀`. -/
noncomputable def polySpanLastLt (s k d₀ : ℕ) : Submodule ℝ ((Fin (s + 1) → ℝ) → ℝ) :=
  Submodule.span ℝ {f : (Fin (s + 1) → ℝ) → ℝ | ∃ α : Fin (s + 1) → ℕ,
    (∑ j : Fin (s + 1), α j ≤ k) ∧ α (Fin.last s) < d₀ ∧ f = spaceMonom α}

lemma polySpanLastLt_le_polySpan (s k d₀ : ℕ) :
    polySpanLastLt s k d₀ ≤ polySpan (s + 1) k := by
  refine Submodule.span_mono ?_
  rintro _ ⟨α, hα, _, rfl⟩
  exact ⟨α, hα, rfl⟩

lemma polySpanLastLt_restrict_mem_lowDegSpanLastLt {s k d₀ : ℕ} (Y : Finset (Fin (s + 1) → ℝ))
    {r : (Fin (s + 1) → ℝ) → ℝ} (hr : r ∈ polySpanLastLt s k d₀) :
    (fun y : Y ↦ r y.1) ∈ lowDegSpanLastLt Y k d₀ := by
  let restrictLinear : ((Fin (s + 1) → ℝ) → ℝ) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun g y ↦ g y.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change restrictLinear r ∈ lowDegSpanLastLt Y k d₀
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨α, hα, hα_last, rfl⟩
    exact Submodule.subset_span ⟨α, hα, hα_last, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ hf₁ hf₂; rw [map_add]; exact Submodule.add_mem _ hf₁ hf₂
  · intro a f₁ _ hf₁; rw [map_smul]; exact Submodule.smul_mem _ a hf₁

open Classical in
lemma polySpanLastLt_hasDerivAt_last {s d₀ : ℕ} {r : (Fin (s + 1) → ℝ) → ℝ}
    (hr : r ∈ polySpanLastLt s (d₀ + 1) (d₀ + 1)) :
    ∃ dr ∈ polySpanLastLt s d₀ d₀, ∀ x : Fin (s + 1) → ℝ,
      HasDerivAt (fun t : ℝ ↦ r (Function.update x (Fin.last s) t)) (dr x) (x (Fin.last s)) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨α, hα, hα_last, rfl⟩
    by_cases h0 : α (Fin.last s) = 0
    · refine ⟨0, Submodule.zero_mem _, fun x ↦ ?_⟩
      let C : ℝ := ∏ j ∈ Finset.univ.erase (Fin.last s), (x j) ^ (α j)
      have hfun : (fun t : ℝ ↦ spaceMonom α (Function.update x (Fin.last s) t)) =
          fun _ : ℝ ↦ C := by
        ext t
        simp only [spaceMonom]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last s)),
          Function.update_self, h0, pow_zero, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hfun]
      simpa using hasDerivAt_const (x (Fin.last s)) C
    · have hpos : 1 ≤ α (Fin.last s) := Nat.one_le_iff_ne_zero.mpr h0
      let β : Fin (s + 1) → ℕ := Function.update α (Fin.last s) (α (Fin.last s) - 1)
      have hβ_sum : ∑ j : Fin (s + 1), β j ≤ d₀ := by
        have h1 : ∑ j : Fin (s + 1), β j + 1 = ∑ j : Fin (s + 1), α j := by
          rw [← Finset.add_sum_erase Finset.univ β (Finset.mem_univ (Fin.last s)),
            ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ (Fin.last s))]
          simp only [β, Function.update_self]
          have h2 : ∑ j ∈ Finset.univ.erase (Fin.last s),
              Function.update α (Fin.last s) (α (Fin.last s) - 1) j =
              ∑ j ∈ Finset.univ.erase (Fin.last s), α j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          rw [h2]
          omega
        omega
      have hβ_last : β (Fin.last s) < d₀ := by
        simp only [β, Function.update_self]
        omega
      refine ⟨(α (Fin.last s) : ℝ) • spaceMonom β,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, hβ_sum, hβ_last, rfl⟩), fun x ↦ ?_⟩
      let C : ℝ := ∏ j ∈ Finset.univ.erase (Fin.last s), (x j) ^ (α j)
      have hfun : (fun t : ℝ ↦ spaceMonom α (Function.update x (Fin.last s) t)) =
          fun t : ℝ ↦ t ^ (α (Fin.last s)) * C := by
        ext t
        simp only [spaceMonom]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last s)),
          Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hval : ((α (Fin.last s) : ℝ) • spaceMonom β) x =
          ((α (Fin.last s) : ℝ) * (x (Fin.last s)) ^ (α (Fin.last s) - 1)) * C := by
        simp only [Pi.smul_apply, smul_eq_mul, spaceMonom, mul_assoc]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last s))]
        simp only [β, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hfun, hval]
      exact (hasDerivAt_pow (α (Fin.last s)) (x (Fin.last s))).mul_const C
  · refine ⟨0, Submodule.zero_mem _, fun x ↦ ?_⟩
    simpa using hasDerivAt_const (x (Fin.last s)) (0 : ℝ)
  · rintro f₁ f₂ _ _ ⟨df₁, hdf₁, h₁⟩ ⟨df₂, hdf₂, h₂⟩
    refine ⟨df₁ + df₂, Submodule.add_mem _ hdf₁ hdf₂, fun x ↦ (h₁ x).add (h₂ x)⟩
  · rintro a f₁ _ ⟨df₁, hdf₁, h₁⟩
    refine ⟨a • df₁, Submodule.smul_mem _ a hdf₁, fun x ↦ (h₁ x).const_mul a⟩

lemma polySpanLastLt_bound {s d₀ : ℕ} (hd₀ : 1 ≤ d₀) {r : (Fin (s + 1) → ℝ) → ℝ}
    (hr : r ∈ polySpanLastLt s d₀ d₀) :
    ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Fin (s + 1) → ℝ,
      (∀ i : Fin s, |x i.castSucc| ≤ R) → R ≤ |x (Fin.last s)| →
      |r x| ≤ Cr * R * |x (Fin.last s)| ^ (d₀ - 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨α, hα, hα_last, rfl⟩
    refine ⟨1, zero_le_one, fun R hR x hx hlast ↦ ?_⟩
    rw [one_mul, spaceMonom, Finset.abs_prod, Fin.prod_univ_castSucc]
    have h1 : ∏ i : Fin s, |x i.castSucc ^ α i.castSucc| ≤ R ^ (∑ i : Fin s, α i.castSucc) := by
      calc ∏ i : Fin s, |x i.castSucc ^ α i.castSucc|
          = ∏ i : Fin s, |x i.castSucc| ^ α i.castSucc := by simp only [abs_pow]
        _ ≤ ∏ i : Fin s, R ^ α i.castSucc := by
            refine Finset.prod_le_prod (fun i _ ↦ by positivity) (fun i _ ↦ ?_)
            exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
        _ = R ^ (∑ i : Fin s, α i.castSucc) := Finset.prod_pow_eq_pow_sum _ _ _
    have hsum_init : ∑ i : Fin s, α i.castSucc ≤ d₀ - α (Fin.last s) := by
      rw [Fin.sum_univ_castSucc] at hα
      omega
    have hlast_ge1 : 1 ≤ |x (Fin.last s)| := hR.trans hlast
    have h2 : R ^ (∑ i : Fin s, α i.castSucc) ≤ R * |x (Fin.last s)| ^ (d₀ - 1 - α (Fin.last s)) := by
      calc R ^ (∑ i : Fin s, α i.castSucc)
          ≤ R ^ (d₀ - α (Fin.last s)) := pow_le_pow_right₀ hR hsum_init
        _ = R * R ^ (d₀ - 1 - α (Fin.last s)) := by
            have h_exp : d₀ - α (Fin.last s) = 1 + (d₀ - 1 - α (Fin.last s)) := by omega
            rw [h_exp, pow_add, pow_one]
        _ ≤ R * |x (Fin.last s)| ^ (d₀ - 1 - α (Fin.last s)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_pow_left₀ (by positivity) hlast _
    calc (∏ i : Fin s, |x i.castSucc ^ α i.castSucc|) * |x (Fin.last s) ^ α (Fin.last s)|
        = (∏ i : Fin s, |x i.castSucc ^ α i.castSucc|) * |x (Fin.last s)| ^ α (Fin.last s) := by
          rw [abs_pow]
      _ ≤ (R * |x (Fin.last s)| ^ (d₀ - 1 - α (Fin.last s))) * |x (Fin.last s)| ^ α (Fin.last s) := by
          refine mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ = R * (|x (Fin.last s)| ^ (d₀ - 1 - α (Fin.last s)) * |x (Fin.last s)| ^ α (Fin.last s)) := by ring
      _ = R * |x (Fin.last s)| ^ (d₀ - 1) := by
          rw [← pow_add]
          have h_exp : d₀ - 1 - α (Fin.last s) + α (Fin.last s) = d₀ - 1 := by omega
          rw [h_exp]
  · refine ⟨0, le_rfl, fun R _ x _ _ ↦ by simp⟩
  · rintro f₁ f₂ _ _ ⟨C₁, hC₁, h₁⟩ ⟨C₂, hC₂, h₂⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun R hR x hx hlast ↦ ?_⟩
    calc |f₁ x + f₂ x| ≤ |f₁ x| + |f₂ x| := abs_add_le _ _
      _ ≤ C₁ * R * |x (Fin.last s)| ^ (d₀ - 1) + C₂ * R * |x (Fin.last s)| ^ (d₀ - 1) :=
          add_le_add (h₁ R hR x hx hlast) (h₂ R hR x hx hlast)
      _ = (C₁ + C₂) * R * |x (Fin.last s)| ^ (d₀ - 1) := by ring
  · rintro a f₁ _ ⟨C₁, hC₁, h₁⟩
    refine ⟨|a| * C₁, mul_nonneg (abs_nonneg a) hC₁, fun R hR x hx hlast ↦ ?_⟩
    calc |a * f₁ x| = |a| * |f₁ x| := abs_mul a (f₁ x)
      _ ≤ |a| * (C₁ * R * |x (Fin.last s)| ^ (d₀ - 1)) :=
          mul_le_mul_of_nonneg_left (h₁ R hR x hx hlast) (abs_nonneg a)
      _ = (|a| * C₁) * R * |x (Fin.last s)| ^ (d₀ - 1) := by ring

/-- **Cauchy Root Bound for Monic Multivariate Polynomials**: If `q x = (x (Fin.last s)) ^ d₀ - r x`
with `|r x| ≤ Cr * R * |x (Fin.last s)| ^ (d₀ - 1)` for `1 ≤ R ≤ |x (Fin.last s)|`, then whenever
`1 ≤ R`, `∀ i : Fin s, |x i.castSucc| ≤ R`, and `|q x| ≤ 1`, we have
`|x (Fin.last s)| ≤ (Cr + 1) * R < (Cr + 2) * R`. -/
lemma monic_cauchy_bound {s d₀ : ℕ} (hd₀ : 1 ≤ d₀) {Cr R : ℝ} (hCr : 0 ≤ Cr) (hR : 1 ≤ R)
    {r : (Fin (s + 1) → ℝ) → ℝ}
    (hCr_bound : ∀ x : Fin (s + 1) → ℝ, (∀ i : Fin s, |x i.castSucc| ≤ R) →
      R ≤ |x (Fin.last s)| → |r x| ≤ Cr * R * |x (Fin.last s)| ^ (d₀ - 1))
    {x : Fin (s + 1) → ℝ} (hx : ∀ i : Fin s, |x i.castSucc| ≤ R)
    (hq : |(x (Fin.last s)) ^ d₀ - r x| ≤ 1) :
    |x (Fin.last s)| < (Cr + 2) * R := by
  by_cases hlt : |x (Fin.last s)| < R
  · nlinarith
  · have hlast : R ≤ |x (Fin.last s)| := le_of_not_gt hlt
    have hr_le := hCr_bound x hx hlast
    have hpow_eq : |x (Fin.last s)| ^ d₀ = |x (Fin.last s)| * |x (Fin.last s)| ^ (d₀ - 1) := by
      have h_exp : d₀ = 1 + (d₀ - 1) := by omega
      conv_lhs => rw [h_exp, pow_add, pow_one]
    have hlast_pos : 0 < |x (Fin.last s)| := by linarith
    have hpow_pos : 0 < |x (Fin.last s)| ^ (d₀ - 1) := pow_pos hlast_pos _
    have hpow_ge1 : 1 ≤ |x (Fin.last s)| ^ (d₀ - 1) := one_le_pow₀ (hR.trans hlast)
    have h_abs_pow : |x (Fin.last s)| ^ d₀ ≤ |(x (Fin.last s)) ^ d₀ - r x| + |r x| := by
      rw [← abs_pow]
      have h_id : (x (Fin.last s)) ^ d₀ = ((x (Fin.last s)) ^ d₀ - r x) + r x := by ring
      conv_lhs => rw [h_id]
      exact abs_add_le _ _
    have h_mul_le : |x (Fin.last s)| * |x (Fin.last s)| ^ (d₀ - 1) ≤
        ((Cr + 1) * R) * |x (Fin.last s)| ^ (d₀ - 1) := by
      rw [← hpow_eq]
      nlinarith
    have h_le : |x (Fin.last s)| ≤ (Cr + 1) * R := le_of_mul_le_mul_right h_mul_le hpow_pos
    nlinarith

lemma penInit_hasDerivAt_castSucc {s : ℕ} (D' : ℕ) (y : Fin (s + 1) → ℝ) (i : Fin s) :
    HasDerivAt (fun t : ℝ ↦ pen D' (fun i' : Fin s ↦ Function.update y i.castSucc t i'.castSucc))
      ((y i.castSucc) ^ (2 * D' + 1)) (y i.castSucc) := by
  have hfun : (fun t : ℝ ↦ pen D' (fun i' : Fin s ↦ Function.update y i.castSucc t i'.castSucc)) =
      fun t : ℝ ↦ pen D' (Function.update (fun i' : Fin s ↦ y i'.castSucc) i t) := by
    ext t
    congr 1
    ext i'
    by_cases h : i' = i
    · subst h; simp
    · have hne : i'.castSucc ≠ i.castSucc := (Fin.castSucc_injective s).ne h
      simp [h, hne]
  rw [hfun]
  exact pen_hasDerivAt D' (fun i' : Fin s ↦ y i'.castSucc) i

lemma penInit_hasDerivAt_last {s : ℕ} (D' : ℕ) (y : Fin (s + 1) → ℝ) :
    HasDerivAt (fun t : ℝ ↦ pen D' (fun i' : Fin s ↦ Function.update y (Fin.last s) t i'.castSucc))
      0 (y (Fin.last s)) := by
  have hfun : (fun t : ℝ ↦ pen D' (fun i' : Fin s ↦ Function.update y (Fin.last s) t i'.castSucc)) =
      fun _ : ℝ ↦ pen D' (fun i' : Fin s ↦ y i'.castSucc) := by
    ext t
    congr 1
    ext i'
    rw [Function.update_of_ne (Fin.castSucc_ne_last i')]
  rw [hfun]
  exact hasDerivAt_const (y (Fin.last s)) _

open Classical in
/-- **Regular Monic Zero-Locus Sign-Cell Bound**: If `q x = (x (Fin.last s)) ^ d₀ - r x` with
`1 ≤ d₀` and `r ∈ polySpanLastLt s d₀ d₀`, and `X` is a finite set of points on `{q x = 0}` where
`∂_s q x ≠ 0` and where `X` has pairwise distinct strict sign patterns on `h c` (`c ∈ S`), then
`#X ≤ d₀ * (2 * (D + 2 * d₀) + 1) ^ s`. -/
theorem card_sign_cells_on_monic_zero_regular_le {ι : Type*} {s D d₀ : ℕ} (hd₀ : 1 ≤ d₀)
    (S : Finset ι) (d : ι → ℕ) (h : ι → (Fin (s + 1) → ℝ) → ℝ)
    (hh : ∀ c ∈ S, h c ∈ polySpan (s + 1) (d c)) (hD : ∑ c ∈ S, d c ≤ D)
    {r dr : (Fin (s + 1) → ℝ) → ℝ} (hr : r ∈ polySpanLastLt s d₀ d₀)
    (hdr_mem : dr ∈ polySpanLastLt s (d₀ - 1) (d₀ - 1))
    (hdr_deriv : ∀ x : Fin (s + 1) → ℝ,
      HasDerivAt (fun t : ℝ ↦ r (Function.update x (Fin.last s) t)) (dr x) (x (Fin.last s)))
    (X : Finset (Fin (s + 1) → ℝ))
    (hq_zero : ∀ x ∈ X, (x (Fin.last s)) ^ d₀ - r x = 0)
    (hdqs_nz : ∀ x ∈ X, (d₀ : ℝ) * (x (Fin.last s)) ^ (d₀ - 1) - dr x ≠ 0)
    (hnz : ∀ x ∈ X, ∀ c ∈ S, h c x ≠ 0)
    (hsep : ∀ x₁ ∈ X, ∀ x₂ ∈ X, (∀ c ∈ S, (0 < h c x₁ ↔ 0 < h c x₂)) → x₁ = x₂) :
    #X ≤ d₀ * (2 * (D + 2 * d₀) + 1) ^ s := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  let D' : ℕ := D + 2 * d₀
  let q : (Fin (s + 1) → ℝ) → ℝ := fun x ↦ (x (Fin.last s)) ^ d₀ - r x
  let dqs : (Fin (s + 1) → ℝ) → ℝ := fun x ↦ (d₀ : ℝ) * (x (Fin.last s)) ^ (d₀ - 1) - dr x
  have hpow_mem : ∀ k : ℕ, (fun x : Fin (s + 1) → ℝ ↦ (x (Fin.last s)) ^ k) ∈ polySpan (s + 1) k := by
    intro k
    have heq : (fun x : Fin (s + 1) → ℝ ↦ (x (Fin.last s)) ^ k) =
        spaceMonom (Pi.single (Fin.last s) k) := by
      ext x
      simp only [spaceMonom]
      rw [Finset.prod_eq_single (Fin.last s)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [heq]
    refine Submodule.subset_span ⟨Pi.single (Fin.last s) k, ?_, rfl⟩
    rw [Finset.sum_eq_single (Fin.last s)]
    · simp
    · intro j _ hj; simp [hj]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have hq_mem : q ∈ polySpan (s + 1) d₀ :=
    Submodule.sub_mem _ (hpow_mem d₀) (polySpanLastLt_le_polySpan s d₀ d₀ hr)
  have hdqs_mem : dqs ∈ polySpan (s + 1) d₀ := by
    refine polySpan_mono (Nat.sub_le d₀ 1) ?_
    exact Submodule.sub_mem _ (Submodule.smul_mem _ (d₀ : ℝ) (hpow_mem (d₀ - 1)))
      (polySpanLastLt_le_polySpan s (d₀ - 1) (d₀ - 1) hdr_mem)
  have hq_deriv_last : ∀ x : Fin (s + 1) → ℝ,
      HasDerivAt (fun t : ℝ ↦ q (Function.update x (Fin.last s) t)) (dqs x) (x (Fin.last s)) := by
    intro x
    have hfun : (fun t : ℝ ↦ (Function.update x (Fin.last s) t (Fin.last s)) ^ d₀) =
        fun t : ℝ ↦ t ^ d₀ := by
      ext t; simp
    have hd1 : HasDerivAt (fun t : ℝ ↦ (Function.update x (Fin.last s) t (Fin.last s)) ^ d₀)
        ((d₀ : ℝ) * (x (Fin.last s)) ^ (d₀ - 1)) (x (Fin.last s)) := by
      rw [hfun]
      exact hasDerivAt_pow d₀ (x (Fin.last s))
    exact hd1.sub (hdr_deriv x)
  let P : (Fin (s + 1) → ℝ) → ℝ := ∏ c ∈ S, h c
  have hP_mem : P ∈ polySpan (s + 1) D := polySpan_mono hD (polySpan_prod S d h hh)
  let P2 : (Fin (s + 1) → ℝ) → ℝ := P * P
  have hP2_mem : P2 ∈ polySpan (s + 1) (2 * D) := by
    have h2D : D + D = 2 * D := (two_mul D).symm
    rw [← h2D]
    exact polySpan_mul hP_mem hP_mem
  let dqs2 : (Fin (s + 1) → ℝ) → ℝ := dqs * dqs
  let F : (Fin (s + 1) → ℝ) → ℝ := dqs2 * P2
  have hF_mem_2D : F ∈ polySpan (s + 1) (2 * D + 2 * d₀) := by
    have hdqs2 : dqs2 ∈ polySpan (s + 1) (2 * d₀) := by
      have h2d : d₀ + d₀ = 2 * d₀ := (two_mul d₀).symm
      rw [← h2d]
      exact polySpan_mul hdqs_mem hdqs_mem
    have hsum : 2 * d₀ + 2 * D = 2 * D + 2 * d₀ := by omega
    rw [← hsum]
    exact polySpan_mul hdqs2 hP2_mem
  have hF_mem : F ∈ polySpan (s + 1) (2 * D') :=
    polySpan_mono (by dsimp [D']; omega) hF_mem_2D
  have hF_cont : Continuous F := polySpan_continuous hF_mem
  have hq_cont : Continuous q := polySpan_continuous hq_mem
  choose dq hdq_mem hdq_deriv using polySpan_hasDerivAt hq_mem
  choose ddqs hddqs_mem hddqs_deriv using polySpan_hasDerivAt hdqs_mem
  choose dP2 hdP2_mem hdP2_deriv using polySpan_hasDerivAt hP2_mem
  let G : Fin (s + 1) → (Fin (s + 1) → ℝ) → ℝ :=
    fun j x ↦ 2 * ddqs j x * P2 x + dqs x * dP2 j x
  have hG_mem : ∀ j : Fin (s + 1), G j ∈ polySpan (s + 1) (2 * D + d₀) := by
    intro j
    have h1 : ddqs j * P2 ∈ polySpan (s + 1) (2 * D + d₀) := by
      rw [Nat.add_comm (2 * D) d₀]
      exact polySpan_mul (hddqs_mem j) hP2_mem
    have h2 : dqs * dP2 j ∈ polySpan (s + 1) (2 * D + d₀) := by
      rw [Nat.add_comm (2 * D) d₀]
      exact polySpan_mul hdqs_mem (hdP2_mem j)
    have hfun : G j = (2 : ℝ) • (ddqs j * P2) + dqs * dP2 j := by
      ext x; simp [G, mul_assoc]
    rw [hfun]
    exact Submodule.add_mem _ (Submodule.smul_mem _ 2 h1) h2
  have hF_deriv : ∀ j : Fin (s + 1), ∀ y : Fin (s + 1) → ℝ,
      HasDerivAt (fun t : ℝ ↦ F (Function.update y j t)) (dqs y * G j y) (y j) := by
    intro j y
    have hd_dqs : HasDerivAt (fun t : ℝ ↦ dqs (Function.update y j t)) (ddqs j y) (y j) :=
      hddqs_deriv j y
    have hd_dqs2 : HasDerivAt (fun t : ℝ ↦ dqs2 (Function.update y j t))
        (ddqs j y * dqs y + dqs y * ddqs j y) (y j) := by
      have hd := hd_dqs.mul hd_dqs
      rw [Function.update_eq_self] at hd
      exact hd
    have hd_F := hd_dqs2.mul (hdP2_deriv j y)
    rw [Function.update_eq_self] at hd_F
    refine hd_F.congr_deriv ?_
    dsimp [G, dqs2]
    ring
  let H : Fin s → (Fin (s + 1) → ℝ) → ℝ :=
    fun i x ↦ dqs x * G i.castSucc x - dq i.castSucc x * G (Fin.last s) x
  have hH_mem : ∀ i : Fin s, H i ∈ polySpan (s + 1) (2 * D') := by
    intro i
    have hdeg : d₀ + (2 * D + d₀) ≤ 2 * D' := by dsimp [D']; omega
    have h1 : dqs * G i.castSucc ∈ polySpan (s + 1) (2 * D') :=
      polySpan_mono hdeg (polySpan_mul hdqs_mem (hG_mem i.castSucc))
    have h2 : dq i.castSucc * G (Fin.last s) ∈ polySpan (s + 1) (2 * D') :=
      polySpan_mono hdeg (polySpan_mul (hdq_mem i.castSucc) (hG_mem (Fin.last s)))
    exact Submodule.sub_mem _ h1 h2
  have hH_cont : ∀ i : Fin s, Continuous (H i) := fun i ↦ polySpan_continuous (hH_mem i)
  obtain ⟨Cr, hCr_nonneg, hCr_bound⟩ := polySpanLastLt_bound hd₀ hr
  obtain ⟨CF, hCF_nonneg, hCF_bound⟩ := polySpan_bound_on_cube hF_mem
  let penInit : (Fin (s + 1) → ℝ) → ℝ := fun x ↦ pen D' (fun i : Fin s ↦ x i.castSucc)
  have hpenInit_nonneg : ∀ x, 0 ≤ penInit x := fun x ↦ pen_nonneg D' _
  have hpenInit_cont : Continuous penInit :=
    (pen_continuous D').comp (continuous_pi fun i ↦ continuous_apply i.castSucc)
  have hF_pos : ∀ x₀ ∈ X, 0 < F x₀ := by
    intro x₀ hx₀
    have hP_nz : P x₀ ≠ 0 := by
      simp only [P, Finset.prod_apply]
      exact Finset.prod_ne_zero_iff.mpr fun c hc ↦ hnz x₀ hx₀ c hc
    have hP2_pos : 0 < P2 x₀ := mul_self_pos.mpr hP_nz
    have hdqs2_pos : 0 < dqs2 x₀ := mul_self_pos.mpr (hdqs_nz x₀ hx₀)
    exact mul_pos hdqs2_pos hP2_pos
  let εf : (Fin (s + 1) → ℝ) → ℝ := fun x₀ ↦ F x₀ / (2 * (penInit x₀ + 1))
  have hεf_pos : ∀ x₀ ∈ X, 0 < εf x₀ := by
    intro x₀ hx₀
    have h1 : 0 < F x₀ := hF_pos x₀ hx₀
    have h2 : 0 ≤ penInit x₀ := hpenInit_nonneg x₀
    positivity
  let ε : ℝ := X.inf' hX εf
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hX).mpr hεf_pos
  let Φ₀ : (Fin (s + 1) → ℝ) → ℝ := fun x ↦ F x - ε * penInit x
  have hΦ₀_cont : Continuous Φ₀ := hF_cont.sub (continuous_const.mul hpenInit_cont)
  have hΦ₀_pos : ∀ x₀ ∈ X, 0 < Φ₀ x₀ := by
    intro x₀ hx₀
    have hle : ε ≤ εf x₀ := Finset.inf'_le εf hx₀
    have hpen : 0 ≤ penInit x₀ := hpenInit_nonneg x₀
    have h1 : ε * penInit x₀ < ε * (penInit x₀ + 1) := by nlinarith
    have h2 : ε * (penInit x₀ + 1) ≤ F x₀ / 2 := by
      have hdenom : 0 < 2 * (penInit x₀ + 1) := by positivity
      have := (le_div_iff₀ hdenom).mp hle
      linarith
    have h3 : 0 < F x₀ := hF_pos x₀ hx₀
    dsimp [Φ₀]
    linarith
  let U : (Fin (s + 1) → ℝ) → Set (Fin (s + 1) → ℝ) :=
    fun x₀ ↦ {x : Fin (s + 1) → ℝ | ∀ c ∈ S, 0 < h c x₀ * h c x}
  have hU_self : ∀ x₀ ∈ X, x₀ ∈ U x₀ := by
    intro x₀ hx₀ c hc
    exact mul_self_pos.mpr (hnz x₀ hx₀ c hc)
  have hU_open : ∀ x₀ : Fin (s + 1) → ℝ, IsOpen (U x₀) := by
    intro x₀
    have h_eq : U x₀ = ⋂ c ∈ S, {x : Fin (s + 1) → ℝ | 0 < h c x₀ * h c x} := by
      ext x; simp [U]
    rw [h_eq]
    refine isOpen_biInter_finset fun c hc ↦ ?_
    exact isOpen_lt continuous_const (continuous_const.mul (polySpan_continuous (hh c hc)))
  have hU_closure_le : ∀ x₀ : Fin (s + 1) → ℝ, ∀ x ∈ closure (U x₀), ∀ c ∈ S, 0 ≤ h c x₀ * h c x := by
    intro x₀ x hx c hc
    have hclosed : IsClosed {z : Fin (s + 1) → ℝ | 0 ≤ h c x₀ * h c z} :=
      isClosed_le continuous_const (continuous_const.mul (polySpan_continuous (hh c hc)))
    exact (closure_minimal (s := U x₀) (fun z hz ↦ le_of_lt (hz c hc)) hclosed) hx
  have hΦ₀_le_zero_of_bdry_U : ∀ x₀ ∈ X, ∀ x ∈ closure (U x₀), x ∉ U x₀ → Φ₀ x ≤ 0 := by
    intro x₀ hx₀ x hx_cl hx_not_U
    change ¬ ∀ c ∈ S, 0 < h c x₀ * h c x at hx_not_U
    push Not at hx_not_U
    rcases hx_not_U with ⟨c, hc, hle⟩
    have hge : 0 ≤ h c x₀ * h c x := hU_closure_le x₀ x hx_cl c hc
    have heq : h c x₀ * h c x = 0 := le_antisymm hle hge
    have hcx_zero : h c x = 0 := (mul_eq_zero.mp heq).resolve_left (hnz x₀ hx₀ c hc)
    have hPx_zero : P x = 0 := by
      simp only [P, Finset.prod_apply]
      exact Finset.prod_eq_zero hc hcx_zero
    have hFx_zero : F x = 0 := by simp [F, P2, hPx_zero]
    have hpen_nonneg : 0 ≤ penInit x := hpenInit_nonneg x
    dsimp [Φ₀]
    rw [hFx_zero]
    nlinarith
  have hU_disj : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ y, y ∈ U x₁ → y ∈ U x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ y hy₁ hy₂
    refine hsep x₁ hx₁ x₂ hx₂ fun c hc ↦ ?_
    have h1 : 0 < h c x₁ * h c y := hy₁ c hc
    have h2 : 0 < h c x₂ * h c y := hy₂ c hc
    rw [mul_pos_iff] at h1 h2
    constructor
    · intro hp1
      rcases h1 with ⟨_, hpy⟩ | ⟨_, hny⟩
      · rcases h2 with ⟨hp2, _⟩ | ⟨_, hny2⟩
        · exact hp2
        · linarith
      · linarith
    · intro hp2
      rcases h2 with ⟨_, hpy⟩ | ⟨_, hny⟩
      · rcases h1 with ⟨hp1, _⟩ | ⟨_, hny1⟩
        · exact hp1
        · linarith
      · linarith
  let C' : ℝ := CF * (Cr + 2) ^ (2 * D')
  have hC'_nonneg : 0 ≤ C' := by positivity
  have hcrit : ∀ x₀ : X, ∃ y ∈ U x₀.1, q y = 0 ∧
      ∀ i : Fin s, (y i.castSucc) ^ (2 * D' + 1) = ε⁻¹ * H i y := by
    rintro ⟨x₀, hx₀⟩
    let R : ℝ := (∑ i : Fin s, |x₀ i.castSucc|) + (2 * (D' : ℝ) + 2) * (C' + 1) / ε + 1
    have hR_ge_one : 1 ≤ R := by
      have h1 : 0 ≤ ∑ i : Fin s, |x₀ i.castSucc| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
      have h2 : 0 ≤ (2 * (D' : ℝ) + 2) * (C' + 1) / ε := by positivity
      linarith
    let bnd : Fin (s + 1) → ℝ := Fin.lastCases ((Cr + 2) * R) (fun _ ↦ R)
    let boxR : Set (Fin (s + 1) → ℝ) := Set.univ.pi fun j ↦ Set.Icc (-bnd j) (bnd j)
    let openBoxR : Set (Fin (s + 1) → ℝ) := Set.univ.pi fun j ↦ Set.Ioo (-bnd j) (bnd j)
    have hbox_compact : IsCompact boxR := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hopenBox_open : IsOpen openBoxR :=
      isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hopen_sub_box : openBoxR ⊆ boxR :=
      fun z hz j hj ↦ Set.Ioo_subset_Icc_self (hz j hj)
    have hx₀_openBox : x₀ ∈ openBoxR := by
      intro j _
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [bnd, Fin.lastCases_last, Set.mem_Ioo, ← abs_lt]
        refine monic_cauchy_bound hd₀ hCr_nonneg hR_ge_one (hCr_bound R hR_ge_one) (fun i ↦ ?_) ?_
        · have hi : |x₀ i.castSucc| ≤ ∑ i' : Fin s, |x₀ i'.castSucc| :=
            Finset.single_le_sum (f := fun i' : Fin s ↦ |x₀ i'.castSucc|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
          have h2 : 0 ≤ (2 * (D' : ℝ) + 2) * (C' + 1) / ε := by positivity
          linarith
        · rw [hq_zero x₀ hx₀, abs_zero]
          exact zero_le_one
      · simp only [bnd, Fin.lastCases_castSucc, Set.mem_Ioo, ← abs_lt]
        have hi : |x₀ i.castSucc| ≤ ∑ i' : Fin s, |x₀ i'.castSucc| :=
          Finset.single_le_sum (f := fun i' : Fin s ↦ |x₀ i'.castSucc|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
        have h2 : 0 ≤ (2 * (D' : ℝ) + 2) * (C' + 1) / ε := by positivity
        linarith
    let K : Set (Fin (s + 1) → ℝ) := closure (U x₀) ∩ boxR
    have hK_compact : IsCompact K := hbox_compact.inter_left isClosed_closure
    have hx₀_K : x₀ ∈ K := ⟨subset_closure (hU_self x₀ hx₀), hopen_sub_box hx₀_openBox⟩
    have hF_le_on_box : ∀ z ∈ boxR, F z ≤ C' * R ^ (2 * D') := by
      intro z hz
      have hCrR_ge1 : 1 ≤ (Cr + 2) * R := by nlinarith
      have hz_bound : ∀ j : Fin (s + 1), |z j| ≤ (Cr + 2) * R := by
        intro j
        have hzj : |z j| ≤ bnd j := abs_le.mpr (hz j (Set.mem_univ j))
        refine hzj.trans ?_
        refine Fin.lastCases (by simp [bnd]) (fun i ↦ ?_) j
        simp only [bnd, Fin.lastCases_castSucc]
        nlinarith
      calc F z ≤ |F z| := le_abs_self _
        _ ≤ CF * ((Cr + 2) * R) ^ (2 * D') := hCF_bound ((Cr + 2) * R) hCrR_ge1 z hz_bound
        _ = C' * R ^ (2 * D') := by dsimp [C']; rw [mul_pow]; ring
    let μ : ℕ → ℝ := fun n ↦ (n : ℝ) + C' * R ^ (2 * D') + 1
    let Φn : ℕ → (Fin (s + 1) → ℝ) → ℝ := fun n x ↦ Φ₀ x - μ n * (q x) ^ 2
    have hstep : ∀ n : ℕ, ∃ y ∈ K,
        Φ₀ x₀ ≤ Φn n y ∧ y ∈ U x₀ ∧
        (∀ i : Fin s, (y i.castSucc) ^ (2 * D' + 1) = ε⁻¹ * H i y) := by
      intro n
      have hΦn_cont : Continuous (Φn n) :=
        hΦ₀_cont.sub (continuous_const.mul (hq_cont.pow 2))
      obtain ⟨y, hyK, hy_max⟩ := hK_compact.exists_isMaxOn ⟨x₀, hx₀_K⟩ hΦn_cont.continuousOn
      have hΦnx₀ : Φn n x₀ = Φ₀ x₀ := by
        dsimp [Φn, q]
        rw [hq_zero x₀ hx₀]; ring
      have hΦny_ge : Φ₀ x₀ ≤ Φn n y := hΦnx₀ ▸ hy_max hx₀_K
      have hΦny_pos : 0 < Φn n y := lt_of_lt_of_le (hΦ₀_pos x₀ hx₀) hΦny_ge
      have hμ_pos : 0 < μ n := by
        have : 0 ≤ C' * R ^ (2 * D') := by positivity
        dsimp [μ]; linarith
      have hμq_nonneg : 0 ≤ μ n * (q y) ^ 2 := by positivity
      have hΦ₀y_pos : 0 < Φ₀ y := by
        dsimp [Φn] at hΦny_pos
        linarith
      have hy_U : y ∈ U x₀ := by
        by_contra hy_not_U
        have := hΦ₀_le_zero_of_bdry_U x₀ hx₀ y hyK.1 hy_not_U
        linarith
      have hFy_pos : 0 < F y := by
        have := mul_nonneg hε_pos.le (hpenInit_nonneg y)
        dsimp [Φ₀] at hΦ₀y_pos
        linarith
      have hdqsy_nz : dqs y ≠ 0 := by
        intro h0
        have : F y = 0 := by simp [F, dqs2, h0]
        linarith
      have hFy_le : F y ≤ C' * R ^ (2 * D') := hF_le_on_box y hyK.2
      have hy_init_lt : ∀ i : Fin s, |y i.castSucc| < R := by
        intro i₀
        by_contra hi₀
        have hj₀ : R ≤ |y i₀.castSucc| := le_of_not_gt hi₀
        have hpen_ge : R ^ (2 * D' + 2) / (2 * (D' : ℝ) + 2) ≤ penInit y :=
          pen_ge_on_cube_bdry D' (by linarith) i₀ hj₀
        have hR_ge_bound : (2 * (D' : ℝ) + 2) * (C' + 1) / ε ≤ R := by
          have h1 : 0 ≤ ∑ i : Fin s, |x₀ i.castSucc| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
          linarith
        have hR_ge_one_sq : R ≤ R ^ 2 := by nlinarith
        have h1 : (C' + 1) ≤ ε * R / (2 * (D' : ℝ) + 2) := by
          have hposD : 0 < 2 * (D' : ℝ) + 2 := by positivity
          have hmul := (div_le_iff₀ hε_pos).mp hR_ge_bound
          exact (le_div_iff₀ hposD).mpr (by linarith)
        have h2 : (C' + 1) * R ^ (2 * D') ≤ ε * (R ^ (2 * D' + 2) / (2 * (D' : ℝ) + 2)) := by
          have hpow_eq : R ^ (2 * D' + 2) = R ^ 2 * R ^ (2 * D') := by ring
          have hR2D_nonneg : 0 ≤ R ^ (2 * D') := by positivity
          have h1' : C' + 1 ≤ ε * R ^ 2 / (2 * (D' : ℝ) + 2) := h1.trans (by gcongr)
          calc (C' + 1) * R ^ (2 * D')
              ≤ (ε * R ^ 2 / (2 * (D' : ℝ) + 2)) * R ^ (2 * D') :=
                mul_le_mul_of_nonneg_right h1' hR2D_nonneg
            _ = ε * (R ^ (2 * D' + 2) / (2 * (D' : ℝ) + 2)) := by rw [hpow_eq]; ring
        have h3 : ε * (R ^ (2 * D' + 2) / (2 * (D' : ℝ) + 2)) ≤ ε * penInit y :=
          mul_le_mul_of_nonneg_left hpen_ge hε_pos.le
        have hR2D_pos : 0 < R ^ (2 * D') := by positivity
        dsimp [Φ₀] at hΦ₀y_pos
        linarith
      have hqy_le_one : |q y| ≤ 1 := by
        have hμq_lt : μ n * (q y) ^ 2 < μ n * 1 := by
          have hpen : 0 ≤ ε * penInit y := mul_nonneg hε_pos.le (hpenInit_nonneg y)
          have h_le1 : μ n * (q y) ^ 2 ≤ F y := by
            dsimp [Φn, Φ₀] at hΦny_pos
            linarith
          have h_lt2 : C' * R ^ (2 * D') < μ n := by
            dsimp [μ]; linarith
          linarith
        have hsq_le : (q y) ^ 2 ≤ 1 ^ 2 := by
          rw [ one_pow]
          exact le_of_lt (lt_of_mul_lt_mul_left hμq_lt hμ_pos.le)
        simpa using (sq_le_sq.mp hsq_le)
      have hy_last_lt : |y (Fin.last s)| < (Cr + 2) * R :=
        monic_cauchy_bound hd₀ hCr_nonneg hR_ge_one (hCr_bound R hR_ge_one)
          (fun i ↦ (hy_init_lt i).le) hqy_le_one
      have hy_openBox : y ∈ openBoxR := by
        intro j _
        refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simpa [bnd, ← abs_lt] using hy_last_lt
        · simpa [bnd, ← abs_lt] using hy_init_lt i
      have hnhds : K ∈ nhds y := by
        refine Filter.mem_of_superset
          ((hU_open x₀).inter hopenBox_open |>.mem_nhds ⟨hy_U, hy_openBox⟩) ?_
        exact Set.inter_subset_inter subset_closure hopen_sub_box
      have hloc : IsLocalMax (Φn n) y := hy_max.isLocalMax hnhds
      have hderiv_zero_at : ∀ j : Fin (s + 1),
          deriv ((Φn n) ∘ (fun t : ℝ ↦ Function.update y j t)) (y j) = 0 := by
        intro j
        let gj : ℝ → (Fin (s + 1) → ℝ) := fun t ↦ Function.update y j t
        have hgj_cont : Continuous gj := by
          refine continuous_pi fun j' ↦ ?_
          by_cases hjj : j' = j
          · subst hjj; simpa [gj] using continuous_id'
          · simpa [gj, hjj] using continuous_const
        have hgj_self : gj (y j) = y := Function.update_eq_self j y
        have hloc_1d : IsLocalMax ((Φn n) ∘ gj) (y j) := by
          have hloc' : IsLocalMax (Φn n) (gj (y j)) := by rwa [hgj_self]
          exact hloc'.comp_continuous hgj_cont.continuousAt
        exact hloc_1d.deriv_eq_zero
      have hlast_eq : 2 * μ n * q y = G (Fin.last s) y := by
        have hd_q2 : HasDerivAt (fun t : ℝ ↦ (q (Function.update y (Fin.last s) t)) ^ 2)
            (2 * q y * dqs y) (y (Fin.last s)) := by
          have hd := (hq_deriv_last y).mul (hq_deriv_last y)
          rw [Function.update_eq_self] at hd
          have hfun : (fun t : ℝ ↦ (q (Function.update y (Fin.last s) t)) ^ 2) =
              (fun t : ℝ ↦ q (Function.update y (Fin.last s) t)) *
              (fun t : ℝ ↦ q (Function.update y (Fin.last s) t)) := by
            ext t; exact sq _
          rw [hfun]
          exact hd.congr_deriv (by ring)
        have hd_Φn : HasDerivAt ((Φn n) ∘ (fun t : ℝ ↦ Function.update y (Fin.last s) t))
            ((dqs y * G (Fin.last s) y - ε * 0) - μ n * (2 * q y * dqs y)) (y (Fin.last s)) :=
          ((hF_deriv (Fin.last s) y).sub ((penInit_hasDerivAt_last D' y).const_mul ε)).sub
            (hd_q2.const_mul (μ n))
        have h0 : (dqs y * G (Fin.last s) y - ε * 0) - μ n * (2 * q y * dqs y) = 0 := by
          rw [← hd_Φn.deriv, hderiv_zero_at (Fin.last s)]
        have hmul : dqs y * (2 * μ n * q y) = dqs y * G (Fin.last s) y := by linarith
        exact mul_left_cancel₀ hdqsy_nz hmul
      refine ⟨y, hyK, hΦny_ge, hy_U, fun i ↦ ?_⟩
      have hd_q2 : HasDerivAt (fun t : ℝ ↦ (q (Function.update y i.castSucc t)) ^ 2)
          (2 * q y * dq i.castSucc y) (y i.castSucc) := by
        have hd := (hdq_deriv i.castSucc y).mul (hdq_deriv i.castSucc y)
        rw [Function.update_eq_self] at hd
        have hfun : (fun t : ℝ ↦ (q (Function.update y i.castSucc t)) ^ 2) =
            (fun t : ℝ ↦ q (Function.update y i.castSucc t)) *
            (fun t : ℝ ↦ q (Function.update y i.castSucc t)) := by
          ext t; exact sq _
        rw [hfun]
        exact hd.congr_deriv (by ring)
      have hd_Φn : HasDerivAt ((Φn n) ∘ (fun t : ℝ ↦ Function.update y i.castSucc t))
          ((dqs y * G i.castSucc y - ε * (y i.castSucc) ^ (2 * D' + 1)) -
            μ n * (2 * q y * dq i.castSucc y)) (y i.castSucc) :=
        ((hF_deriv i.castSucc y).sub ((penInit_hasDerivAt_castSucc D' y i).const_mul ε)).sub
          (hd_q2.const_mul (μ n))
      have h0 : (dqs y * G i.castSucc y - ε * (y i.castSucc) ^ (2 * D' + 1)) -
          μ n * (2 * q y * dq i.castSucc y) = 0 := by
        rw [← hd_Φn.deriv, hderiv_zero_at i.castSucc]
      have h_eq : ε * (y i.castSucc) ^ (2 * D' + 1) = H i y := by
        dsimp [H]
        linear_combination -h0 - dq i.castSucc y * hlast_eq
      exact (eq_inv_mul_iff_mul_eq₀ hε_pos.ne').mpr h_eq
    choose yn hyn_K hyn_ge hyn_U hyn_pow using hstep
    obtain ⟨y, hyK, φ, hφ_mono, hφ_tendsto⟩ := hK_compact.tendsto_subseq hyn_K
    have hΦ₀_ge_all : ∀ k : ℕ, Φ₀ x₀ ≤ Φ₀ (yn (φ k)) := by
      intro k
      have h1 := hyn_ge (φ k)
      have h2 : 0 ≤ μ (φ k) * (q (yn (φ k))) ^ 2 := by
        have : 0 ≤ C' * R ^ (2 * D') := by positivity
        have : 0 ≤ μ (φ k) := by dsimp [μ]; linarith
        positivity
      dsimp [Φn] at h1
      linarith
    have hΦ₀y_ge : Φ₀ x₀ ≤ Φ₀ y :=
      ge_of_tendsto (hΦ₀_cont.tendsto y |>.comp hφ_tendsto) (Filter.Eventually.of_forall hΦ₀_ge_all)
    have hΦ₀y_pos : 0 < Φ₀ y := lt_of_lt_of_le (hΦ₀_pos x₀ hx₀) hΦ₀y_ge
    have hy_U : y ∈ U x₀ := by
      by_contra hy_not_U
      have := hΦ₀_le_zero_of_bdry_U x₀ hx₀ y hyK.1 hy_not_U
      linarith
    have hqy_zero : q y = 0 := by
      by_contra hqy_ne
      have hq2_pos : 0 < (q y) ^ 2 / 2 := half_pos (sq_pos_of_ne_zero hqy_ne)
      have hq2_cont : Continuous (fun z ↦ (q z) ^ 2) := hq_cont.pow 2
      have hq2_tendsto := (hq2_cont.tendsto y).comp hφ_tendsto
      have hev : ∀ᶠ k : ℕ in Filter.atTop, (q y) ^ 2 / 2 < (q (yn (φ k))) ^ 2 :=
        hq2_tendsto.eventually (Ioi_mem_nhds ( half_lt_self (sq_pos_of_ne_zero hqy_ne)))
      rw [Filter.eventually_atTop] at hev
      rcases hev with ⟨k₀, hk₀⟩
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((C' * R ^ (2 * D') + 1) / ((q y) ^ 2 / 2))
      let k := max k₀ k₁
      have hq2_gt : (q y) ^ 2 / 2 < (q (yn (φ k))) ^ 2 := hk₀ k (le_max_left k₀ k₁)
      have hk_gt : (C' * R ^ (2 * D') + 1) / ((q y) ^ 2 / 2) < (k : ℝ) :=
        hk₁.trans_le (Nat.cast_le.mpr (le_max_right k₀ k₁))
      have hφk_ge : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      have hμ_gt : C' * R ^ (2 * D') + 1 < μ (φ k) * ((q y) ^ 2 / 2) := by
        have h1 : C' * R ^ (2 * D') + 1 < (k : ℝ) * ((q y) ^ 2 / 2) :=
          (div_lt_iff₀ hq2_pos).mp hk_gt
        have h2 : (k : ℝ) ≤ μ (φ k) := by
          have : 0 ≤ C' * R ^ (2 * D') := by positivity
          dsimp [μ]; linarith
        nlinarith
      have hμ_pos : 0 < μ (φ k) := by
        have : 0 ≤ C' * R ^ (2 * D') := by positivity
        dsimp [μ]; linarith
      have hμq2_gt : C' * R ^ (2 * D') + 1 < μ (φ k) * (q (yn (φ k))) ^ 2 := by
        nlinarith
      have hFy_le : F (yn (φ k)) ≤ C' * R ^ (2 * D') := hF_le_on_box (yn (φ k)) (hyn_K (φ k)).2
      have hpen : 0 ≤ ε * penInit (yn (φ k)) :=
        mul_nonneg hε_pos.le (hpenInit_nonneg (yn (φ k)))
      have hΦn_ge := hyn_ge (φ k)
      have hΦ₀_pos_x₀ := hΦ₀_pos x₀ hx₀
      dsimp [Φn, Φ₀] at hΦn_ge
      linarith
    refine ⟨y, hy_U, hqy_zero, fun i ↦ ?_⟩
    have hlhs : Filter.Tendsto (fun k : ℕ ↦ (yn (φ k) i.castSucc) ^ (2 * D' + 1))
        Filter.atTop (nhds ((y i.castSucc) ^ (2 * D' + 1))) :=
      ((continuous_apply i.castSucc).pow (2 * D' + 1) |>.tendsto y).comp hφ_tendsto
    have hrhs : Filter.Tendsto (fun k : ℕ ↦ ε⁻¹ * H i (yn (φ k)))
        Filter.atTop (nhds (ε⁻¹ * H i y)) :=
      (continuous_const.mul (hH_cont i) |>.tendsto y).comp hφ_tendsto
    have hfun_eq : (fun k : ℕ ↦ (yn (φ k) i.castSucc) ^ (2 * D' + 1)) =
        fun k : ℕ ↦ ε⁻¹ * H i (yn (φ k)) := by
      ext k; exact hyn_pow (φ k) i
    rw [hfun_eq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  choose yf hyf_U hyf_q hyf_pow using hcrit
  let Y : Finset (Fin (s + 1) → ℝ) := Finset.univ.image yf
  have hyf_inj : Function.Injective yf := by
    intro a b hab
    refine Subtype.ext (hU_disj a.1 a.2 b.1 b.2 (yf a) (hyf_U a) ?_)
    rw [hab]
    exact hyf_U b
  have hcard_eq : #Y = #X := by
    rw [Finset.card_image_of_injective _ hyf_inj, Finset.card_univ, Fintype.card_coe]
  have hY_pow : ∀ i : Fin s, (fun y : Y ↦ (y.1 i.castSucc) ^ (2 * D' + 1)) ∈ lowDegSpan Y (2 * D') := by
    intro i
    have hfun_eq : (fun y : Y ↦ (y.1 i.castSucc) ^ (2 * D' + 1)) =
        ε⁻¹ • (fun y : Y ↦ H i y.1) := by
      ext ⟨y, hy⟩
      rcases Finset.mem_image.mp hy with ⟨x₀, _, rfl⟩
      simp [hyf_pow x₀ i]
    rw [hfun_eq]
    exact Submodule.smul_mem _ ε⁻¹ (polySpan_restrict_mem_lowDegSpan Y (hH_mem i))
  have hY_last : (fun y : Y ↦ (y.1 (Fin.last s)) ^ d₀) ∈ lowDegSpanLastLt Y d₀ d₀ := by
    have hfun_eq : (fun y : Y ↦ (y.1 (Fin.last s)) ^ d₀) = (fun y : Y ↦ r y.1) := by
      ext ⟨y, hy⟩
      rcases Finset.mem_image.mp hy with ⟨x₀, _, rfl⟩
      have h0 := hyf_q x₀
      dsimp [q] at h0
      linarith
    rw [hfun_eq]
    exact polySpanLastLt_restrict_mem_lowDegSpanLastLt Y hr
  rw [← hcard_eq]
  exact card_le_mul_pow_of_pow_mem_lowDegSpan Y hY_pow hY_last

lemma polySpanLastLt_zero (s k : ℕ) : polySpanLastLt s k 0 = ⊥ := by
  rw [polySpanLastLt, Submodule.span_eq_bot]
  rintro f ⟨α, _, hlt, rfl⟩
  omega

open Classical in
/-- **Monic Zero-Locus Sign-Cell Bound (including singular points)**: If
`q x = (x (Fin.last s)) ^ d₀ - r x` with `r ∈ polySpanLastLt s d₀ d₀`, and `X` is a finite set
of points on `{q x = 0}` with pairwise distinct strict sign patterns on `h c` (`c ∈ S`), then
`#X ≤ d₀ ^ 2 * (2 * (D + 2 * d₀) + 1) ^ s`. -/
theorem card_sign_cells_on_monic_zero_le {ι : Type*} {s D d₀ : ℕ}
    (S : Finset ι) (d : ι → ℕ) (h : ι → (Fin (s + 1) → ℝ) → ℝ)
    (hh : ∀ c ∈ S, h c ∈ polySpan (s + 1) (d c)) (hD : ∑ c ∈ S, d c ≤ D)
    {r : (Fin (s + 1) → ℝ) → ℝ} (hr : r ∈ polySpanLastLt s d₀ d₀)
    (X : Finset (Fin (s + 1) → ℝ))
    (hq_zero : ∀ x ∈ X, (x (Fin.last s)) ^ d₀ - r x = 0)
    (hnz : ∀ x ∈ X, ∀ c ∈ S, h c x ≠ 0)
    (hsep : ∀ x₁ ∈ X, ∀ x₂ ∈ X, (∀ c ∈ S, (0 < h c x₁ ↔ 0 < h c x₂)) → x₁ = x₂) :
    #X ≤ d₀ ^ 2 * (2 * (D + 2 * d₀) + 1) ^ s := by
  induction d₀ generalizing r X with
  | zero =>
    have hr0 : r = 0 := by
      rwa [polySpanLastLt_zero, Submodule.mem_bot] at hr
    have hX_empty : X = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
      have h0 := hq_zero x hx
      simp [hr0] at h0
    simp [hX_empty]
  | succ d₀ ih =>
    obtain ⟨dr, hdr_mem, hdr_deriv⟩ := polySpanLastLt_hasDerivAt_last hr
    let dqs : (Fin (s + 1) → ℝ) → ℝ :=
      fun x ↦ ((d₀ + 1 : ℕ) : ℝ) * (x (Fin.last s)) ^ d₀ - dr x
    let X_reg := X.filter (fun x ↦ dqs x ≠ 0)
    let X_sing := X.filter (fun x ↦ ¬ dqs x ≠ 0)
    have hcard_split : #X = #X_reg + #X_sing :=
      (Finset.card_filter_add_card_filter_not (fun x ↦ dqs x ≠ 0)).symm
    have hreg_le : #X_reg ≤ (d₀ + 1) * (2 * (D + 2 * (d₀ + 1)) + 1) ^ s :=
      card_sign_cells_on_monic_zero_regular_le (Nat.succ_pos d₀) S d h hh hD hr hdr_mem hdr_deriv
        X_reg (fun x hx ↦ hq_zero x (Finset.mem_of_mem_filter x hx))
        (fun x hx ↦ (Finset.mem_filter.mp hx).2)
        (fun x hx ↦ hnz x (Finset.mem_of_mem_filter x hx))
        (fun x₁ hx₁ x₂ hx₂ ↦ hsep x₁ (Finset.mem_of_mem_filter x₁ hx₁)
          x₂ (Finset.mem_of_mem_filter x₂ hx₂))
    let r' : (Fin (s + 1) → ℝ) → ℝ := (((d₀ + 1 : ℕ) : ℝ)⁻¹) • dr
    have hr'_mem : r' ∈ polySpanLastLt s d₀ d₀ :=
      Submodule.smul_mem _ _ hdr_mem
    have hsing_zero : ∀ x ∈ X_sing, (x (Fin.last s)) ^ d₀ - r' x = 0 := by
      intro x hx
      have h0 : dqs x = 0 := not_not.mp (Finset.mem_filter.mp hx).2
      dsimp [dqs] at h0
      have hpos : (0 : ℝ) < ((d₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d₀)
      have heq : (x (Fin.last s)) ^ d₀ = (((d₀ + 1 : ℕ) : ℝ)⁻¹) * dr x := by
        refine (eq_inv_mul_iff_mul_eq₀ hpos.ne').mpr ?_
        linarith
      dsimp [r']
      linarith
    have hsing_le : #X_sing ≤ d₀ ^ 2 * (2 * (D + 2 * d₀) + 1) ^ s :=
      ih hr'_mem X_sing hsing_zero
        (fun x hx ↦ hnz x (Finset.mem_of_mem_filter x hx))
        (fun x₁ hx₁ x₂ hx₂ ↦ hsep x₁ (Finset.mem_of_mem_filter x₁ hx₁)
          x₂ (Finset.mem_of_mem_filter x₂ hx₂))
    have hpow_mono : (2 * (D + 2 * d₀) + 1) ^ s ≤ (2 * (D + 2 * (d₀ + 1)) + 1) ^ s :=
      Nat.pow_le_pow_left (by omega) s
    have hsing_le' : #X_sing ≤ d₀ ^ 2 * (2 * (D + 2 * (d₀ + 1)) + 1) ^ s :=
      hsing_le.trans (Nat.mul_le_mul_left (d₀ ^ 2) hpow_mono)
    have hcoeff : (d₀ + 1) + d₀ ^ 2 ≤ (d₀ + 1) ^ 2 := by nlinarith
    calc #X = #X_reg + #X_sing := hcard_split
      _ ≤ (d₀ + 1) * (2 * (D + 2 * (d₀ + 1)) + 1) ^ s +
          d₀ ^ 2 * (2 * (D + 2 * (d₀ + 1)) + 1) ^ s := Nat.add_le_add hreg_le hsing_le'
      _ = ((d₀ + 1) + d₀ ^ 2) * (2 * (D + 2 * (d₀ + 1)) + 1) ^ s := (Nat.add_mul _ _ _).symm
      _ ≤ (d₀ + 1) ^ 2 * (2 * (D + 2 * (d₀ + 1)) + 1) ^ s :=
        Nat.mul_le_mul_right _ hcoeff

lemma polySpanLastLt_mono {s k₁ k₂ d₁ d₂ : ℕ} (hk : k₁ ≤ k₂) (hd : d₁ ≤ d₂) :
    polySpanLastLt s k₁ d₁ ≤ polySpanLastLt s k₂ d₂ := by
  refine Submodule.span_mono ?_
  rintro f ⟨α, hdeg, hlt, rfl⟩
  exact ⟨α, hdeg.trans hk, hlt.trans_le hd, rfl⟩

lemma spaceMonom_add {A : ℕ} (α β : Fin A → ℕ) :
    spaceMonom (α + β) = spaceMonom α * spaceMonom β := by
  ext x
  simp only [spaceMonom, Pi.add_apply, pow_add, Pi.mul_apply, Finset.prod_mul_distrib]

lemma spaceMonom_add_single {A : ℕ} (α : Fin A → ℕ) (j₀ : Fin A) (x : Fin A → ℝ) :
    spaceMonom (α + Pi.single j₀ 1) x = x j₀ * spaceMonom α x := by
  have h1 : spaceMonom (Pi.single j₀ 1) x = x j₀ := by
    simp only [spaceMonom]
    rw [Finset.prod_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have h2 := congr_fun (spaceMonom_add α (Pi.single j₀ 1)) x
  simp only [Pi.mul_apply, h1] at h2
  linarith

lemma polySpanLastLt_mul_castSucc {s k d₀ : ℕ} (i : Fin s) {f : (Fin (s + 1) → ℝ) → ℝ}
    (hf : f ∈ polySpanLastLt s k d₀) :
    (fun x ↦ x i.castSucc * f x) ∈ polySpanLastLt s (k + 1) d₀ := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨α, hdeg, hlt, rfl⟩
    let β : Fin (s + 1) → ℕ := α + Pi.single i.castSucc 1
    have heq : (fun x : Fin (s + 1) → ℝ ↦ x i.castSucc * spaceMonom α x) = spaceMonom β := by
      ext x
      exact (spaceMonom_add_single α i.castSucc x).symm
    rw [heq]
    refine Submodule.subset_span ⟨β, ?_, ?_, rfl⟩
    · simp only [β, Pi.add_apply, Finset.sum_add_distrib]
      have hsingle : ∑ j : Fin (s + 1), Pi.single i.castSucc 1 j = 1 := by
        rw [Finset.sum_eq_single i.castSucc]
        · simp
        · intro j _ hj; simp [hj]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      omega
    · simp only [β, Pi.add_apply, Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, add_zero]
      exact hlt
  | zero =>
    have heq : (fun x : Fin (s + 1) → ℝ ↦ x i.castSucc * (0 : (Fin (s + 1) → ℝ) → ℝ) x) = 0 := by
      ext x; simp
    rw [heq]
    exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have heq : (fun x : Fin (s + 1) → ℝ ↦ x i.castSucc * (g₁ + g₂) x) =
        (fun x ↦ x i.castSucc * g₁ x) + (fun x ↦ x i.castSucc * g₂ x) := by
      ext x; simp [mul_add]
    rw [heq]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih =>
    have heq : (fun x : Fin (s + 1) → ℝ ↦ x i.castSucc * (c • g) x) =
        c • (fun x ↦ x i.castSucc * g x) := by
      ext x; simp [mul_left_comm]
    rw [heq]
    exact Submodule.smul_mem _ c ih

lemma polySpanLastLt_mul_last {s k d₀ : ℕ} {f : (Fin (s + 1) → ℝ) → ℝ}
    (hf : f ∈ polySpanLastLt s k d₀) :
    (fun x ↦ x (Fin.last s) * f x) ∈ polySpanLastLt s (k + 1) (d₀ + 1) := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨α, hdeg, hlt, rfl⟩
    let β : Fin (s + 1) → ℕ := α + Pi.single (Fin.last s) 1
    have heq : (fun x : Fin (s + 1) → ℝ ↦ x (Fin.last s) * spaceMonom α x) = spaceMonom β := by
      ext x
      exact (spaceMonom_add_single α (Fin.last s) x).symm
    rw [heq]
    refine Submodule.subset_span ⟨β, ?_, ?_, rfl⟩
    · simp only [β, Pi.add_apply, Finset.sum_add_distrib]
      have hsingle : ∑ j : Fin (s + 1), Pi.single (Fin.last s) 1 j = 1 := by
        rw [Finset.sum_eq_single (Fin.last s)]
        · simp
        · intro j _ hj; simp [hj]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      omega
    · simp only [β, Pi.add_apply, Pi.single_eq_same]
      omega
  | zero =>
    have heq : (fun x : Fin (s + 1) → ℝ ↦ x (Fin.last s) * (0 : (Fin (s + 1) → ℝ) → ℝ) x) = 0 := by
      ext x; simp
    rw [heq]
    exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have heq : (fun x : Fin (s + 1) → ℝ ↦ x (Fin.last s) * (g₁ + g₂) x) =
        (fun x ↦ x (Fin.last s) * g₁ x) + (fun x ↦ x (Fin.last s) * g₂ x) := by
      ext x; simp [mul_add]
    rw [heq]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih =>
    have heq : (fun x : Fin (s + 1) → ℝ ↦ x (Fin.last s) * (c • g) x) =
        c • (fun x ↦ x (Fin.last s) * g x) := by
      ext x; simp [mul_left_comm]
    rw [heq]
    exact Submodule.smul_mem _ c ih

/-- Linear shear on `ℝ^(s + 1)` adding `v i * x (Fin.last s)` to `x i.castSucc`. -/
def shear {s : ℕ} (v : Fin s → ℝ) (x : Fin (s + 1) → ℝ) : Fin (s + 1) → ℝ :=
  Fin.lastCases (x (Fin.last s)) (fun i ↦ x i.castSucc + v i * x (Fin.last s))

@[simp]
lemma shear_last {s : ℕ} (v : Fin s → ℝ) (x : Fin (s + 1) → ℝ) :
    shear v x (Fin.last s) = x (Fin.last s) := by
  simp [shear]

@[simp]
lemma shear_castSucc {s : ℕ} (v : Fin s → ℝ) (x : Fin (s + 1) → ℝ) (i : Fin s) :
    shear v x i.castSucc = x i.castSucc + v i * x (Fin.last s) := by
  simp [shear]

lemma shear_neg_shear {s : ℕ} (v : Fin s → ℝ) (x : Fin (s + 1) → ℝ) :
    shear (-v) (shear v x) = x := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp
  · simp

lemma shear_shear_neg {s : ℕ} (v : Fin s → ℝ) (x : Fin (s + 1) → ℝ) :
    shear v (shear (-v) x) = x := by
  ext j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp
  · simp

lemma shear_injective {s : ℕ} (v : Fin s → ℝ) : Function.Injective (shear v) :=
  Function.LeftInverse.injective (shear_neg_shear v)

lemma spaceMonom_comp_shear_sub_mem_polySpanLastLt_aux {s : ℕ} (v : Fin s → ℝ) :
    ∀ (m : ℕ) (α : Fin (s + 1) → ℕ), ∑ i : Fin s, α i.castSucc = m →
      (fun x : Fin (s + 1) → ℝ ↦
        spaceMonom α (shear v x) -
          spaceMonom α (Fin.lastCases 1 v) * (x (Fin.last s)) ^ (∑ j, α j)) ∈
        polySpanLastLt s (∑ j, α j) (∑ j, α j)
  | 0, α, hm => by
    have hcast0 : ∀ i : Fin s, α i.castSucc = 0 := fun i ↦
      Finset.sum_eq_zero_iff.mp hm i (Finset.mem_univ i)
    have hsum : ∑ j : Fin (s + 1), α j = α (Fin.last s) := by
      rw [Fin.sum_univ_castSucc, hm, zero_add]
    have hmonom : ∀ y : Fin (s + 1) → ℝ, spaceMonom α y = (y (Fin.last s)) ^ (α (Fin.last s)) := by
      intro y
      simp only [spaceMonom, Fin.prod_univ_castSucc]
      have hprod1 : ∏ i : Fin s, y i.castSucc ^ α i.castSucc = 1 :=
        Finset.prod_eq_one fun i _ ↦ by rw [hcast0 i, pow_zero]
      rw [hprod1, one_mul]
    have hzero : (fun x : Fin (s + 1) → ℝ ↦
        spaceMonom α (shear v x) -
          spaceMonom α (Fin.lastCases 1 v) * (x (Fin.last s)) ^ (∑ j, α j)) = 0 := by
      ext x
      rw [hmonom, hmonom, hsum]
      simp
    rw [hzero]
    exact Submodule.zero_mem _
  | m + 1, α, hm => by
    have hne : ∑ i : Fin s, α i.castSucc ≠ 0 := by omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    let β : Fin (s + 1) → ℕ := Function.update α i₀.castSucc (α i₀.castSucc - 1)
    have hα_eq : α = β + Pi.single i₀.castSucc 1 := by
      ext j
      by_cases hj : j = i₀.castSucc
      · subst hj
        simp only [β, Pi.add_apply, Function.update_self, Pi.single_eq_same]
        omega
      · simp [β, hj]
    let dβ : ℕ := ∑ j : Fin (s + 1), β j
    have hsum_α : ∑ j : Fin (s + 1), α j = dβ + 1 := by
      rw [hα_eq]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      have hsingle : ∑ j : Fin (s + 1), Pi.single i₀.castSucc 1 j = 1 := by
        rw [Finset.sum_eq_single i₀.castSucc]
        · simp
        · intro j _ hj; simp [hj]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsingle]
    have hβ_init : ∑ i : Fin s, β i.castSucc = m := by
      have h1 : ∑ j : Fin (s + 1), α j = (∑ i : Fin s, α i.castSucc) + α (Fin.last s) :=
        Fin.sum_univ_castSucc α
      have h2 : dβ = (∑ i : Fin s, β i.castSucc) + β (Fin.last s) :=
        Fin.sum_univ_castSucc β
      have h3 : β (Fin.last s) = α (Fin.last s) :=
        Function.update_of_ne (Fin.castSucc_ne_last i₀).symm _ _
      omega
    have hmonom_α : ∀ y : Fin (s + 1) → ℝ,
        spaceMonom α y = y i₀.castSucc * spaceMonom β y := by
      intro y
      rw [hα_eq]
      exact spaceMonom_add_single β i₀.castSucc y
    have ih := spaceMonom_comp_shear_sub_mem_polySpanLastLt_aux v m β hβ_init
    change (fun x : Fin (s + 1) → ℝ ↦
      spaceMonom β (shear v x) -
        spaceMonom β (Fin.lastCases 1 v) * (x (Fin.last s)) ^ dβ) ∈
      polySpanLastLt s dβ dβ at ih
    let fβ : (Fin (s + 1) → ℝ) → ℝ := fun x ↦
      spaceMonom β (shear v x) - spaceMonom β (Fin.lastCases 1 v) * (x (Fin.last s)) ^ dβ
    have hpow_last : (fun x : Fin (s + 1) → ℝ ↦ (x (Fin.last s)) ^ dβ) ∈
        polySpanLastLt s dβ (dβ + 1) := by
      have heq : (fun x : Fin (s + 1) → ℝ ↦ (x (Fin.last s)) ^ dβ) =
          spaceMonom (Pi.single (Fin.last s) dβ) := by
        ext x
        simp only [spaceMonom]
        rw [Finset.prod_eq_single (Fin.last s)]
        · simp
        · intro j _ hj; simp [hj]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [heq]
      refine Submodule.subset_span ⟨Pi.single (Fin.last s) dβ, ?_, ?_, rfl⟩
      · rw [Finset.sum_eq_single (Fin.last s)]
        · simp
        · intro j _ hj; simp [hj]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · simp
    have hgβ : (fun x : Fin (s + 1) → ℝ ↦ spaceMonom β (shear v x)) ∈
        polySpanLastLt s dβ (dβ + 1) := by
      have heq : (fun x : Fin (s + 1) → ℝ ↦ spaceMonom β (shear v x)) =
          fβ + spaceMonom β (Fin.lastCases 1 v) • (fun x ↦ (x (Fin.last s)) ^ dβ) := by
        ext x; simp [fβ]
      rw [heq]
      exact Submodule.add_mem _ (polySpanLastLt_mono le_rfl (Nat.le_succ dβ) ih)
        (Submodule.smul_mem _ _ hpow_last)
    have hterm1 := polySpanLastLt_mul_castSucc i₀ hgβ
    have hterm2 := Submodule.smul_mem _ (v i₀) (polySpanLastLt_mul_last ih)
    rw [hsum_α]
    have hfun : (fun x : Fin (s + 1) → ℝ ↦
        spaceMonom α (shear v x) -
          spaceMonom α (Fin.lastCases 1 v) * (x (Fin.last s)) ^ (dβ + 1)) =
        (fun x ↦ x i₀.castSucc * spaceMonom β (shear v x)) +
          v i₀ • (fun x ↦ x (Fin.last s) * fβ x) := by
      ext x
      simp only [hmonom_α, shear_castSucc, Fin.lastCases_castSucc, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, fβ, pow_succ']
      ring
    rw [hfun]
    exact Submodule.add_mem _ hterm1 hterm2

lemma spaceMonom_comp_shear_sub_mem_polySpanLastLt {s : ℕ} (v : Fin s → ℝ) (α : Fin (s + 1) → ℕ) :
    (fun x : Fin (s + 1) → ℝ ↦
      spaceMonom α (shear v x) -
        spaceMonom α (Fin.lastCases 1 v) * (x (Fin.last s)) ^ (∑ j, α j)) ∈
      polySpanLastLt s (∑ j, α j) (∑ j, α j) :=
  spaceMonom_comp_shear_sub_mem_polySpanLastLt_aux v (∑ i : Fin s, α i.castSucc) α rfl

/-- Homogeneous polynomials of degree `d` on `ℝ^A`, spanned by `spaceMonom α` with `∑ j, α j = d`. -/
def homogPolySpan (A d : ℕ) : Submodule ℝ ((Fin A → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ α : Fin A → ℕ, (∑ j, α j = d) ∧ f = spaceMonom α}

lemma homogPolySpan_le_polySpan (A d : ℕ) :
    homogPolySpan A d ≤ polySpan A d := by
  refine Submodule.span_mono ?_
  rintro f ⟨α, rfl, rfl⟩
  exact ⟨α, le_rfl, rfl⟩

lemma homogPolySpan_smul_arg {A d : ℕ} {f : (Fin A → ℝ) → ℝ} (hf : f ∈ homogPolySpan A d)
    (c : ℝ) (x : Fin A → ℝ) :
    f (c • x) = c ^ d * f x := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨α, rfl, rfl⟩
    simp only [spaceMonom, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
  | zero => simp
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, ih₁, ih₂, mul_add]
  | smul a g _ ih =>
    simp only [Pi.smul_apply, smul_eq_mul, ih]
    ring

lemma homogPolySpan_comp_shear_sub_mem_polySpanLastLt {s d : ℕ} (v : Fin s → ℝ)
    {f : (Fin (s + 1) → ℝ) → ℝ} (hf : f ∈ homogPolySpan (s + 1) d) :
    (fun x : Fin (s + 1) → ℝ ↦
      f (shear v x) - f (Fin.lastCases 1 v) * (x (Fin.last s)) ^ d) ∈
      polySpanLastLt s d d := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨α, rfl, rfl⟩
    exact spaceMonom_comp_shear_sub_mem_polySpanLastLt v α
  | zero =>
    have h0 : (fun x : Fin (s + 1) → ℝ ↦
        (0 : (Fin (s + 1) → ℝ) → ℝ) (shear v x) -
          (0 : (Fin (s + 1) → ℝ) → ℝ) (Fin.lastCases 1 v) * (x (Fin.last s)) ^ d) = 0 := by
      ext x; simp
    rw [h0]
    exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    have hfun : (fun x : Fin (s + 1) → ℝ ↦
        (g₁ + g₂) (shear v x) - (g₁ + g₂) (Fin.lastCases 1 v) * (x (Fin.last s)) ^ d) =
        (fun x ↦ g₁ (shear v x) - g₁ (Fin.lastCases 1 v) * (x (Fin.last s)) ^ d) +
        (fun x ↦ g₂ (shear v x) - g₂ (Fin.lastCases 1 v) * (x (Fin.last s)) ^ d) := by
      ext x; simp; ring
    rw [hfun]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih =>
    have hfun : (fun x : Fin (s + 1) → ℝ ↦
        (c • g) (shear v x) - (c • g) (Fin.lastCases 1 v) * (x (Fin.last s)) ^ d) =
        c • (fun x ↦ g (shear v x) - g (Fin.lastCases 1 v) * (x (Fin.last s)) ^ d) := by
      ext x; simp; ring
    rw [hfun]
    exact Submodule.smul_mem _ c ih

lemma homogPolySpan_comp_shear_mem_polySpanLastLt_of_lt {s d d₀ : ℕ} (hd : d < d₀) (v : Fin s → ℝ)
    {f : (Fin (s + 1) → ℝ) → ℝ} (hf : f ∈ homogPolySpan (s + 1) d) :
    (fun x : Fin (s + 1) → ℝ ↦ f (shear v x)) ∈ polySpanLastLt s d₀ d₀ := by
  have hsub := polySpanLastLt_mono hd.le hd.le
    (homogPolySpan_comp_shear_sub_mem_polySpanLastLt v hf)
  have hpow : (fun x : Fin (s + 1) → ℝ ↦ (x (Fin.last s)) ^ d) ∈ polySpanLastLt s d₀ d₀ := by
    have heq : (fun x : Fin (s + 1) → ℝ ↦ (x (Fin.last s)) ^ d) =
        spaceMonom (Pi.single (Fin.last s) d) := by
      ext x
      simp only [spaceMonom]
      rw [Finset.prod_eq_single (Fin.last s)]
      · simp
      · intro j _ hj; simp [hj]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    rw [heq]
    refine Submodule.subset_span ⟨Pi.single (Fin.last s) d, ?_, ?_, rfl⟩
    · rw [Finset.sum_eq_single (Fin.last s)]
      · simp [hd.le]
      · intro j _ hj; simp [hj]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · simp [hd]
  have hfun : (fun x : Fin (s + 1) → ℝ ↦ f (shear v x)) =
      (fun x ↦ f (shear v x) - f (Fin.lastCases 1 v) * (x (Fin.last s)) ^ d) +
      f (Fin.lastCases 1 v) • (fun x ↦ (x (Fin.last s)) ^ d) := by
    ext x; simp
  rw [hfun]
  exact Submodule.add_mem _ hsub (Submodule.smul_mem _ _ hpow)

lemma polySpan_comp_shear {s D : ℕ} (v : Fin s → ℝ) {q : (Fin (s + 1) → ℝ) → ℝ}
    (hq : q ∈ polySpan (s + 1) D) :
    (fun x ↦ q (shear v x)) ∈ polySpan (s + 1) D := by
  induction hq using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨α, hdeg, rfl⟩
    let d := ∑ j, α j
    have hsub : (fun x : Fin (s + 1) → ℝ ↦
        spaceMonom α (shear v x) - spaceMonom α (Fin.lastCases 1 v) * (x (Fin.last s)) ^ d) ∈
        polySpan (s + 1) D :=
      polySpan_mono hdeg (polySpanLastLt_le_polySpan s d d
        (spaceMonom_comp_shear_sub_mem_polySpanLastLt v α))
    have hpow : (fun x : Fin (s + 1) → ℝ ↦ (x (Fin.last s)) ^ d) ∈ polySpan (s + 1) D := by
      have heq : (fun x : Fin (s + 1) → ℝ ↦ (x (Fin.last s)) ^ d) =
          spaceMonom (Pi.single (Fin.last s) d) := by
        ext x
        simp only [spaceMonom]
        rw [Finset.prod_eq_single (Fin.last s)]
        · simp
        · intro j _ hj; simp [hj]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [heq]
      refine Submodule.subset_span ⟨Pi.single (Fin.last s) d, ?_, rfl⟩
      rw [Finset.sum_eq_single (Fin.last s)]
      · simp; exact hdeg
      · intro j _ hj; simp [hj]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hfun : (fun x : Fin (s + 1) → ℝ ↦ spaceMonom α (shear v x)) =
        (fun x ↦ spaceMonom α (shear v x) - spaceMonom α (Fin.lastCases 1 v) * (x (Fin.last s)) ^ d) +
        spaceMonom α (Fin.lastCases 1 v) • (fun x ↦ (x (Fin.last s)) ^ d) := by
      ext x; simp
    rw [hfun]
    exact Submodule.add_mem _ hsub (Submodule.smul_mem _ _ hpow)
  | zero =>
    have h0 : (fun x : Fin (s + 1) → ℝ ↦ (0 : (Fin (s + 1) → ℝ) → ℝ) (shear v x)) = 0 := rfl
    rw [h0]; exact Submodule.zero_mem _
  | add g₁ g₂ _ _ ih₁ ih₂ =>
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c g _ ih =>
    exact Submodule.smul_mem _ c ih

lemma polySpan_eq_sum_homog {A D : ℕ} {q : (Fin A → ℝ) → ℝ} (hq : q ∈ polySpan A D) :
    ∃ g : ℕ → (Fin A → ℝ) → ℝ,
      (∀ d, g d ∈ homogPolySpan A d) ∧
      q = ∑ d ∈ Finset.range (D + 1), g d := by
  induction hq using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨α, hdeg, rfl⟩
    let d₀ := ∑ j, α j
    refine ⟨fun d ↦ if d = d₀ then spaceMonom α else 0, ?_, ?_⟩
    · intro d
      dsimp only
      split_ifs with h
      · subst h; exact Submodule.subset_span ⟨α, rfl, rfl⟩
      · exact Submodule.zero_mem _
    · rw [Finset.sum_eq_single d₀]
      · simp
      · intro d _ hd; simp [hd]
      · intro h'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hdeg)) h'
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ Submodule.zero_mem _, ?_⟩
    simp
  | add q₁ q₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨g₁, hg₁, rfl⟩
    rcases ih₂ with ⟨g₂, hg₂, rfl⟩
    refine ⟨fun d ↦ g₁ d + g₂ d, fun d ↦ Submodule.add_mem _ (hg₁ d) (hg₂ d), ?_⟩
    rw [Finset.sum_add_distrib]
  | smul c q₁ _ ih =>
    rcases ih with ⟨g₁, hg₁, rfl⟩
    refine ⟨fun d ↦ c • g₁ d, fun d ↦ Submodule.smul_mem _ c (hg₁ d), ?_⟩
    rw [Finset.smul_sum]

open Classical in
lemma exists_shear_monic {s D₀ : ℕ} {q : (Fin (s + 1) → ℝ) → ℝ}
    (hq : q ∈ polySpan (s + 1) D₀) (hq_nz : ∃ z₀ : Fin (s + 1) → ℝ, q z₀ ≠ 0) :
    ∃ (d₀ : ℕ) (v : Fin s → ℝ) (c₀ : ℝ) (r : (Fin (s + 1) → ℝ) → ℝ),
      d₀ ≤ D₀ ∧ c₀ ≠ 0 ∧ r ∈ polySpanLastLt s d₀ d₀ ∧
      ∀ x : Fin (s + 1) → ℝ, (x (Fin.last s)) ^ d₀ - r x = c₀⁻¹ * q (shear v x) := by
  obtain ⟨g, hg_mem, hq_sum⟩ := polySpan_eq_sum_homog hq
  rcases hq_nz with ⟨z₀, hz₀⟩
  let Sdeg := (Finset.range (D₀ + 1)).filter (fun d ↦ ∃ w : Fin (s + 1) → ℝ, g d w ≠ 0)
  have hSdeg_ne : Sdeg.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have h0 : q z₀ = 0 := by
      rw [hq_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      by_contra hdz
      have hd_mem : d ∈ Sdeg := Finset.mem_filter.mpr ⟨hd, z₀, hdz⟩
      rw [h_empty] at hd_mem
      exact Finset.notMem_empty d hd_mem
    exact hz₀ h0
  let d₀ := Sdeg.max' hSdeg_ne
  have hd₀_mem : d₀ ∈ Sdeg := Finset.max'_mem Sdeg hSdeg_ne
  have hd₀_le : d₀ ≤ D₀ :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_filter d₀ hd₀_mem))
  obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hd₀_mem).2
  have hq_eq_le : ∀ x : Fin (s + 1) → ℝ, q x = g d₀ x + ∑ d ∈ Finset.range d₀, g d x := by
    intro x
    rw [hq_sum, Finset.sum_apply]
    have hsplit : Finset.range (D₀ + 1) =
        Finset.range (d₀ + 1) ∪ Finset.Ico (d₀ + 1) (D₀ + 1) := by
      ext d
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (d₀ + 1)) (Finset.Ico (d₀ + 1) (D₀ + 1)) := by
      rw [Finset.disjoint_left]
      intro d hd₁ hd₂
      simp only [Finset.mem_range, Finset.mem_Ico] at hd₁ hd₂
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhigh0 : ∑ d ∈ Finset.Ico (d₀ + 1) (D₀ + 1), g d x = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      simp only [Finset.mem_Ico] at hd
      by_contra hdx
      have hd_in : d ∈ Sdeg :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd.2, x, hdx⟩
      have hd_le : d ≤ d₀ := Finset.le_max' Sdeg d hd_in
      omega
    rw [hhigh0, add_zero, Finset.sum_range_succ, add_comm]
  have hgd₀_cont : Continuous (g d₀) :=
    polySpan_continuous (homogPolySpan_le_polySpan (s + 1) d₀ (hg_mem d₀))
  have hex_w' : ∃ w' : Fin (s + 1) → ℝ, w' (Fin.last s) ≠ 0 ∧ g d₀ w' ≠ 0 := by
    by_cases hws : w (Fin.last s) ≠ 0
    · exact ⟨w, hws, hw⟩
    · rw [not_ne_iff] at hws
      let φ : ℝ → Fin (s + 1) → ℝ := fun t ↦ Function.update w (Fin.last s) t
      have hφ_cont : Continuous φ := by
        refine continuous_pi fun j ↦ ?_
        by_cases hj : j = Fin.last s
        · subst hj; simpa [φ] using continuous_id'
        · simpa [φ, hj] using continuous_const
      have hcomp_cont : Continuous (g d₀ ∘ φ) := hgd₀_cont.comp hφ_cont
      have hopen : IsOpen {t : ℝ | g d₀ (φ t) ≠ 0} :=
        isOpen_ne.preimage hcomp_cont
      have h0_mem : (0 : ℝ) ∈ {t : ℝ | g d₀ (φ t) ≠ 0} := by
        have hφ0 : φ 0 = w := by
          ext j
          by_cases hj : j = Fin.last s
          · subst hj; simp [φ, hws]
          · simp [φ, hj]
        simpa [hφ0] using hw
      obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0_mem
      let t₀ := ε / 2
      have ht₀_mem : t₀ ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε_pos)]
        exact half_lt_self hε_pos
      refine ⟨φ t₀, ?_, hball ht₀_mem⟩
      simp [φ, t₀, (half_pos hε_pos).ne']
  rcases hex_w' with ⟨w', hw'_last, hw'_nz⟩
  let t₀ := w' (Fin.last s)
  let v : Fin s → ℝ := fun i ↦ t₀⁻¹ * w' i.castSucc
  have hv_eq : Fin.lastCases 1 v = t₀⁻¹ • w' := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [t₀, inv_mul_cancel₀ hw'_last]
    · simp [v]
  let c₀ := g d₀ (Fin.lastCases 1 v)
  have hc₀_nz : c₀ ≠ 0 := by
    dsimp [c₀]
    rw [hv_eq, homogPolySpan_smul_arg (hg_mem d₀)]
    exact mul_ne_zero (pow_ne_zero d₀ (inv_ne_zero hw'_last)) hw'_nz
  have hmain_sub : (fun x : Fin (s + 1) → ℝ ↦
      g d₀ (shear v x) - c₀ * (x (Fin.last s)) ^ d₀) ∈ polySpanLastLt s d₀ d₀ :=
    homogPolySpan_comp_shear_sub_mem_polySpanLastLt v (hg_mem d₀)
  have hlow_mem : (fun x : Fin (s + 1) → ℝ ↦ ∑ d ∈ Finset.range d₀, g d (shear v x)) ∈
      polySpanLastLt s d₀ d₀ := by
    have hfun : (fun x : Fin (s + 1) → ℝ ↦ ∑ d ∈ Finset.range d₀, g d (shear v x)) =
        ∑ d ∈ Finset.range d₀, (fun x ↦ g d (shear v x)) := by
      ext x; simp [Finset.sum_apply]
    rw [hfun]
    exact Submodule.sum_mem _ fun d hd ↦
      homogPolySpan_comp_shear_mem_polySpanLastLt_of_lt (Finset.mem_range.mp hd) v (hg_mem d)
  let r₀ : (Fin (s + 1) → ℝ) → ℝ :=
    (fun x ↦ g d₀ (shear v x) - c₀ * (x (Fin.last s)) ^ d₀) +
    (fun x ↦ ∑ d ∈ Finset.range d₀, g d (shear v x))
  have hr₀_mem : r₀ ∈ polySpanLastLt s d₀ d₀ := Submodule.add_mem _ hmain_sub hlow_mem
  let r : (Fin (s + 1) → ℝ) → ℝ := (-c₀⁻¹) • r₀
  have hr_mem : r ∈ polySpanLastLt s d₀ d₀ := Submodule.smul_mem _ (-c₀⁻¹) hr₀_mem
  refine ⟨d₀, v, c₀, r, hd₀_le, hc₀_nz, hr_mem, fun x ↦ ?_⟩
  have hqx := hq_eq_le (shear v x)
  dsimp [r, r₀]
  rw [hqx]
  have h1 : c₀⁻¹ * c₀ = 1 := inv_mul_cancel₀ hc₀_nz
  linear_combination -((x (Fin.last s)) ^ d₀) * h1

open Classical in
/-- **General Zero-Locus Sign-Cell Bound**: For any nonzero polynomial `q ∈ polySpan (s + 1) D₀`
and any finite set `X` of points on `{q x = 0}` with pairwise distinct strict sign patterns on
`h c` (`c ∈ S`), `#X ≤ D₀ ^ 2 * (2 * (D + 2 * D₀) + 1) ^ s`. -/
theorem card_sign_cells_on_zero_le {ι : Type*} {s D D₀ : ℕ}
    (S : Finset ι) (d : ι → ℕ) (h : ι → (Fin (s + 1) → ℝ) → ℝ)
    (hh : ∀ c ∈ S, h c ∈ polySpan (s + 1) (d c)) (hD : ∑ c ∈ S, d c ≤ D)
    {q : (Fin (s + 1) → ℝ) → ℝ} (hq : q ∈ polySpan (s + 1) D₀)
    (hq_nz : ∃ z₀ : Fin (s + 1) → ℝ, q z₀ ≠ 0)
    (X : Finset (Fin (s + 1) → ℝ))
    (hq_zero : ∀ x ∈ X, q x = 0)
    (hnz : ∀ x ∈ X, ∀ c ∈ S, h c x ≠ 0)
    (hsep : ∀ x₁ ∈ X, ∀ x₂ ∈ X, (∀ c ∈ S, (0 < h c x₁ ↔ 0 < h c x₂)) → x₁ = x₂) :
    #X ≤ D₀ ^ 2 * (2 * (D + 2 * D₀) + 1) ^ s := by
  obtain ⟨d₀, v, c₀, r, hd₀_le, hc₀_nz, hr_mem, hmonic⟩ := exists_shear_monic hq hq_nz
  let X' : Finset (Fin (s + 1) → ℝ) := X.image (shear (-v))
  have hcard_eq : #X' = #X := Finset.card_image_of_injective X (shear_injective (-v))
  let h' : ι → (Fin (s + 1) → ℝ) → ℝ := fun c x ↦ h c (shear v x)
  have hh' : ∀ c ∈ S, h' c ∈ polySpan (s + 1) (d c) :=
    fun c hc ↦ polySpan_comp_shear v (hh c hc)
  have hX'_zero : ∀ x' ∈ X', (x' (Fin.last s)) ^ d₀ - r x' = 0 := by
    intro x' hx'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rw [hmonic, shear_shear_neg, hq_zero x hx, mul_zero]
  have hX'_nz : ∀ x' ∈ X', ∀ c ∈ S, h' c x' ≠ 0 := by
    intro x' hx' c hc
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    dsimp [h']
    rw [shear_shear_neg]
    exact hnz x hx c hc
  have hX'_sep : ∀ x₁' ∈ X', ∀ x₂' ∈ X',
      (∀ c ∈ S, (0 < h' c x₁' ↔ 0 < h' c x₂')) → x₁' = x₂' := by
    intro x₁' hx₁' x₂' hx₂' hiff
    rcases Finset.mem_image.mp hx₁' with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hx₂' with ⟨x₂, hx₂, rfl⟩
    congr 1
    refine hsep x₁ hx₁ x₂ hx₂ fun c hc ↦ ?_
    simpa [h', shear_shear_neg] using hiff c hc
  have hbound := card_sign_cells_on_monic_zero_le S d h' hh' hD hr_mem X' hX'_zero hX'_nz hX'_sep
  rw [← hcard_eq]
  refine hbound.trans ?_
  refine Nat.mul_le_mul (Nat.pow_le_pow_left hd₀_le 2) ?_
  exact Nat.pow_le_pow_left (by omega) s

/-
## Section 3: Polymorphic Cellular Incidence Sums and Leading-Term Decomposition
-/

open Classical in
/-- The subset of flats in `F` that contain at least one point of `signCell Z coord g σ`. -/
noncomputable def cellFlatsOn {m A r : ℕ} (F : Finset (ℝ^(m + 1) × ℝ^(m + 1)))
    (Z : Finset (ℝ^m × ℝ^(m + 1))) (coord : ℝ^m × ℝ^(m + 1) → (Fin A → ℝ))
    (g : Fin r → (Fin A → ℝ) → ℝ) (σ : Fin r → Bool) :
    Finset (ℝ^(m + 1) × ℝ^(m + 1)) :=
  F.filter (fun f ↦ ((signCell Z coord g σ).filter (fun z ↦ z ∈ Flat f.1 f.2)).Nonempty)

open Classical in
/-- Every point `z ∈ signCell Z coord g σ` has the exact same flat-incidence richness in
`cellFlatsOn F Z coord g σ` as in `F`. -/
lemma card_cellFlatsOn_through_eq {m A r : ℕ} (F : Finset (ℝ^(m + 1) × ℝ^(m + 1)))
    (Z : Finset (ℝ^m × ℝ^(m + 1))) (coord : ℝ^m × ℝ^(m + 1) → (Fin A → ℝ))
    (g : Fin r → (Fin A → ℝ) → ℝ) (σ : Fin r → Bool)
    {z : ℝ^m × ℝ^(m + 1)} (hz : z ∈ signCell Z coord g σ) :
    #{f ∈ cellFlatsOn F Z coord g σ | z ∈ Flat f.1 f.2} = #{f ∈ F | z ∈ Flat f.1 f.2} := by
  congr 1
  ext f
  simp only [cellFlatsOn, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hf, _⟩, hfl⟩
    exact ⟨hf, hfl⟩
  · rintro ⟨hf, hfl⟩
    refine ⟨⟨hf, ⟨z, Finset.mem_filter.mpr ⟨hz, hfl⟩⟩⟩, hfl⟩

/-- **Abstract Cellular Incidence Sum Bound**: If for every flat `f ∈ F`, any finite subset of
projected flat points `X ⊆ (Z.filter (· ∈ Flat f.1 f.2)).image flatProjS` with pairwise distinct
strict sign patterns on `g s ∘ flatCoord f` has `#X ≤ M_flat`, then
`∑ σ, #(cellFlatsOn F Z coord g σ) ≤ M_flat * #F`. -/
theorem sum_card_cellFlatsOn_le_of_flat_bound {m A B r M_flat : ℕ}
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (Z : Finset (ℝ^m × ℝ^(m + 1)))
    (coord : ℝ^m × ℝ^(m + 1) → (Fin A → ℝ))
    (flatProjS : ℝ^m × ℝ^(m + 1) → (Fin B → ℝ))
    (flatCoord : ℝ^(m + 1) × ℝ^(m + 1) → (Fin B → ℝ) → (Fin A → ℝ))
    (hcompat : ∀ f ∈ F, ∀ z ∈ Z, z ∈ Flat f.1 f.2 → coord z = flatCoord f (flatProjS z))
    (g : Fin r → (Fin A → ℝ) → ℝ)
    (hbound : ∀ f ∈ F, ∀ X : Finset (Fin B → ℝ),
      (∀ x ∈ X, ∃ z ∈ Z, z ∈ Flat f.1 f.2 ∧ flatProjS z = x) →
      (∀ x ∈ X, ∀ s : Fin r, g s (flatCoord f x) ≠ 0) →
      (∀ x₁ ∈ X, ∀ x₂ ∈ X,
        (∀ s : Fin r, (0 < g s (flatCoord f x₁) ↔ 0 < g s (flatCoord f x₂))) → x₁ = x₂) →
      #X ≤ M_flat) :
    ∑ σ : Fin r → Bool, #(cellFlatsOn F Z coord g σ) ≤ M_flat * #F := by
  classical
  let P_inc : Finset ((Fin r → Bool) × (ℝ^(m + 1) × ℝ^(m + 1))) :=
    (Finset.univ ×ˢ F).filter (fun q ↦ q.2 ∈ cellFlatsOn F Z coord g q.1)
  have hsum1 : ∑ σ : Fin r → Bool, #(cellFlatsOn F Z coord g σ) = #P_inc := by
    have hmaps : ∀ q ∈ P_inc, q.1 ∈ (Finset.univ : Finset (Fin r → Bool)) :=
      fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have heq : cellFlatsOn F Z coord g σ = (P_inc.filter (fun q ↦ q.1 = σ)).image Prod.snd := by
      ext f
      simp only [P_inc, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · intro hf
        exact ⟨(σ, f), ⟨⟨(Finset.mem_filter.mp hf).1, hf⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨σ', f'⟩, ⟨⟨_, hf'⟩, rfl⟩, rfl⟩
        exact hf'
    rw [heq, Finset.card_image_of_injOn]
    intro q₁ hq₁ q₂ hq₂ h2
    simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
    exact Prod.ext (hq₁.2.trans hq₂.2.symm) h2
  have hsum2 : #P_inc ≤ ∑ f ∈ F, M_flat := by
    have hmaps : ∀ q ∈ P_inc, q.2 ∈ F :=
      fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    let S_f : Finset (Fin r → Bool) :=
      Finset.univ.filter (fun σ ↦ f ∈ cellFlatsOn F Z coord g σ)
    have hfiber_eq : #(P_inc.filter (fun q ↦ q.2 = f)) = #S_f := by
      have heq : S_f = (P_inc.filter (fun q ↦ q.2 = f)).image Prod.fst := by
        ext σ
        simp only [S_f, P_inc, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_product, Finset.mem_image]
        constructor
        · intro hσ
          exact ⟨(σ, f), ⟨⟨hf, hσ⟩, rfl⟩, rfl⟩
        · rintro ⟨⟨σ', f'⟩, ⟨⟨_, hσ'⟩, rfl⟩, rfl⟩
          exact hσ'
      rw [heq, Finset.card_image_of_injOn]
      intro q₁ hq₁ q₂ hq₂ h1
      simp only [Finset.mem_coe, Finset.mem_filter] at hq₁ hq₂
      exact Prod.ext h1 (hq₁.2.trans hq₂.2.symm)
    rw [hfiber_eq]
    have hchoose : ∀ σ ∈ S_f, ∃ z ∈ signCell Z coord g σ, z ∈ Flat f.1 f.2 := by
      intro σ hσ
      simp only [S_f, cellFlatsOn, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ.2 with ⟨z, hz⟩
      exact ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
    choose w hw_cell hw_flat using hchoose
    let X : Finset (Fin B → ℝ) := S_f.attach.image (fun σ ↦ flatProjS (w σ.1 σ.2))
    have hw_Z : ∀ σ : S_f, w σ.1 σ.2 ∈ Z :=
      fun σ ↦ (Finset.mem_filter.mp (hw_cell σ.1 σ.2)).1
    have hw_coord : ∀ σ : S_f, coord (w σ.1 σ.2) = flatCoord f (flatProjS (w σ.1 σ.2)) :=
      fun σ ↦ hcompat f hf (w σ.1 σ.2) (hw_Z σ) (hw_flat σ.1 σ.2)
    have hsign_of_mem : ∀ σ : S_f, ∀ s : Fin r,
        (0 < g s (flatCoord f (flatProjS (w σ.1 σ.2))) ↔ σ.1 s = true) ∧
        g s (flatCoord f (flatProjS (w σ.1 σ.2))) ≠ 0 := by
      intro σ s
      have hz := (Finset.mem_filter.mp (hw_cell σ.1 σ.2)).2 s
      rw [hw_coord σ] at hz
      cases hσs : σ.1 s
      · rw [hσs, if_neg Bool.false_ne_true] at hz
        exact ⟨⟨fun hpos ↦ absurd hpos (not_lt_of_gt hz), fun h ↦ absurd h Bool.false_ne_true⟩,
          ne_of_lt hz⟩
      · rw [hσs, if_pos rfl] at hz
        exact ⟨⟨fun _ ↦ rfl, fun _ ↦ hz⟩, ne_of_gt hz⟩
    have hinj : Set.InjOn (fun σ : S_f ↦ flatProjS (w σ.1 σ.2)) S_f.attach := by
      intro σ₁ _ σ₂ _ hproj_eq
      dsimp at hproj_eq
      ext s
      rw [Bool.eq_iff_iff, ← (hsign_of_mem σ₁ s).1, ← (hsign_of_mem σ₂ s).1, hproj_eq]
    have hcard_X : #S_f = #X := by
      rw [← Finset.card_attach, ← Finset.card_image_of_injOn hinj]
    rw [hcard_X]
    refine hbound f hf X ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨σ, _, rfl⟩
      exact ⟨w σ.1 σ.2, hw_Z σ, hw_flat σ.1 σ.2, rfl⟩
    · intro x hx s
      rcases Finset.mem_image.mp hx with ⟨σ, _, rfl⟩
      exact (hsign_of_mem σ s).2
    · intro x₁ hx₁ x₂ hx₂ hsep
      rcases Finset.mem_image.mp hx₁ with ⟨σ₁, _, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨σ₂, _, rfl⟩
      have hσ_eq : σ₁ = σ₂ := by
        ext s
        rw [Bool.eq_iff_iff, ← (hsign_of_mem σ₁ s).1, ← (hsign_of_mem σ₂ s).1]
        exact hsep s
      rw [hσ_eq]
  rw [hsum1]
  refine hsum2.trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Zero-Locus Cellular Incidence Sum Bound**: When each flat `f ∈ F` has a nonzero polynomial
`q_f ∈ polySpan (s + 1) D₀` vanishing on `flatProjS(Z ∩ Flat f.1 f.2)`, the sum of
`#(cellFlatsOn F Z coord g σ)` over all `2 ^ r` sign patterns is at most
`D₀ ^ 2 * (2 * (D + 2 * D₀) + 1) ^ s * #F`. -/
theorem sum_card_cellFlats_on_zero_le {m A s r D D₀ : ℕ}
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (Z : Finset (ℝ^m × ℝ^(m + 1)))
    (coord : ℝ^m × ℝ^(m + 1) → (Fin A → ℝ))
    (flatProjS : ℝ^m × ℝ^(m + 1) → (Fin (s + 1) → ℝ))
    (flatCoord : ℝ^(m + 1) × ℝ^(m + 1) → (Fin (s + 1) → ℝ) → (Fin A → ℝ))
    (hcompat : ∀ f ∈ F, ∀ z ∈ Z, z ∈ Flat f.1 f.2 → coord z = flatCoord f (flatProjS z))
    (hdeg1 : ∀ f ∈ F, ∀ j : Fin A, (fun u : Fin (s + 1) → ℝ ↦ flatCoord f u j) ∈ polySpan (s + 1) 1)
    (d : Fin r → ℕ) (g : Fin r → (Fin A → ℝ) → ℝ)
    (hg : ∀ c : Fin r, g c ∈ polySpan A (d c)) (hD : ∑ c : Fin r, d c ≤ D)
    (hq : ∀ f ∈ F, ∃ q ∈ polySpan (s + 1) D₀,
      (∃ u₀ : Fin (s + 1) → ℝ, q u₀ ≠ 0) ∧
      ∀ z ∈ Z, z ∈ Flat f.1 f.2 → q (flatProjS z) = 0) :
    ∑ σ : Fin r → Bool, #(cellFlatsOn F Z coord g σ) ≤
      D₀ ^ 2 * (2 * (D + 2 * D₀) + 1) ^ s * #F := by
  refine sum_card_cellFlatsOn_le_of_flat_bound F Z coord flatProjS flatCoord hcompat g ?_
  intro f hf X hX_mem hX_nz hX_sep
  rcases hq f hf with ⟨q, hq_span, hq_nz, hq_zero⟩
  let h : Fin r → (Fin (s + 1) → ℝ) → ℝ := fun c u ↦ g c (flatCoord f u)
  have hh : ∀ c ∈ (Finset.univ : Finset (Fin r)), h c ∈ polySpan (s + 1) (d c) :=
    fun c _ ↦ comp_mem_polySpan (fun j u ↦ flatCoord f u j) (hdeg1 f hf) (hg c)
  have hD_univ : ∑ c ∈ (Finset.univ : Finset (Fin r)), d c ≤ D := hD
  refine card_sign_cells_on_zero_le Finset.univ d h hh hD_univ hq_span hq_nz X ?_ ?_ ?_
  · intro x hx
    rcases hX_mem x hx with ⟨z, hzZ, hzFlat, rfl⟩
    exact hq_zero z hzZ hzFlat
  · intro x hx c _
    exact hX_nz x hx c
  · intro x₁ hx₁ x₂ hx₂ hsep
    exact hX_sep x₁ hx₁ x₂ hx₂ fun c ↦ hsep c (Finset.mem_univ c)

open Classical in
/-- **Polymorphic Heavy/Light Cellular Sum Inequality**: Given any cellular flat-incidence bound
`(∑ σ, #(cellFlatsOn F Z coord g σ) : ℝ) ≤ C_flat * #F`, splits all `2 ^ r` open sign cells into
light cells (bounded via Dual $K_{2,2}$-freeness) and heavy cells (bounded via the inductive
hypothesis and Hölder/interpolation). -/
theorem sum_signCell_le_of_cellFlatsOn_sum_le {m A r k : ℕ} {P : Finset (ℝ^(m + 1))}
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P) (hk : 1 ≤ k)
    (Z : Finset (ℝ^m × ℝ^(m + 1))) (hZ : ∀ z ∈ Z, k ≤ #{f ∈ F | z ∈ Flat f.1 f.2})
    (coord : ℝ^m × ℝ^(m + 1) → (Fin A → ℝ)) (g : Fin r → (Fin A → ℝ) → ℝ)
    (hbisect : ∀ σ : Fin r → Bool, 2 ^ r * #(signCell Z coord g σ) ≤ #Z)
    {C_flat K γ : ℝ}
    (hsum_all : (∑ σ : Fin r → Bool, (#(cellFlatsOn F Z coord g σ) : ℝ)) ≤ C_flat * (#F : ℝ))
    (hK0 : 0 ≤ K) (hγ : 1 < γ)
    (hind : ∀ σ : Fin r → Bool, k ^ 2 ≤ 2 * #(cellFlatsOn F Z coord g σ) →
      (#(signCell Z coord g σ) : ℝ) ≤ K * (#(cellFlatsOn F Z coord g σ) : ℝ) ^ γ) :
    (∑ σ : Fin r → Bool, (#(signCell Z coord g σ) : ℝ)) ≤
      2 * (C_flat * (#F : ℝ)) / (k : ℝ) +
        ((#Z : ℝ) / (2 : ℝ) ^ r) ^ (1 - 1 / γ) * K ^ (1 / γ) * (C_flat * (#F : ℝ)) := by
  let M : (Fin r → Bool) → ℝ := fun σ ↦ (#(signCell Z coord g σ) : ℝ)
  let N : (Fin r → Bool) → ℝ := fun σ ↦ (#(cellFlatsOn F Z coord g σ) : ℝ)
  let L : Finset (Fin r → Bool) :=
    Finset.univ.filter (fun σ ↦ #(signCell Z coord g σ) * k ≤ 2 * #(cellFlatsOn F Z coord g σ))
  let H : Finset (Fin r → Bool) :=
    Finset.univ.filter (fun σ ↦ ¬(#(signCell Z coord g σ) * k ≤ 2 * #(cellFlatsOn F Z coord g σ)))
  have hsplit : (∑ σ : Fin r → Bool, M σ) = (∑ σ ∈ L, M σ) + (∑ σ ∈ H, M σ) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ ↦ #(signCell Z coord g σ) * k ≤ 2 * #(cellFlatsOn F Z coord g σ)) M).symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hL_bound : (∑ σ ∈ L, M σ) ≤ 2 * (C_flat * (#F : ℝ)) / (k : ℝ) := by
    have hL_each : ∀ σ ∈ L, M σ ≤ (2 / (k : ℝ)) * N σ := by
      intro σ hσ
      have hle : M σ * (k : ℝ) ≤ 2 * N σ := by
        dsimp [M, N]
        exact_mod_cast (Finset.mem_filter.mp hσ).2
      rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
      exact hle
    have hsum_L : (∑ σ ∈ L, M σ) ≤ (2 / (k : ℝ)) * (∑ σ : Fin r → Bool, N σ) := by
      calc (∑ σ ∈ L, M σ) ≤ ∑ σ ∈ L, (2 / (k : ℝ)) * N σ := Finset.sum_le_sum hL_each
        _ = (2 / (k : ℝ)) * ∑ σ ∈ L, N σ := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 / (k : ℝ)) * ∑ σ : Fin r → Bool, N σ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_univ_sum_of_nonneg fun σ ↦ Nat.cast_nonneg _
    calc (∑ σ ∈ L, M σ)
        ≤ (2 / (k : ℝ)) * (C_flat * (#F : ℝ)) :=
          hsum_L.trans (mul_le_mul_of_nonneg_left hsum_all (by positivity))
      _ = 2 * (C_flat * (#F : ℝ)) / (k : ℝ) := by ring
  have hH_bound : (∑ σ ∈ H, M σ) ≤
      ((#Z : ℝ) / (2 : ℝ) ^ r) ^ (1 - 1 / γ) * K ^ (1 / γ) * (C_flat * (#F : ℝ)) := by
    have hM_max : ∀ σ ∈ H, M σ ≤ (#Z : ℝ) / (2 : ℝ) ^ r := by
      intro σ _
      rw [le_div_iff₀ (by positivity), mul_comm]
      dsimp [M]
      exact_mod_cast hbisect σ
    have hMN : ∀ σ ∈ H, M σ ≤ K * (N σ) ^ γ := by
      intro σ hσ
      have hnot : ¬(#(signCell Z coord g σ) * k ≤ 2 * #(cellFlatsOn F Z coord g σ)) :=
        (Finset.mem_filter.mp hσ).2
      have hFσ_sub : cellFlatsOn F Z coord g σ ⊆ P ×ˢ P :=
        (Finset.filter_subset _ F).trans hF
      have hZσ_rich : ∀ z ∈ signCell Z coord g σ,
          k ≤ #{f ∈ cellFlatsOn F Z coord g σ | z ∈ Flat f.1 f.2} := by
        intro z hz
        rw [card_cellFlatsOn_through_eq F Z coord g σ hz]
        exact hZ z (Finset.mem_filter.mp hz).1
      rcases card_rich_finset_mul_le_two_mul_or_sq_le hgen hFσ_sub (signCell Z coord g σ)
          hZσ_rich with hlight | hheavy
      · exact absurd hlight hnot
      · exact hind σ hheavy
    have hcells := sum_cells_le_of_rpow_bound H M N
      (fun σ _ ↦ Nat.cast_nonneg _) hM_max hK0 (fun σ _ ↦ Nat.cast_nonneg _) hγ hMN
    refine hcells.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ ?_
    · exact (Finset.sum_le_univ_sum_of_nonneg fun σ ↦ Nat.cast_nonneg _).trans hsum_all
    · refine mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hK0 _)
  rw [hsplit]
  exact add_le_add hL_bound hH_bound

/-
## Section 4: Leading-Term Decomposition, Nonzero Product, and Euclidean Pseudo-Division
-/

lemma polySpan_zero_apply_eq {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : f ∈ polySpan n 0)
    (x y : Fin n → ℝ) : f x = f y := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, hα, rfl⟩
    have hα0 : ∀ j, α j = 0 := fun j ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hα)
    simp [spaceMonom, hα0]
  · rfl
  · intro f₁ f₂ _ _ h₁ h₂; simp [h₁, h₂]
  · intro a f₁ _ h₁; simp [h₁]

open Classical in
lemma polySpan_hasDerivAt_pred {n D : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : f ∈ polySpan n (D + 1)) (j : Fin n) :
    ∃ df ∈ polySpan n D, ∀ x : Fin n → ℝ,
      HasDerivAt (fun t : ℝ ↦ f (Function.update x j t)) (df x) (x j) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, hα, rfl⟩
    by_cases h0 : α j = 0
    · refine ⟨0, Submodule.zero_mem _, fun x ↦ ?_⟩
      let C : ℝ := ∏ i ∈ Finset.univ.erase j, (x i) ^ (α i)
      have hfun : (fun t : ℝ ↦ spaceMonom α (Function.update x j t)) = fun _ : ℝ ↦ C := by
        ext t
        simp only [spaceMonom]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          Function.update_self, h0, pow_zero, one_mul]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hfun]
      simpa using hasDerivAt_const (x j) C
    · have hpos : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr h0
      let β : Fin n → ℕ := Function.update α j (α j - 1)
      have hβ : ∑ i : Fin n, β i ≤ D := by
        have h1 : ∑ i : Fin n, β i + 1 = ∑ i : Fin n, α i := by
          rw [← Finset.add_sum_erase Finset.univ β (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)]
          simp only [β, Function.update_self]
          have h2 : ∑ i ∈ Finset.univ.erase j, Function.update α j (α j - 1) i =
              ∑ i ∈ Finset.univ.erase j, α i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [h2]
          omega
        omega
      refine ⟨(α j : ℝ) • spaceMonom β,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, hβ, rfl⟩), fun x ↦ ?_⟩
      let C : ℝ := ∏ i ∈ Finset.univ.erase j, (x i) ^ (α i)
      have hfun : (fun t : ℝ ↦ spaceMonom α (Function.update x j t)) =
          fun t : ℝ ↦ t ^ (α j) * C := by
        ext t
        simp only [spaceMonom]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      have hval : ((α j : ℝ) • spaceMonom β) x = ((α j : ℝ) * (x j) ^ (α j - 1)) * C := by
        simp only [Pi.smul_apply, smul_eq_mul, spaceMonom, mul_assoc]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [β, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [hfun, hval]
      exact (hasDerivAt_pow (α j) (x j)).mul_const C
  · refine ⟨0, Submodule.zero_mem _, fun x ↦ ?_⟩
    simpa using hasDerivAt_const (x j) (0 : ℝ)
  · rintro f₁ f₂ _ _ ⟨df₁, hdf₁, h₁⟩ ⟨df₂, hdf₂, h₂⟩
    refine ⟨df₁ + df₂, Submodule.add_mem _ hdf₁ hdf₂, fun x ↦ (h₁ x).add (h₂ x)⟩
  · rintro a f₁ _ ⟨df₁, hdf₁, h₁⟩
    refine ⟨a • df₁, Submodule.smul_mem _ a hdf₁, fun x ↦ (h₁ x).const_mul a⟩

open Classical in
lemma apply_eq_of_update_eq {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hupd : ∀ (j : Fin n) (x : Fin n → ℝ) (t : ℝ), f (Function.update x j t) = f x)
    (x y : Fin n → ℝ) : f x = f y := by
  suffices h : ∀ (s : Finset (Fin n)) (x y : Fin n → ℝ),
      (∀ j ∉ s, x j = y j) → f x = f y from
    h Finset.univ x y (fun j hj ↦ absurd (Finset.mem_univ j) hj)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x y h
    exact congr_arg f (funext fun j ↦ h j (Finset.notMem_empty j))
  | @insert a s ha ih =>
    intro x y h
    rw [← hupd a x (y a)]
    refine ih (Function.update x a (y a)) y fun j hj ↦ ?_
    by_cases hja : j = a
    · subst hja; exact Function.update_self j (y j) x
    · rw [Function.update_of_ne hja]
      exact h j (by simp [hja, hj])

open Classical in
lemma polySpan_eq_zero_of_eq_zero_on_ball {n D : ℕ} :
    ∀ {f : (Fin n → ℝ) → ℝ}, f ∈ polySpan n D →
      ∀ {x₀ : Fin n → ℝ} {ε : ℝ}, 0 < ε →
      (∀ y ∈ Metric.ball x₀ ε, f y = 0) → ∀ x : Fin n → ℝ, f x = 0 := by
  induction D with
  | zero =>
    intro f hf x₀ ε hε hball x
    rw [polySpan_zero_apply_eq hf x x₀]
    exact hball x₀ (Metric.mem_ball_self hε)
  | succ D ih =>
    intro f hf x₀ ε hε hball x
    have hupd : ∀ (j : Fin n) (z : Fin n → ℝ) (t : ℝ), f (Function.update z j t) = f z := by
      intro j z t
      obtain ⟨df, hdf, hderiv⟩ := polySpan_hasDerivAt_pred hf j
      have hdf_ball : ∀ y ∈ Metric.ball x₀ ε, df y = 0 := by
        intro y hy
        let φ : ℝ → Fin n → ℝ := fun s ↦ Function.update y j s
        have hφ_cont : Continuous φ := by
          refine continuous_pi fun i ↦ ?_
          by_cases hij : i = j
          · subst hij; simpa [φ] using continuous_id'
          · simpa [φ, hij] using continuous_const
        have hφ_self : φ (y j) = y := Function.update_eq_self j y
        have hev : (fun s : ℝ ↦ f (φ s)) =ᶠ[nhds (y j)] (fun _ : ℝ ↦ (0 : ℝ)) := by
          have hmem : φ ⁻¹' Metric.ball x₀ ε ∈ nhds (y j) :=
            (Metric.isOpen_ball.preimage hφ_cont).mem_nhds (by simpa [hφ_self] using hy)
          exact Filter.eventuallyEq_of_mem hmem fun s hs ↦ hball (φ s) hs
        have h0 : HasDerivAt (fun s : ℝ ↦ f (φ s)) 0 (y j) :=
          (hasDerivAt_const (y j) (0 : ℝ)).congr_of_eventuallyEq hev
        exact (hderiv y).unique h0
      have hdf_zero : ∀ w : Fin n → ℝ, df w = 0 := ih hdf hε hdf_ball
      have hderiv0 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ f (Function.update z j u)) 0 s := by
        intro s
        have h := hderiv (Function.update z j s)
        rw [hdf_zero] at h
        simpa [Function.update_idem, Function.update_self] using h
      have hconst := is_const_of_deriv_eq_zero
        (fun s ↦ (hderiv0 s).differentiableAt) (fun s ↦ (hderiv0 s).deriv) t (z j)
      simpa [Function.update_eq_self] using hconst
    rw [apply_eq_of_update_eq hupd x x₀]
    exact hball x₀ (Metric.mem_ball_self hε)

/-- **Product of Nonzero Polynomials is Nonzero**: If `f ∈ polySpan n D₁` and `g ∈ polySpan n D₂`
are both nonzero at some point of `ℝ^n`, then `f * g` is also nonzero at some point of `ℝ^n`. -/
theorem polySpan_mul_ne_zero {n D₁ D₂ : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf : f ∈ polySpan n D₁) (hg : g ∈ polySpan n D₂)
    (hf_nz : ∃ x₁ : Fin n → ℝ, f x₁ ≠ 0) (hg_nz : ∃ x₂ : Fin n → ℝ, g x₂ ≠ 0) :
    ∃ x : Fin n → ℝ, (f * g) x ≠ 0 := by
  by_contra h_all_zero
  push Not at h_all_zero
  rcases hf_nz with ⟨x₁, hx₁⟩
  rcases hg_nz with ⟨x₂, hx₂⟩
  have hopen : IsOpen {x : Fin n → ℝ | f x ≠ 0} :=
    isOpen_ne.preimage (polySpan_continuous hf)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x₁ hx₁
  have hg_ball : ∀ y ∈ Metric.ball x₁ ε, g y = 0 := by
    intro y hy
    have hfy : f y ≠ 0 := hball hy
    have hprod : f y * g y = 0 := h_all_zero y
    exact (mul_eq_zero.mp hprod).resolve_left hfy
  exact hx₂ (polySpan_eq_zero_of_eq_zero_on_ball hg hε hg_ball x₂)

lemma polySpan_le_polySpanLastLt (s k : ℕ) :
    polySpan (s + 1) k ≤ polySpanLastLt s k (k + 1) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨α, hα, rfl⟩
  have hlast : α (Fin.last s) ≤ k :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Fin.last s))).trans hα
  exact ⟨α, hα, Nat.lt_succ_of_le hlast, rfl⟩

lemma one_mem_polySpanLastLt (s k : ℕ) :
    (1 : (Fin (s + 1) → ℝ) → ℝ) ∈ polySpanLastLt s k 1 := by
  rw [← spaceMonom_zero (s + 1)]
  exact Submodule.subset_span ⟨0, by simp, by simp, rfl⟩

open Classical in
lemma polySpanLastLt_one_update_last {s k : ℕ} {a : (Fin (s + 1) → ℝ) → ℝ}
    (ha : a ∈ polySpanLastLt s k 1) (x : Fin (s + 1) → ℝ) (t : ℝ) :
    a (Function.update x (Fin.last s) t) = a x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨α, _, hlast, rfl⟩
    have h0 : α (Fin.last s) = 0 := Nat.lt_one_iff.mp hlast
    simp only [spaceMonom]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last s)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last s))]
    simp only [Function.update_self, h0, pow_zero, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · rfl
  · intro f₁ f₂ _ _ h₁ h₂; simp [h₁, h₂]
  · intro c f₁ _ h₁; simp [h₁]

open Classical in
lemma polySpanLastLt_one_comp_lastCases {s k : ℕ} {a : (Fin (s + 1) → ℝ) → ℝ}
    (ha : a ∈ polySpanLastLt s k 1) :
    (fun u : Fin s → ℝ ↦ a (Fin.lastCases 0 u)) ∈ polySpan s k ∧
      ∀ x : Fin (s + 1) → ℝ, a x = a (Fin.lastCases 0 (fun i : Fin s ↦ x i.castSucc)) := by
  constructor
  · let projLinear : ((Fin (s + 1) → ℝ) → ℝ) →ₗ[ℝ] ((Fin s → ℝ) → ℝ) :=
      { toFun := fun g u ↦ g (Fin.lastCases 0 u)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    change projLinear a ∈ polySpan s k
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨α, hα, hlast, rfl⟩
      have h0 : α (Fin.last s) = 0 := Nat.lt_one_iff.mp hlast
      let β : Fin s → ℕ := fun i ↦ α i.castSucc
      have hβ : ∑ i : Fin s, β i ≤ k := by
        rw [Fin.sum_univ_castSucc] at hα
        dsimp [β]; omega
      have heq : projLinear (spaceMonom α) = spaceMonom β := by
        ext u
        simp only [projLinear, LinearMap.coe_mk, AddHom.coe_mk, spaceMonom,
          Fin.prod_univ_castSucc, h0, pow_zero, mul_one, Fin.lastCases_castSucc, β]
      rw [heq]
      exact Submodule.subset_span ⟨β, hβ, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro f₁ f₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c f₁ _ h₁; rw [map_smul]; exact Submodule.smul_mem _ c h₁
  · intro x
    have hupd : Fin.lastCases 0 (fun i : Fin s ↦ x i.castSucc) =
        Function.update x (Fin.last s) 0 := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp
      · rw [Fin.lastCases_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i)]
    rw [hupd, polySpanLastLt_one_update_last ha]

lemma polySpanLastLt_one_mul {s k₁ k₂ d : ℕ} {a g : (Fin (s + 1) → ℝ) → ℝ}
    (ha : a ∈ polySpanLastLt s k₁ 1) (hg : g ∈ polySpanLastLt s k₂ d) :
    a * g ∈ polySpanLastLt s (k₁ + k₂) d := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨α, hα, hα_last, rfl⟩
    have hα0 : α (Fin.last s) = 0 := Nat.lt_one_iff.mp hα_last
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨β, hβ, hβ_last, rfl⟩
      rw [spaceMonom_mul]
      refine Submodule.subset_span ⟨α + β, ?_, ?_, rfl⟩
      · simp only [Pi.add_apply, Finset.sum_add_distrib]; exact Nat.add_le_add hα hβ
      · simp [hα0, hβ_last]
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro g₁ g₂ _ _ h₁ h₂; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c g₁ _ h₁; rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁
  · rw [zero_mul]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ h₁ h₂; rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  · intro c f₁ _ h₁; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁

lemma polySpanLastLt_mul_pow_last {s k d e : ℕ} {r : (Fin (s + 1) → ℝ) → ℝ}
    (hr : r ∈ polySpanLastLt s k d) :
    (fun x : Fin (s + 1) → ℝ ↦ (x (Fin.last s)) ^ e * r x) ∈
      polySpanLastLt s (k + e) (d + e) := by
  let mulPow : ((Fin (s + 1) → ℝ) → ℝ) →ₗ[ℝ] ((Fin (s + 1) → ℝ) → ℝ) :=
    { toFun := fun g x ↦ (x (Fin.last s)) ^ e * g x
      map_add' := fun _ _ ↦ by ext x; simp [mul_add]
      map_smul' := fun _ _ ↦ by ext x; simp [mul_left_comm] }
  change mulPow r ∈ polySpanLastLt s (k + e) (d + e)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨α, hα, hlast, rfl⟩
    classical
    let β : Fin (s + 1) → ℕ := Function.update α (Fin.last s) (α (Fin.last s) + e)
    have hβ_sum : ∑ j : Fin (s + 1), β j ≤ k + e := by
      rw [← Finset.add_sum_erase Finset.univ β (Finset.mem_univ (Fin.last s))]
      have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ (Fin.last s))
      simp only [β, Function.update_self]
      have h2 : ∑ j ∈ Finset.univ.erase (Fin.last s),
          Function.update α (Fin.last s) (α (Fin.last s) + e) j =
          ∑ j ∈ Finset.univ.erase (Fin.last s), α j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [h2]
      omega
    have hβ_last : β (Fin.last s) < d + e := by
      simp only [β, Function.update_self]
      omega
    have heq : mulPow (spaceMonom α) = spaceMonom β := by
      ext x
      simp only [mulPow, LinearMap.coe_mk, AddHom.coe_mk, spaceMonom]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last s)),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last s)),
        ← mul_assoc]
      simp only [β, Function.update_self, pow_add, mul_comm ((x (Fin.last s)) ^ e)]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [heq]
    exact Submodule.subset_span ⟨β, hβ_sum, hβ_last, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  · intro c f₁ _ h₁; rw [map_smul]; exact Submodule.smul_mem _ c h₁

open Classical in
lemma polySpanLastLt_decomp_step {s k d : ℕ} {f : (Fin (s + 1) → ℝ) → ℝ}
    (hf : f ∈ polySpanLastLt s k (d + 1)) :
    ∃ a ∈ polySpanLastLt s k 1, ∃ r ∈ polySpanLastLt s k d,
      ∀ x : Fin (s + 1) → ℝ, f x = a x * (x (Fin.last s)) ^ d + r x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨α, hα, hlast, rfl⟩
    by_cases hd : α (Fin.last s) = d
    · let β : Fin (s + 1) → ℕ := Function.update α (Fin.last s) 0
      have hβ_sum : ∑ j : Fin (s + 1), β j ≤ k := by
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hα
        by_cases hj : j = Fin.last s
        · subst hj; simp [β]
        · simp [β, hj]
      have hβ_last : β (Fin.last s) < 1 := by simp [β]
      refine ⟨spaceMonom β, Submodule.subset_span ⟨β, hβ_sum, hβ_last, rfl⟩,
        0, Submodule.zero_mem _, fun x ↦ ?_⟩
      simp only [Pi.zero_apply, add_zero, spaceMonom]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last s)),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last s))]
      simp only [β, Function.update_self, pow_zero, one_mul, hd, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    · have hlt : α (Fin.last s) < d := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlast) hd
      refine ⟨0, Submodule.zero_mem _, spaceMonom α,
        Submodule.subset_span ⟨α, hα, hlt, rfl⟩, fun x ↦ by simp⟩
  · exact ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, fun _ ↦ by simp⟩
  · rintro f₁ f₂ _ _ ⟨a₁, ha₁, r₁, hr₁, h₁⟩ ⟨a₂, ha₂, r₂, hr₂, h₂⟩
    refine ⟨a₁ + a₂, Submodule.add_mem _ ha₁ ha₂, r₁ + r₂, Submodule.add_mem _ hr₁ hr₂,
      fun x ↦ ?_⟩
    simp only [Pi.add_apply, h₁ x, h₂ x]
    ring
  · rintro c f₁ _ ⟨a₁, ha₁, r₁, hr₁, h₁⟩
    refine ⟨c • a₁, Submodule.smul_mem _ c ha₁, c • r₁, Submodule.smul_mem _ c hr₁,
      fun x ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, h₁ x]
    ring


open Classical in
/-- Partial derivative of `F : (Fin n → ℝ) → ℝ` with respect to coordinate `j` at `x`. -/
noncomputable def pderiv {n : ℕ} (j : Fin n) (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ F (Function.update x j t)) (x j)

open Classical in
/-- `2 × 2` Jacobian minor of `(A, B)` with respect to coordinates `(j₁, j₂)` at `x`. -/
noncomputable def jacDet {n : ℕ} (j₁ j₂ : Fin n) (A B : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  pderiv j₁ A x * pderiv j₂ B x - pderiv j₂ A x * pderiv j₁ B x

open Classical in
lemma polySpan_hasDerivAt_pderiv {n K : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : F ∈ polySpan n K)
    (j : Fin n) (x : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ F (Function.update x j t)) (pderiv j F x) (x j) := by
  obtain ⟨dF, _, hdF⟩ := polySpan_hasDerivAt hF j
  rw [pderiv, (hdF x).deriv]
  exact hdF x

open Classical in
lemma pderiv_combination_of_eq_zero {n K₁ K₂ K₃ K₄ : ℕ}
    {f g A B : (Fin n → ℝ) → ℝ}
    (hf : f ∈ polySpan n K₁) (hg : g ∈ polySpan n K₂)
    (hA : A ∈ polySpan n K₃) (hB : B ∈ polySpan n K₄)
    (j : Fin n) {x : Fin n → ℝ} (hAx : A x = 0) (hBx : B x = 0) :
    pderiv j (fun y ↦ f y * B y - g y * A y) x =
      f x * pderiv j B x - g x * pderiv j A x := by
  have hd_f := polySpan_hasDerivAt_pderiv hf j x
  have hd_g := polySpan_hasDerivAt_pderiv hg j x
  have hd_A := polySpan_hasDerivAt_pderiv hA j x
  have hd_B := polySpan_hasDerivAt_pderiv hB j x
  have hd_comb : HasDerivAt
      (fun t : ℝ ↦ f (Function.update x j t) * B (Function.update x j t) -
        g (Function.update x j t) * A (Function.update x j t))
      ((pderiv j f x * B (Function.update x j (x j)) +
          f (Function.update x j (x j)) * pderiv j B x) -
        (pderiv j g x * A (Function.update x j (x j)) +
          g (Function.update x j (x j)) * pderiv j A x)) (x j) :=
    (hd_f.mul hd_B).sub (hd_g.mul hd_A)
  rw [pderiv, hd_comb.deriv, Function.update_eq_self, hAx, hBx]
  ring

open Classical in
lemma jacDet_combination_of_eq_zero {n K₁ K₂ K₃ K₄ : ℕ}
    {f g A B : (Fin n → ℝ) → ℝ}
    (hf : f ∈ polySpan n K₁) (hg : g ∈ polySpan n K₂)
    (hA : A ∈ polySpan n K₃) (hB : B ∈ polySpan n K₄)
    (j₁ j₂ : Fin n) {x : Fin n → ℝ} (hAx : A x = 0) (hBx : B x = 0) :
    jacDet j₁ j₂ A (fun y ↦ f y * B y - g y * A y) x =
      f x * jacDet j₁ j₂ A B x := by
  simp only [jacDet, pderiv_combination_of_eq_zero hf hg hA hB _ hAx hBx]
  ring

lemma jacDet_symm {n : ℕ} (j₁ j₂ : Fin n) (A B : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    jacDet j₁ j₂ B A x = -jacDet j₁ j₂ A B x := by
  simp only [jacDet]
  ring

lemma exists_ne_zero_of_jacDet_ne_zero_left {n : ℕ} {j₁ j₂ : Fin n}
    {A B : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (h : jacDet j₁ j₂ A B x ≠ 0) :
    ∃ x₀ : Fin n → ℝ, A x₀ ≠ 0 := by
  by_contra hall
  push Not at hall
  have hA0 : A = 0 := funext hall
  apply h
  simp [jacDet, pderiv, hA0]

open Classical in
lemma exists_polySpanLastLt_one_of_jacDet_ne_zero_step {s N K d_A d_B : ℕ} (i : Fin s)
    (ih : ∀ {K d_A d_B : ℕ}, d_A + d_B ≤ N → d_A ≤ K → d_B ≤ K →
      ∀ {A B : (Fin (s + 1) → ℝ) → ℝ},
      A ∈ polySpanLastLt s K (d_A + 1) →
      B ∈ polySpanLastLt s K (d_B + 1) →
      ∀ (X : Set (Fin (s + 1) → ℝ)),
      (∀ u ∈ X, A u = 0 ∧ B u = 0 ∧ jacDet i.castSucc (Fin.last s) A B u ≠ 0) →
      ∃ q ∈ polySpanLastLt s (4 ^ N * K) 1,
        (∃ x₀ : Fin (s + 1) → ℝ, q x₀ ≠ 0) ∧
        ∀ u ∈ X, q u = 0)
    (hdA_pos : 1 ≤ d_A) (hdB_pos : 1 ≤ d_B) (hd_le : d_A ≤ d_B)
    (hsum : d_A + d_B ≤ N + 1) (hdA_K : d_A ≤ K) (hdB_K : d_B ≤ K)
    {A B : (Fin (s + 1) → ℝ) → ℝ}
    (hA : A ∈ polySpanLastLt s K (d_A + 1))
    (hB : B ∈ polySpanLastLt s K (d_B + 1))
    (X : Set (Fin (s + 1) → ℝ))
    (hX : ∀ u ∈ X, A u = 0 ∧ B u = 0 ∧ jacDet i.castSucc (Fin.last s) A B u ≠ 0) :
    ∃ q ∈ polySpanLastLt s (4 ^ (N + 1) * K) 1,
      (∃ x₀ : Fin (s + 1) → ℝ, q x₀ ≠ 0) ∧
      ∀ u ∈ X, q u = 0 := by
  obtain ⟨a, ha_mem, r_A, hrA_mem, hA_eq⟩ := polySpanLastLt_decomp_step hA
  by_cases ha_nz : ∃ x₀ : Fin (s + 1) → ℝ, a x₀ ≠ 0
  · obtain ⟨b, hb_mem, r_B, hrB_mem, hB_eq⟩ := polySpanLastLt_decomp_step hB
    let g : (Fin (s + 1) → ℝ) → ℝ := fun x ↦ b x * (x (Fin.last s)) ^ (d_B - d_A)
    let B' : (Fin (s + 1) → ℝ) → ℝ := fun x ↦ a x * B x - g x * A x
    have hB'_eq : ∀ x : Fin (s + 1) → ℝ,
        B' x = a x * r_B x - b x * ((x (Fin.last s)) ^ (d_B - d_A) * r_A x) := by
      intro x
      dsimp [B', g]
      rw [hA_eq x, hB_eq x]
      have hpow : (x (Fin.last s)) ^ (d_B - d_A) * (x (Fin.last s)) ^ d_A =
          (x (Fin.last s)) ^ d_B := by
        rw [← pow_add, Nat.sub_add_cancel hd_le]
      linear_combination -(a x * b x) * hpow
    have hB'_mem : B' ∈ polySpanLastLt s (3 * K) ((d_B - 1) + 1) := by
      have hdB_eq : (d_B - 1) + 1 = d_B := Nat.sub_add_cancel hdB_pos
      rw [hdB_eq]
      have hfun : B' = a * r_B - b * (fun x ↦ (x (Fin.last s)) ^ (d_B - d_A) * r_A x) :=
        funext hB'_eq
      rw [hfun]
      have h1 : a * r_B ∈ polySpanLastLt s (3 * K) d_B :=
        polySpanLastLt_mono (by omega) le_rfl (polySpanLastLt_one_mul ha_mem hrB_mem)
      have h2_pow : (fun x : Fin (s + 1) → ℝ ↦ (x (Fin.last s)) ^ (d_B - d_A) * r_A x) ∈
          polySpanLastLt s (K + (d_B - d_A)) d_B := by
        have h := polySpanLastLt_mul_pow_last (e := d_B - d_A) hrA_mem
        rwa [Nat.add_sub_of_le hd_le] at h
      have h2 : b * (fun x ↦ (x (Fin.last s)) ^ (d_B - d_A) * r_A x) ∈
          polySpanLastLt s (3 * K) d_B :=
        polySpanLastLt_mono (by omega) le_rfl (polySpanLastLt_one_mul hb_mem h2_pow)
      exact Submodule.sub_mem _ h1 h2
    have hA_3K : A ∈ polySpanLastLt s (3 * K) (d_A + 1) :=
      polySpanLastLt_mono (by omega) le_rfl hA
    have ha_poly : a ∈ polySpan (s + 1) K := polySpanLastLt_le_polySpan s K 1 ha_mem
    have hg_poly : g ∈ polySpan (s + 1) (K + K) := by
      have hb_poly : b ∈ polySpan (s + 1) K := polySpanLastLt_le_polySpan s K 1 hb_mem
      have hpow_poly : (fun x : Fin (s + 1) → ℝ ↦ (x (Fin.last s)) ^ (d_B - d_A)) ∈
          polySpan (s + 1) K := by
        have h := polySpanLastLt_mul_pow_last (e := d_B - d_A) (one_mem_polySpanLastLt s 0)
        simp only [Pi.one_apply, mul_one, zero_add] at h
        exact polySpan_mono (by omega) (polySpanLastLt_le_polySpan _ _ _ h)
      exact polySpan_mul hb_poly hpow_poly
    have hA_poly : A ∈ polySpan (s + 1) K := polySpanLastLt_le_polySpan s K (d_A + 1) hA
    have hB_poly : B ∈ polySpan (s + 1) K := polySpanLastLt_le_polySpan s K (d_B + 1) hB
    let X₂ : Set (Fin (s + 1) → ℝ) := {u ∈ X | a u ≠ 0}
    have hX₂ : ∀ u ∈ X₂, A u = 0 ∧ B' u = 0 ∧ jacDet i.castSucc (Fin.last s) A B' u ≠ 0 := by
      rintro u ⟨huX, hau⟩
      rcases hX u huX with ⟨hAu, hBu, hjac⟩
      refine ⟨hAu, by simp [B', hAu, hBu], ?_⟩
      rw [jacDet_combination_of_eq_zero ha_poly hg_poly hA_poly hB_poly _ _ hAu hBu]
      exact mul_ne_zero hau hjac
    obtain ⟨q₂, hq₂_mem, hq₂_nz, hq₂_zero⟩ :=
      ih (by omega) (by omega) (by omega) hA_3K hB'_mem X₂ hX₂
    refine ⟨a * q₂, ?_, ?_, ?_⟩
    · refine polySpanLastLt_mono ?_ le_rfl (polySpanLastLt_one_mul ha_mem hq₂_mem)
      have hpow_pos : 1 ≤ 4 ^ N := Nat.one_le_pow N 4 (by omega)
      calc K + 4 ^ N * (3 * K)
          = (1 + 3 * 4 ^ N) * K := by ring
        _ ≤ (4 * 4 ^ N) * K := Nat.mul_le_mul_right K (by omega)
        _ = 4 ^ (N + 1) * K := by rw [pow_succ, mul_comm (4 ^ N) 4]
    · exact polySpan_mul_ne_zero ha_poly (polySpanLastLt_le_polySpan _ _ _ hq₂_mem) ha_nz hq₂_nz
    · intro u huX
      simp only [Pi.mul_apply]
      by_cases hau : a u = 0
      · rw [hau, zero_mul]
      · rw [hq₂_zero u ⟨huX, hau⟩, mul_zero]
  · push Not at ha_nz
    have hA_eq_rA : A = r_A := by
      ext x
      rw [hA_eq x, ha_nz x, zero_mul, zero_add]
    have hA_mem' : A ∈ polySpanLastLt s K ((d_A - 1) + 1) := by
      rw [Nat.sub_add_cancel hdA_pos, hA_eq_rA]
      exact hrA_mem
    obtain ⟨q, hq_mem, hq_nz, hq_zero⟩ :=
      ih (by omega) (by omega) hdB_K hA_mem' hB X hX
    refine ⟨q, polySpanLastLt_mono ?_ le_rfl hq_mem, hq_nz, hq_zero⟩
    calc 4 ^ N * K ≤ 4 * (4 ^ N * K) := Nat.le_mul_of_pos_left _ (by omega)
      _ = 4 ^ (N + 1) * K := by rw [pow_succ]; ring

open Classical in
/-- **Single-Polynomial Euclidean Pseudo-Division**: Given `A ∈ polySpanLastLt s K (d_A + 1)` and
`B ∈ polySpanLastLt s K (d_B + 1)` with `d_A + d_B ≤ N`, `d_A ≤ K`, `d_B ≤ K`, and a set `X` of
common zeros of `A` and `B` at which the `2 × 2` Jacobian minor `jacDet i.castSucc (Fin.last s) A B`
is nonzero, there exists a single nonzero polynomial `q ∈ polySpanLastLt s (4 ^ N * K) 1`
(independent of the last coordinate `Fin.last s`) vanishing on all of `X`. -/
theorem exists_polySpanLastLt_one_of_jacDet_ne_zero {s : ℕ} (i : Fin s) :
    ∀ (N : ℕ) {K d_A d_B : ℕ}, d_A + d_B ≤ N → d_A ≤ K → d_B ≤ K →
      ∀ {A B : (Fin (s + 1) → ℝ) → ℝ},
      A ∈ polySpanLastLt s K (d_A + 1) →
      B ∈ polySpanLastLt s K (d_B + 1) →
      ∀ (X : Set (Fin (s + 1) → ℝ)),
      (∀ u ∈ X, A u = 0 ∧ B u = 0 ∧ jacDet i.castSucc (Fin.last s) A B u ≠ 0) →
      ∃ q ∈ polySpanLastLt s (4 ^ N * K) 1,
        (∃ x₀ : Fin (s + 1) → ℝ, q x₀ ≠ 0) ∧
        ∀ u ∈ X, q u = 0 := by
  intro N
  induction N with
  | zero =>
    intro K d_A d_B hsum _ _ A B hA _ X hX
    have hdA0 : d_A = 0 := by omega
    subst hdA0
    by_cases hne : X.Nonempty
    · rcases hne with ⟨u₀, hu₀⟩
      refine ⟨A, by simpa using hA,
        exists_ne_zero_of_jacDet_ne_zero_left (hX u₀ hu₀).2.2,
        fun u hu ↦ (hX u hu).1⟩
    · refine ⟨1, one_mem_polySpanLastLt s _, ⟨0, one_ne_zero⟩,
        fun u hu ↦ False.elim (hne ⟨u, hu⟩)⟩
  | succ N ih =>
    intro K d_A d_B hsum hdA_K hdB_K A B hA hB X hX
    by_cases hne : X.Nonempty
    · rcases hne with ⟨u₀, hu₀⟩
      have hpow_ge : K ≤ 4 ^ (N + 1) * K :=
        Nat.le_mul_of_pos_left K (Nat.one_le_pow (N + 1) 4 (by omega))
      by_cases hdA0 : d_A = 0
      · subst hdA0
        refine ⟨A, polySpanLastLt_mono hpow_ge le_rfl hA,
          exists_ne_zero_of_jacDet_ne_zero_left (hX u₀ hu₀).2.2,
          fun u hu ↦ (hX u hu).1⟩
      · by_cases hdB0 : d_B = 0
        · subst hdB0
          have hjacB : jacDet i.castSucc (Fin.last s) B A u₀ ≠ 0 := by
            rw [jacDet_symm]; exact neg_ne_zero.mpr (hX u₀ hu₀).2.2
          refine ⟨B, polySpanLastLt_mono hpow_ge le_rfl hB,
            exists_ne_zero_of_jacDet_ne_zero_left hjacB,
            fun u hu ↦ (hX u hu).2.1⟩
        · have hdA_pos : 1 ≤ d_A := Nat.one_le_iff_ne_zero.mpr hdA0
          have hdB_pos : 1 ≤ d_B := Nat.one_le_iff_ne_zero.mpr hdB0
          by_cases hd_le : d_A ≤ d_B
          · exact exists_polySpanLastLt_one_of_jacDet_ne_zero_step i ih
              hdA_pos hdB_pos hd_le hsum hdA_K hdB_K hA hB X hX
          · have hBA_le : d_B ≤ d_A := le_of_not_ge hd_le
            have hX_symm : ∀ u ∈ X, B u = 0 ∧ A u = 0 ∧
                jacDet i.castSucc (Fin.last s) B A u ≠ 0 := by
              intro u hu
              rcases hX u hu with ⟨hAu, hBu, hjac⟩
              refine ⟨hBu, hAu, ?_⟩
              rw [jacDet_symm]
              exact neg_ne_zero.mpr hjac
            exact exists_polySpanLastLt_one_of_jacDet_ne_zero_step i ih
              hdB_pos hdA_pos hBA_le (by omega) hdB_K hdA_K hB hA X hX_symm
    · refine ⟨1, one_mem_polySpanLastLt s _, ⟨0, one_ne_zero⟩,
        fun u hu ↦ False.elim (hne ⟨u, hu⟩)⟩


open Classical in
lemma update_last_zero_mem_polySpanLastLt_one {n K : ℕ} {A : (Fin (n + 1) → ℝ) → ℝ}
    (hA : A ∈ polySpan (n + 1) K) :
    (fun x : Fin (n + 1) → ℝ ↦ A (Function.update x (Fin.last n) 0)) ∈ polySpanLastLt n K 1 := by
  let evalZeroLinear : ((Fin (n + 1) → ℝ) → ℝ) →ₗ[ℝ] ((Fin (n + 1) → ℝ) → ℝ) :=
    { toFun := fun g x ↦ g (Function.update x (Fin.last n) 0)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change evalZeroLinear A ∈ polySpanLastLt n K 1
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨α, hα, rfl⟩
    by_cases h0 : α (Fin.last n) = 0
    · have heq : evalZeroLinear (spaceMonom α) = spaceMonom α := by
        ext x
        simp only [evalZeroLinear, LinearMap.coe_mk, AddHom.coe_mk, spaceMonom]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last n)),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last n))]
        simp only [Function.update_self, h0, pow_zero, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [heq]
      exact Submodule.subset_span ⟨α, hα, by omega, rfl⟩
    · have heq : evalZeroLinear (spaceMonom α) = 0 := by
        ext x
        simp only [evalZeroLinear, LinearMap.coe_mk, AddHom.coe_mk, spaceMonom, Pi.zero_apply]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last n)),
          Function.update_self, zero_pow h0, zero_mul]
      rw [heq]
      exact Submodule.zero_mem _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  · intro c f₁ _ h₁; rw [map_smul]; exact Submodule.smul_mem _ c h₁

open Classical in
lemma mem_polySpanLastLt_one_of_pderiv_last_eq_zero {n K : ℕ} {A : (Fin (n + 1) → ℝ) → ℝ}
    (hA : A ∈ polySpan (n + 1) K) (h0 : ∀ x : Fin (n + 1) → ℝ, pderiv (Fin.last n) A x = 0) :
    A ∈ polySpanLastLt n K 1 := by
  have heq : A = fun x : Fin (n + 1) → ℝ ↦ A (Function.update x (Fin.last n) 0) := by
    ext x
    have hderiv0 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ A (Function.update x (Fin.last n) t)) 0 s := by
      intro s
      have h := polySpan_hasDerivAt_pderiv hA (Fin.last n) (Function.update x (Fin.last n) s)
      rw [h0] at h
      simpa [Function.update_idem, Function.update_self] using h
    have hconst := is_const_of_deriv_eq_zero
      (fun s ↦ (hderiv0 s).differentiableAt) (fun s ↦ (hderiv0 s).deriv) (x (Fin.last n)) 0
    simpa [Function.update_eq_self] using hconst
  rw [heq]
  exact update_last_zero_mem_polySpanLastLt_one hA

open Classical in
lemma pderiv_last_mem_polySpanLastLt {n K d : ℕ} {A : (Fin (n + 1) → ℝ) → ℝ}
    (hA : A ∈ polySpanLastLt n K (d + 1)) :
    pderiv (Fin.last n) A ∈ polySpanLastLt n K d := by
  suffices h : ∃ dA ∈ polySpanLastLt n K d, ∀ x : Fin (n + 1) → ℝ,
      HasDerivAt (fun t : ℝ ↦ A (Function.update x (Fin.last n) t)) (dA x) (x (Fin.last n)) by
    rcases h with ⟨dA, hdA_mem, hdA_deriv⟩
    have heq : pderiv (Fin.last n) A = dA := funext fun x ↦ (hdA_deriv x).deriv
    rwa [heq]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨α, hα, hα_last, rfl⟩
    by_cases h0 : α (Fin.last n) = 0
    · refine ⟨0, Submodule.zero_mem _, fun x ↦ ?_⟩
      let C : ℝ := ∏ j ∈ Finset.univ.erase (Fin.last n), (x j) ^ (α j)
      have hfun : (fun t : ℝ ↦ spaceMonom α (Function.update x (Fin.last n) t)) =
          fun _ : ℝ ↦ C := by
        ext t
        simp only [spaceMonom]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last n)),
          Function.update_self, h0, pow_zero, one_mul]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hfun]
      simpa using hasDerivAt_const (x (Fin.last n)) C
    · have hpos : 1 ≤ α (Fin.last n) := Nat.one_le_iff_ne_zero.mpr h0
      let β : Fin (n + 1) → ℕ := Function.update α (Fin.last n) (α (Fin.last n) - 1)
      have hβ_sum : ∑ j : Fin (n + 1), β j ≤ K := by
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hα
        by_cases hj : j = Fin.last n
        · subst hj; simp [β]
        · simp [β, hj]
      have hβ_last : β (Fin.last n) < d := by
        simp only [β, Function.update_self]
        omega
      refine ⟨(α (Fin.last n) : ℝ) • spaceMonom β,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, hβ_sum, hβ_last, rfl⟩), fun x ↦ ?_⟩
      let C : ℝ := ∏ j ∈ Finset.univ.erase (Fin.last n), (x j) ^ (α j)
      have hfun : (fun t : ℝ ↦ spaceMonom α (Function.update x (Fin.last n) t)) =
          fun t : ℝ ↦ t ^ (α (Fin.last n)) * C := by
        ext t
        simp only [spaceMonom]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last n)),
          Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have hval : ((α (Fin.last n) : ℝ) • spaceMonom β) x =
          ((α (Fin.last n) : ℝ) * (x (Fin.last n)) ^ (α (Fin.last n) - 1)) * C := by
        simp only [Pi.smul_apply, smul_eq_mul, spaceMonom, mul_assoc]
        congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last n))]
        simp only [β, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hfun, hval]
      exact (hasDerivAt_pow (α (Fin.last n)) (x (Fin.last n))).mul_const C
  · refine ⟨0, Submodule.zero_mem _, fun x ↦ ?_⟩
    simpa using hasDerivAt_const (x (Fin.last n)) (0 : ℝ)
  · rintro f₁ f₂ _ _ ⟨df₁, hdf₁, h₁⟩ ⟨df₂, hdf₂, h₂⟩
    refine ⟨df₁ + df₂, Submodule.add_mem _ hdf₁ hdf₂, fun x ↦ (h₁ x).add (h₂ x)⟩
  · rintro a f₁ _ ⟨df₁, hdf₁, h₁⟩
    refine ⟨a • df₁, Submodule.smul_mem _ a hdf₁, fun x ↦ (h₁ x).const_mul a⟩

open Classical in
lemma iter_pderiv_mem_polySpan {n K : ℕ} (j : Fin n) (r : ℕ)
    {A : (Fin n → ℝ) → ℝ} (hA : A ∈ polySpan n K) :
    (pderiv j)^[r] A ∈ polySpan n K := by
  induction r generalizing A with
  | zero => exact hA
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨dA, hdA_mem, hdA_deriv⟩ := polySpan_hasDerivAt hA j
    have heq : pderiv j A = dA := funext fun x ↦ (hdA_deriv x).deriv
    rw [heq]
    exact ih hdA_mem

open Classical in
/-- For any nonzero polynomial `A ∈ polySpanLastLt n K (d + 1)`, some iterated last-coordinate
derivative `(pderiv (Fin.last n))^[d*] A` (`d* ≤ d`) belongs to `polySpanLastLt n K 1`
(independent of `Fin.last n`) and is nonzero on `ℝ^(n + 1)`. -/
theorem exists_iterPderivLast_mem_one_ne_zero {n K : ℕ} :
    ∀ (d : ℕ) {A : (Fin (n + 1) → ℝ) → ℝ},
      A ∈ polySpanLastLt n K (d + 1) →
      (∃ x₀ : Fin (n + 1) → ℝ, A x₀ ≠ 0) →
      ∃ dstar ≤ d,
        (pderiv (Fin.last n))^[dstar] A ∈ polySpanLastLt n K 1 ∧
        ∃ x₀ : Fin (n + 1) → ℝ, (pderiv (Fin.last n))^[dstar] A x₀ ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro A hA hnz
    exact ⟨0, le_rfl, hA, hnz⟩
  | succ d ih =>
    intro A hA hnz
    by_cases h1 : ∃ y₀ : Fin (n + 1) → ℝ, pderiv (Fin.last n) A y₀ ≠ 0
    · obtain ⟨dstar, hdstar_le, hmem, hnz'⟩ := ih (pderiv_last_mem_polySpanLastLt hA) h1
      refine ⟨dstar + 1, Nat.add_le_add_right hdstar_le 1, ?_, ?_⟩
      · rwa [Function.iterate_succ_apply]
      · rwa [Function.iterate_succ_apply]
    · push Not at h1
      have hA_one : A ∈ polySpanLastLt n K 1 :=
        mem_polySpanLastLt_one_of_pderiv_last_eq_zero
          (polySpanLastLt_le_polySpan n K (d + 2) hA) h1
      exact ⟨0, Nat.zero_le _, hA_one, hnz⟩

/-- Elementary sequence dichotomy: if `v 0 = 0`, then for any `d : ℕ`, either `v d = 0` or there is
some `r < d` with `v r = 0` and `v (r + 1) ≠ 0`. -/
lemma eq_zero_or_exists_lt_eq_zero_and_succ_ne_zero (v : ℕ → ℝ) (h0 : v 0 = 0) :
    ∀ d : ℕ, v d = 0 ∨ ∃ r < d, v r = 0 ∧ v (r + 1) ≠ 0 := by
  intro d
  induction d with
  | zero => exact Or.inl h0
  | succ d ih =>
    rcases ih with hd0 | ⟨r, hr_lt, hr0, hr1⟩
    · by_cases hd1 : v (d + 1) = 0
      · exact Or.inl hd1
      · exact Or.inr ⟨d, Nat.lt_succ_self d, hd0, hd1⟩
    · exact Or.inr ⟨r, Nat.lt_succ_of_lt hr_lt, hr0, hr1⟩


end Erdos1083
