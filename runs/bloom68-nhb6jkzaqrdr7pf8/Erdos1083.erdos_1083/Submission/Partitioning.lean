import Submission.SignCells
import Submission.BorsukUlam

/-!
# Polynomial Partitioning and Dual $K_{2,2}$-Freeness for Cayley $(d-1)$-Flats

This file combines the algebraic and topological machinery from `RichPoints`, `HereditaryBounds`,
`SignCells`, and `BorsukUlam` to establish polynomial partitioning for the Cayley $(d-1)$-flats
`Flat a p` in `ℝ^m × ℝ^(m + 1)`:

1. **Dual $K_{2,2}$-Freeness Dichotomy (`card_rich_finset_mul_le_two_mul_or_sq_le`)**:
   For any generic `P ⊆ ℝ^(m + 1)`, any `F ⊆ P ×ˢ P`, and any set `Z` of $k$-rich points of `F`,
   either `#Z * k ≤ 2 * #F` (light case) or `k ^ 2 ≤ 2 * #F` (heavy case).
2. **Pullback of Ambient Polynomials to Flats (`flatPullback_mem_polySpan`,
   `card_flat_open_sign_cells_le`)**:
   Pulling back any polynomial in `polySpan (m + (m + 1)) k` along `flatParam a p` yields a
   polynomial in `polySpan m k`. Consequently, by `card_sign_cells_le_pow`, for any family of
   ambient polynomials of total degree `≤ D`, each `(d - 1)`-flat `Flat a p` intersects at most
   `(2 * D + 1) ^ m` open sign cells.
3. **Iterated Cube-Monomial Ham Sandwich Bisection (`exists_iterated_cube_bisection`)**:
   Given any finite point set `Z`, `r` steps of `exists_ham_sandwich_finset` using cube monomials
   partition `Z` into boundary points and `2 ^ r` open sign cells of size `≤ #Z / 2 ^ r`.
-/

suppress_compilation

namespace Erdos1083

open scoped EuclideanGeometry Finset InnerProductSpace BigOperators
open Finset

/-
## Section 1: Dual $K_{2,2}$-Freeness Dichotomy and Heavy/Light Cell Combination
-/

/-- Pure natural-number quadratic implication: if `Z * k ≤ I` and `I ^ 2 ≤ F * (I + Z ^ 2)`, then
either `Z * k ≤ 2 * F` or `k ^ 2 ≤ 2 * F`. -/
lemma mul_le_two_mul_or_sq_le_two_mul {Z k I F : ℕ}
    (hI : Z * k ≤ I) (hsq : I ^ 2 ≤ F * (I + Z ^ 2)) :
    Z * k ≤ 2 * F ∨ k ^ 2 ≤ 2 * F := by
  by_cases hlight : Z * k ≤ 2 * F
  · exact Or.inl hlight
  · right
    have hlight' : 2 * F < Z * k := Nat.lt_of_not_le hlight
    have hZ_pos : 0 < Z := by
      nlinarith
    have h2F_le_I : 2 * F ≤ I := le_of_lt (hlight'.trans_le hI)
    have hI2 : I ^ 2 ≤ 2 * F * Z ^ 2 := by
      nlinarith [hsq, h2F_le_I]
    have hZk2 : Z ^ 2 * k ^ 2 ≤ Z ^ 2 * (2 * F) := by
      calc Z ^ 2 * k ^ 2 = (Z * k) ^ 2 := by ring
        _ ≤ I ^ 2 := Nat.pow_le_pow_left hI 2
        _ ≤ 2 * F * Z ^ 2 := hI2
        _ = Z ^ 2 * (2 * F) := by ring
    exact Nat.le_of_mul_le_mul_left hZk2 (pow_pos hZ_pos 2)

open Classical in
/-- **Dual $K_{2,2}$-Freeness Dichotomy**: For any generic `P ⊆ ℝ^(m + 1)`, any `F ⊆ P ×ˢ P`,
and any finite set `Z` of $k$-rich points of `F`, either `#Z * k ≤ 2 * #F` or `k ^ 2 ≤ 2 * #F`. -/
theorem card_rich_finset_mul_le_two_mul_or_sq_le {m : ℕ} {P : Finset (ℝ^(m + 1))}
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P)
    {k : ℕ} (Z : Finset (ℝ^m × ℝ^(m + 1)))
    (hZ : ∀ z ∈ Z, k ≤ #{f ∈ F | z ∈ Flat f.1 f.2}) :
    #Z * k ≤ 2 * #F ∨ k ^ 2 ≤ 2 * #F := by
  let I : Finset ((ℝ^m × ℝ^(m + 1)) × (ℝ^(m + 1) × ℝ^(m + 1))) :=
    (Z ×ˢ F).filter (fun q ↦ q.1 ∈ Flat q.2.1 q.2.2)
  have hZk_le_I : #Z * k ≤ #I := by
    have hmaps : ∀ q ∈ I, q.1 ∈ Z := fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    rw [Finset.card_eq_sum_card_fiberwise hmaps, ← Finset.sum_const_nat (fun _ _ ↦ rfl)]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    refine (hZ z hz).trans ?_
    have heq : {f ∈ F | z ∈ Flat f.1 f.2} = (I.filter (fun q ↦ q.1 = z)).image Prod.snd := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_image, I, Finset.mem_product]
      constructor
      · rintro ⟨hf, hzflat⟩
        exact ⟨(z, f), ⟨⟨⟨hz, hf⟩, hzflat⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨z', f'⟩, ⟨⟨⟨_, hf'⟩, hzflat⟩, rfl⟩, rfl⟩
        exact ⟨hf', hzflat⟩
    rw [heq]
    exact Finset.card_image_le
  have hI_sq : #I ^ 2 ≤ #F * (#I + #Z ^ 2) := by
    have hcs := card_sq_le_card_image_mul_card_fiber_eq I Prod.snd
    have himg : #(I.image Prod.snd) ≤ #F := by
      refine Finset.card_le_card fun f hf ↦ ?_
      rcases Finset.mem_image.mp hf with ⟨q, hq, rfl⟩
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
    let Q := (I ×ˢ I).filter (fun p ↦ p.1.2 = p.2.2)
    have hQ : #Q ≤ #I + #Z ^ 2 := by
      let Q₁ := Q.filter (fun p ↦ p.1.1 = p.2.1)
      let Q₂ := Q.filter (fun p ↦ p.1.1 ≠ p.2.1)
      have hQ_union : Q = Q₁ ∪ Q₂ := by
        ext p
        simp only [Q₁, Q₂, Finset.mem_union, Finset.mem_filter]
        tauto
      have hQ₁_le : #Q₁ ≤ #I := by
        have hinj : ∀ p₁ ∈ Q₁, ∀ p₂ ∈ Q₁, p₁.1 = p₂.1 → p₁ = p₂ := by
          intro p₁ hp₁ p₂ hp₂ hp
          simp only [Q₁, Q, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
          have h21 : p₁.2.1 = p₂.2.1 :=
            hp₁.2.symm.trans ((congr_arg Prod.fst hp).trans hp₂.2)
          have h22 : p₁.2.2 = p₂.2.2 :=
            hp₁.1.2.symm.trans ((congr_arg Prod.snd hp).trans hp₂.1.2)
          exact Prod.ext hp (Prod.ext h21 h22)
        calc #Q₁ = #(Q₁.image Prod.fst) := (Finset.card_image_of_injOn hinj).symm
          _ ≤ #I := Finset.card_le_card fun q hq ↦ by
            rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
            exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
      have hQ₂_le : #Q₂ ≤ #Z ^ 2 := by
        let φ : ((ℝ^m × ℝ^(m + 1)) × (ℝ^(m + 1) × ℝ^(m + 1))) ×
            ((ℝ^m × ℝ^(m + 1)) × (ℝ^(m + 1) × ℝ^(m + 1))) →
            (ℝ^m × ℝ^(m + 1)) × (ℝ^m × ℝ^(m + 1)) := fun p ↦ (p.1.1, p.2.1)
        have hinj : Set.InjOn φ Q₂ := by
          intro p₁ hp₁ p₂ hp₂ hφ
          simp only [Q₂, Q, I, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
          rcases hp₁ with ⟨⟨⟨⟨⟨hz11, hf11⟩, hfl11⟩, ⟨⟨hz12, hf12⟩, hfl12⟩⟩, hfeq1⟩, hne1⟩
          rcases hp₂ with ⟨⟨⟨⟨⟨hz21, hf21⟩, hfl21⟩, ⟨⟨hz22, hf22⟩, hfl22⟩⟩, hfeq2⟩, hne2⟩
          dsimp [φ] at hφ
          obtain ⟨hz1, hz2⟩ := Prod.mk.inj hφ
          have hf_eq : p₁.1.2 = p₂.1.2 := by
            by_contra hf_ne
            have hz_eq : p₁.1.1 = p₁.2.1 := by
              refine eq_of_mem_flat_inter_of_ne hgen (hF hf11) (hF hf21) hf_ne
                ⟨hfl11, ?_⟩ ⟨?_, ?_⟩
              · rw [hz1]; exact hfl21
              · rw [hfeq1]; exact hfl12
              · rw [hz2, hfeq2]; exact hfl22
            exact hne1 hz_eq
          have hf2_eq : p₁.2.2 = p₂.2.2 := hfeq1.symm.trans (hf_eq.trans hfeq2)
          exact Prod.ext (Prod.ext hz1 hf_eq) (Prod.ext hz2 hf2_eq)
        rw [sq, ← Finset.card_product, ← Finset.card_image_of_injOn hinj]
        refine Finset.card_le_card fun z hz ↦ ?_
        rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
        simp only [Q₂, Q, I, Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨⟨⟨⟨hz11, _⟩, _⟩, ⟨⟨hz12, _⟩, _⟩⟩, _⟩, _⟩
        exact Finset.mem_product.mpr ⟨hz11, hz12⟩
      rw [hQ_union]
      exact (Finset.card_union_le Q₁ Q₂).trans (Nat.add_le_add hQ₁_le hQ₂_le)
    exact hcs.trans (Nat.mul_le_mul himg hQ)
  exact mul_le_two_mul_or_sq_le_two_mul hZk_le_I hI_sq

/-- Weighted geometric mean inequality `a ^ (1 - 1 / γ) * b ^ (1 / γ) ≤ a + b` for `1 < γ`. -/
lemma rpow_one_sub_inv_mul_rpow_inv_le_add {a b γ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 1 < γ) :
    a ^ (1 - 1 / γ) * b ^ (1 / γ) ≤ a + b := by
  have hγ_pos : 0 < γ := by linarith
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
  have hinv_nonneg : 0 ≤ 1 / γ := div_nonneg zero_le_one (le_of_lt hγ_pos)
  have hsub_nonneg : 0 ≤ 1 - 1 / γ := by
    rw [sub_nonneg]
    exact div_le_one_of_le₀ (le_of_lt hγ) (le_of_lt hγ_pos)
  by_cases hab : a ≤ b
  · calc a ^ (1 - 1 / γ) * b ^ (1 / γ)
        ≤ b ^ (1 - 1 / γ) * b ^ (1 / γ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab hsub_nonneg) (Real.rpow_nonneg hb _)
      _ = b ^ ((1 - 1 / γ) + 1 / γ) := by
          rcases eq_or_lt_of_le hb with rfl | hb_pos
          · rw [Real.zero_rpow (ne_of_gt (div_pos one_pos hγ_pos)), mul_zero,
              sub_add_cancel, Real.zero_rpow one_ne_zero]
          · exact (Real.rpow_add hb_pos _ _).symm
      _ = b := by rw [sub_add_cancel, Real.rpow_one]
      _ ≤ a + b := le_add_of_nonneg_left ha
  · have hba : b ≤ a := le_of_not_ge hab
    have ha_pos : 0 < a := hb.trans_lt (lt_of_not_ge hab)
    calc a ^ (1 - 1 / γ) * b ^ (1 / γ)
        ≤ a ^ (1 - 1 / γ) * a ^ (1 / γ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hba hinv_nonneg) (Real.rpow_nonneg ha _)
      _ = a ^ ((1 - 1 / γ) + 1 / γ) := (Real.rpow_add ha_pos _ _).symm
      _ = a := by rw [sub_add_cancel, Real.rpow_one]
      _ ≤ a + b := le_add_of_nonneg_right hb

/-
## Section 2: Pullback of Ambient Polynomials to `(d - 1)`-Flats
-/

/-- The parametrization `x ↦ (x, (p + a) - A(x)(p - a))` of `Flat a p`. -/
noncomputable def flatParam {m : ℕ} (a p : ℝ^(m + 1)) (x : ℝ^m) : ℝ^m × ℝ^(m + 1) :=
  (x, (p + a) - skewAct x (p - a))

lemma flatParam_snd_castSucc {m : ℕ} (a p : ℝ^(m + 1)) (x : ℝ^m) (i : Fin m) :
    (flatParam a p x).2.ofLp i.castSucc =
      (p.ofLp i.castSucc + a.ofLp i.castSucc) +
        (p.ofLp (Fin.last m) - a.ofLp (Fin.last m)) * x.ofLp i := by
  simp only [flatParam, PiLp.sub_apply, PiLp.add_apply, skewAct_ofLp_castSucc]
  ring

lemma flatParam_snd_last {m : ℕ} (a p : ℝ^(m + 1)) (x : ℝ^m) :
    (flatParam a p x).2.ofLp (Fin.last m) =
      (p.ofLp (Fin.last m) + a.ofLp (Fin.last m)) -
        ∑ i : Fin m, (p.ofLp i.castSucc - a.ofLp i.castSucc) * x.ofLp i := by
  simp only [flatParam, PiLp.sub_apply, PiLp.add_apply, skewAct_ofLp_last]

/-- The coordinate vector in `Fin (m + (m + 1)) → ℝ` of a point `z ∈ ℝ^m × ℝ^(m + 1)`. -/
def coordVec {m : ℕ} (z : ℝ^m × ℝ^(m + 1)) : Fin (m + (m + 1)) → ℝ :=
  Fin.addCases z.1.ofLp z.2.ofLp

lemma coordVec_injective (m : ℕ) : Function.Injective (@coordVec m) := by
  intro z₁ z₂ h
  ext i
  · have hi := congr_fun h (Fin.castAdd (m + 1) i)
    simpa [coordVec] using hi
  · have hi := congr_fun h (Fin.natAdd m i)
    simpa [coordVec] using hi

/-- Every coordinate of `coordVec (flatParam a p (WithLp.toLp 2 x))` is an affine-linear
polynomial in `x : Fin m → ℝ`, hence belongs to `polySpan m 1`. -/
lemma coordVec_flatParam_mem_polySpan {m : ℕ} (a p : ℝ^(m + 1)) (idx : Fin (m + (m + 1))) :
    (fun x : Fin m → ℝ ↦ coordVec (flatParam a p (WithLp.toLp 2 x)) idx) ∈ polySpan m 1 := by
  classical
  refine Fin.addCases (fun i : Fin m ↦ ?_) (fun j : Fin (m + 1) ↦ ?_) idx
  · simp only [coordVec, Fin.addCases_left, flatParam]
    have heq : (fun x : Fin m → ℝ ↦ x i) = spaceMonom (Pi.single i 1) := by
      ext x
      simp only [spaceMonom]
      rw [Finset.prod_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [heq]
    refine Submodule.subset_span ⟨Pi.single i 1, ?_, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [coordVec, Fin.addCases_right]
    refine Fin.lastCases ?_ (fun i : Fin m ↦ ?_) j
    · have hfn : (fun x : Fin m → ℝ ↦ (flatParam a p (WithLp.toLp 2 x)).2.ofLp (Fin.last m)) =
          (p.ofLp (Fin.last m) + a.ofLp (Fin.last m)) • (1 : (Fin m → ℝ) → ℝ) -
            ∑ i : Fin m, (p.ofLp i.castSucc - a.ofLp i.castSucc) • spaceMonom (Pi.single i 1) := by
        ext x
        rw [flatParam_snd_last]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
          Finset.sum_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [spaceMonom]
        rw [Finset.prod_eq_single i]
        · simp [Pi.single_eq_same]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hfn]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (one_mem_polySpan m 1)) ?_
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨Pi.single i 1, ?_, rfl⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · have hfn : (fun x : Fin m → ℝ ↦ (flatParam a p (WithLp.toLp 2 x)).2.ofLp i.castSucc) =
          (p.ofLp i.castSucc + a.ofLp i.castSucc) • (1 : (Fin m → ℝ) → ℝ) +
            (p.ofLp (Fin.last m) - a.ofLp (Fin.last m)) • spaceMonom (Pi.single i 1) := by
        ext x
        rw [flatParam_snd_castSucc]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one, spaceMonom]
        congr 1
        rw [Finset.prod_eq_single i]
        · simp [Pi.single_eq_same]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hfn]
      refine Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem_polySpan m 1))
        (Submodule.smul_mem _ _ ?_)
      refine Submodule.subset_span ⟨Pi.single i 1, ?_, rfl⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi

/-- General composition lemma: if `φ : Fin N → (Fin m → ℝ) → ℝ` has `φ j ∈ polySpan m 1` for all `j`,
then for any `g ∈ polySpan N k`, `x ↦ g (fun j ↦ φ j x)` belongs to `polySpan m k`. -/
lemma comp_mem_polySpan {N m k : ℕ} (φ : Fin N → (Fin m → ℝ) → ℝ)
    (hφ : ∀ j : Fin N, φ j ∈ polySpan m 1) {g : (Fin N → ℝ) → ℝ} (hg : g ∈ polySpan N k) :
    (fun x : Fin m → ℝ ↦ g (fun j ↦ φ j x)) ∈ polySpan m k := by
  let compLinear : ((Fin N → ℝ) → ℝ) →ₗ[ℝ] ((Fin m → ℝ) → ℝ) :=
    { toFun := fun f x ↦ f (fun j ↦ φ j x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change compLinear g ∈ polySpan m k
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨α, hα, rfl⟩
    have hpow : ∀ j : Fin N, (φ j) ^ (α j) ∈ polySpan m (α j) := by
      intro j
      induction α j with
      | zero => simpa using one_mem_polySpan m 0
      | succ n ih =>
        rw [pow_succ]
        simpa [Nat.add_comm] using polySpan_mul ih (hφ j)
    have hprod := polySpan_prod Finset.univ α (fun j ↦ (φ j) ^ (α j)) (fun j _ ↦ hpow j)
    have heq : compLinear (spaceMonom α) = ∏ j : Fin N, (φ j) ^ (α j) := by
      ext x
      simp [compLinear, spaceMonom]
    rw [heq]
    exact polySpan_mono hα hprod
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro f₁ f₂ _ _ hf₁ hf₂; rw [map_add]; exact Submodule.add_mem _ hf₁ hf₂
  · intro c f₁ _ hf₁; rw [map_smul]; exact Submodule.smul_mem _ c hf₁

/-- Pulling back any polynomial `g ∈ polySpan (m + (m + 1)) k` along `flatParam a p` yields a
polynomial in `polySpan m k`. -/
lemma flatPullback_mem_polySpan {m k : ℕ} (a p : ℝ^(m + 1))
    {g : (Fin (m + (m + 1)) → ℝ) → ℝ} (hg : g ∈ polySpan (m + (m + 1)) k) :
    (fun x : Fin m → ℝ ↦ g (coordVec (flatParam a p (WithLp.toLp 2 x)))) ∈ polySpan m k :=
  comp_mem_polySpan (fun idx x ↦ coordVec (flatParam a p (WithLp.toLp 2 x)) idx)
    (coordVec_flatParam_mem_polySpan a p) hg

/-- **Flat Sign-Cell Bound**: For any family of ambient polynomials `g c ∈ polySpan (m + (m + 1)) (d c)`
with `∑ c ∈ s, d c ≤ D`, any `(d - 1)`-flat `Flat a p` visits at most `(2 * D + 1) ^ m` open sign
cells of `g`. -/
theorem card_flat_open_sign_cells_le {ι : Type*} {m D : ℕ}
    (s : Finset ι) (d : ι → ℕ) (g : ι → (Fin (m + (m + 1)) → ℝ) → ℝ)
    (hg : ∀ c ∈ s, g c ∈ polySpan (m + (m + 1)) (d c))
    (hD : ∑ c ∈ s, d c ≤ D) (a p : ℝ^(m + 1))
    (W : Finset (ℝ^m × ℝ^(m + 1)))
    (hW_flat : ∀ z ∈ W, z ∈ Flat a p)
    (hnz : ∀ z ∈ W, ∀ c ∈ s, g c (coordVec z) ≠ 0)
    (hsep : ∀ z₁ ∈ W, ∀ z₂ ∈ W,
      (∀ c ∈ s, (0 < g c (coordVec z₁) ↔ 0 < g c (coordVec z₂))) → z₁ = z₂) :
    #W ≤ (2 * D + 1) ^ m := by
  classical
  let φ : ℝ^m × ℝ^(m + 1) → (Fin m → ℝ) := fun z ↦ z.1.ofLp
  have hφ_eq : ∀ z ∈ W, flatParam a p (WithLp.toLp 2 (φ z)) = z := by
    intro z hz
    have hfl := mem_flat_iff.mp (hW_flat z hz)
    exact Prod.ext rfl hfl.symm
  have hinj : Set.InjOn φ W := by
    intro z₁ hz₁ z₂ hz₂ h
    rw [← hφ_eq z₁ hz₁, ← hφ_eq z₂ hz₂, h]
  rw [← Finset.card_image_of_injOn hinj]
  let h : ι → (Fin m → ℝ) → ℝ := fun c x ↦ g c (coordVec (flatParam a p (WithLp.toLp 2 x)))
  refine card_sign_cells_le_pow s d h (fun c hc ↦ flatPullback_mem_polySpan a p (hg c hc)) hD
    (W.image φ) ?_ ?_
  · intro x hx c hc
    rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
    dsimp [h]
    rw [hφ_eq z hz]
    exact hnz z hz c hc
  · intro x₁ hx₁ x₂ hx₂ hsign
    rcases Finset.mem_image.mp hx₁ with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨z₂, hz₂, rfl⟩
    congr 1
    refine hsep z₁ hz₁ z₂ hz₂ fun c hc ↦ ?_
    have hc_sign := hsign c hc
    dsimp [h] at hc_sign
    rwa [hφ_eq z₁ hz₁, hφ_eq z₂ hz₂] at hc_sign

/-
## Section 3: Iterated Cube-Monomial Ham Sandwich Bisection and Cellular Incidence Sum
-/

open Classical in
/-- The open sign cell of `Z` corresponding to sign pattern `σ : Fin r → Bool`. -/
noncomputable def signCell {α : Type*} {A r : ℕ} (Z : Finset α) (coord : α → (Fin A → ℝ))
    (g : Fin r → (Fin A → ℝ) → ℝ) (σ : Fin r → Bool) : Finset α :=
  Z.filter (fun z ↦ ∀ s : Fin r, if σ s then 0 < g s (coord z) else g s (coord z) < 0)

open Classical in
/-- The wall (zero-locus) subset of `Z` where at least one `g s` vanishes. -/
noncomputable def wallPoints {α : Type*} {A r : ℕ} (Z : Finset α) (coord : α → (Fin A → ℝ))
    (g : Fin r → (Fin A → ℝ) → ℝ) : Finset α :=
  Z.filter (fun z ↦ ∃ s : Fin r, g s (coord z) = 0)

/-- Every point of `Z` lies either in `wallPoints Z coord g` or in at least one `signCell Z coord g σ`. -/
theorem card_le_card_wallPoints_add_sum_signCell {α : Type*} {A r : ℕ}
    (Z : Finset α) (coord : α → (Fin A → ℝ)) (g : Fin r → (Fin A → ℝ) → ℝ) :
    #Z ≤ #(wallPoints Z coord g) + ∑ σ : Fin r → Bool, #(signCell Z coord g σ) := by
  classical
  have hsub : Z ⊆ wallPoints Z coord g ∪
      Finset.univ.biUnion (fun σ : Fin r → Bool ↦ signCell Z coord g σ) := by
    intro z hz
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      wallPoints, signCell, Finset.mem_filter]
    by_cases hwall : ∃ s : Fin r, g s (coord z) = 0
    · exact Or.inl ⟨hz, hwall⟩
    · right
      refine ⟨fun s ↦ decide (0 < g s (coord z)), hz, fun s ↦ ?_⟩
      have hne : g s (coord z) ≠ 0 := fun h0 ↦ hwall ⟨s, h0⟩
      by_cases hpos : 0 < g s (coord z)
      · simp [hpos]
      · simp [hpos, lt_of_le_of_ne (le_of_not_gt hpos) hne]
  calc #Z ≤ #(wallPoints Z coord g ∪
        Finset.univ.biUnion (fun σ : Fin r → Bool ↦ signCell Z coord g σ)) :=
        Finset.card_le_card hsub
    _ ≤ #(wallPoints Z coord g) +
        #(Finset.univ.biUnion (fun σ : Fin r → Bool ↦ signCell Z coord g σ)) :=
        Finset.card_union_le _ _
    _ ≤ #(wallPoints Z coord g) + ∑ σ : Fin r → Bool, #(signCell Z coord g σ) :=
        Nat.add_le_add_left Finset.card_biUnion_le _

/-- Linear combinations of cube monomials `Fin A → Fin (E + 1)` belong to `polySpan A (A * E)`. -/
lemma sum_cube_monom_mem_polySpan {A E : ℕ} (c : (Fin A → Fin (E + 1)) → ℝ) :
    (fun x : Fin A → ℝ ↦ ∑ α : Fin A → Fin (E + 1), c α * spaceMonom (fun j ↦ (α j).1) x) ∈
      polySpan A (A * E) := by
  have hfn : (fun x : Fin A → ℝ ↦ ∑ α : Fin A → Fin (E + 1), c α * spaceMonom (fun j ↦ (α j).1) x) =
      ∑ α : Fin A → Fin (E + 1), c α • spaceMonom (fun j ↦ (α j).1) := by
    ext x
    simp [Finset.sum_apply]
  rw [hfn]
  refine Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ (c α) ?_
  refine Submodule.subset_span ⟨fun j ↦ (α j).1, ?_, rfl⟩
  calc ∑ j : Fin A, (α j).1
      ≤ ∑ _ : Fin A, E := Finset.sum_le_sum fun j _ ↦ Nat.le_of_lt_succ (α j).2
    _ = A * E := by simp

/-- For `0 < A` and `E = 2 ^ (s / A + 1)`, the number of cube monomials `(E + 1) ^ A` strictly
exceeds `2 ^ s`. -/
lemma two_pow_lt_card_cube_monom {A s : ℕ} (hA : 0 < A) :
    2 ^ s < #(Finset.univ : Finset (Fin A → Fin (2 ^ (s / A + 1) + 1))) := by
  have hlt : s < A * (s / A + 1) := by
    have hdiv := Nat.div_add_mod s A
    have hmod := Nat.mod_lt s hA
    nlinarith
  calc 2 ^ s < 2 ^ (A * (s / A + 1)) := Nat.pow_lt_pow_right (by omega) hlt
    _ = (2 ^ (s / A + 1)) ^ A := by rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ (2 ^ (s / A + 1) + 1) ^ A := Nat.pow_le_pow_left (Nat.le_succ _) A
    _ = #(Finset.univ : Finset (Fin A → Fin (2 ^ (s / A + 1) + 1))) := by simp

/-- **Iterated Cube-Monomial Ham Sandwich Bisection**: Given any finite point set `Z : Finset α`,
`coord : α → (Fin A → ℝ)` (`0 < A`), and `r : ℕ`, there exist `r` non-trivial cube-monomial
polynomials `g s` of degree `≤ A * 2 ^ (s / A + 1)` such that each of the `2 ^ r` open sign cells
has size `2 ^ r * #(signCell Z coord g σ) ≤ #Z`. -/
theorem exists_iterated_cube_bisection {α : Type*} [DecidableEq α] {A : ℕ} (hA : 0 < A)
    (Z : Finset α) (coord : α → (Fin A → ℝ)) (r : ℕ) :
    ∃ c : (s : Fin r) → (Fin A → Fin (2 ^ (s.1 / A + 1) + 1)) → ℝ,
      let g : Fin r → (Fin A → ℝ) → ℝ := fun s x ↦
        ∑ μ : Fin A → Fin (2 ^ (s.1 / A + 1) + 1), c s μ * spaceMonom (fun j ↦ (μ j).1) x
      (∀ s : Fin r, ∃ μ, c s μ ≠ 0) ∧
      (∀ s : Fin r, g s ∈ polySpan A (A * 2 ^ (s.1 / A + 1))) ∧
      (∀ σ : Fin r → Bool, 2 ^ r * #(signCell Z coord g σ) ≤ #Z) := by
  classical
  induction r with
  | zero =>
    refine ⟨fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s, fun σ ↦ ?_⟩
    simp only [pow_zero, one_mul]
    exact Finset.card_filter_le _ _
  | succ r ih =>
    rcases ih with ⟨c₀, hnz₀, hspan₀, hcell₀⟩
    let g₀ : Fin r → (Fin A → ℝ) → ℝ := fun s x ↦
      ∑ μ : Fin A → Fin (2 ^ (s.1 / A + 1) + 1), c₀ s μ * spaceMonom (fun j ↦ (μ j).1) x
    let e : Fin (2 ^ r) ≃ (Fin r → Bool) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let M : Finset (Fin A → Fin (2 ^ (r / A + 1) + 1)) := Finset.univ
    have hM : 2 ^ r < #M := two_pow_lt_card_cube_monom hA
    let φ : (Fin A → Fin (2 ^ (r / A + 1) + 1)) → α → ℝ :=
      fun μ z ↦ spaceMonom (fun j ↦ (μ j).1) (coord z)
    let V : Fin (2 ^ r) → Finset α := fun j ↦ signCell Z coord g₀ (e j)
    obtain ⟨cr, ⟨μ₀, _, hμ₀_ne⟩, hbisect⟩ := exists_ham_sandwich_finset M hM φ V
    let c : (s : Fin (r + 1)) → (Fin A → Fin (2 ^ (s.1 / A + 1) + 1)) → ℝ :=
      Fin.lastCases cr (fun s ↦ c₀ s)
    let g : Fin (r + 1) → (Fin A → ℝ) → ℝ := fun s x ↦
      ∑ μ : Fin A → Fin (2 ^ (s.1 / A + 1) + 1), c s μ * spaceMonom (fun j ↦ (μ j).1) x
    refine ⟨c, ?_, ?_, ?_⟩
    · intro s
      refine Fin.lastCases ?_ (fun s₀ ↦ ?_) s
      · simpa [c] using ⟨μ₀, hμ₀_ne⟩
      · simpa [c] using hnz₀ s₀
    · intro s
      exact sum_cube_monom_mem_polySpan (c s)
    · intro σ
      let σ₀ : Fin r → Bool := fun s ↦ σ s.castSucc
      let j : Fin (2 ^ r) := e.symm σ₀
      have hej : e j = σ₀ := e.apply_symm_apply σ₀
      have hsub : signCell Z coord g σ ⊆
          (V j).filter (fun z ↦ if σ (Fin.last r) then
            0 < ∑ μ ∈ M, cr μ * φ μ z else ∑ μ ∈ M, cr μ * φ μ z < 0) := by
        intro z hz
        simp only [signCell, V, hej, Finset.mem_filter] at hz ⊢
        refine ⟨⟨hz.1, fun s ↦ ?_⟩, ?_⟩
        · have hs := hz.2 s.castSucc
          simpa [g, c, g₀, σ₀] using hs
        · have hlast := hz.2 (Fin.last r)
          simpa [g, c, M, φ] using hlast
      have hcard_le : 2 * #(signCell Z coord g σ) ≤ #(V j) := by
        refine (Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)).trans ?_
        by_cases hlast : σ (Fin.last r) = true
        · simpa [hlast] using (hbisect j).1
        · have hfalse : σ (Fin.last r) = false := Bool.eq_false_iff.mpr hlast
          simpa [hfalse] using (hbisect j).2
      calc 2 ^ (r + 1) * #(signCell Z coord g σ)
          = 2 ^ r * (2 * #(signCell Z coord g σ)) := by ring
        _ ≤ 2 ^ r * #(V j) := Nat.mul_le_mul_left (2 ^ r) hcard_le
        _ ≤ #Z := by
          dsimp [V]
          rw [hej]
          exact hcell₀ σ₀

open Classical in
/-- The subset of flats in `F` that contain at least one point of `signCell Z coordVec g σ`. -/
noncomputable def cellFlats {m r : ℕ} (F : Finset (ℝ^(m + 1) × ℝ^(m + 1)))
    (Z : Finset (ℝ^m × ℝ^(m + 1))) (g : Fin r → (Fin (m + (m + 1)) → ℝ) → ℝ)
    (σ : Fin r → Bool) : Finset (ℝ^(m + 1) × ℝ^(m + 1)) :=
  F.filter (fun f ↦ ((signCell Z coordVec g σ).filter (fun z ↦ z ∈ Flat f.1 f.2)).Nonempty)

open Classical in
/-- Every point `z ∈ signCell Z coordVec g σ` has the exact same flat-incidence richness in
`cellFlats F Z g σ` as in `F`. -/
lemma card_cellFlats_through_eq {m r : ℕ} (F : Finset (ℝ^(m + 1) × ℝ^(m + 1)))
    (Z : Finset (ℝ^m × ℝ^(m + 1))) (g : Fin r → (Fin (m + (m + 1)) → ℝ) → ℝ)
    (σ : Fin r → Bool) {z : ℝ^m × ℝ^(m + 1)} (hz : z ∈ signCell Z coordVec g σ) :
    #{f ∈ cellFlats F Z g σ | z ∈ Flat f.1 f.2} = #{f ∈ F | z ∈ Flat f.1 f.2} := by
  congr 1
  ext f
  simp only [cellFlats, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hf, _⟩, hfl⟩
    exact ⟨hf, hfl⟩
  · rintro ⟨hf, hfl⟩
    refine ⟨⟨hf, ⟨z, Finset.mem_filter.mpr ⟨hz, hfl⟩⟩⟩, hfl⟩

/-- **Cellular Incidence Sum Bound**: Summing `#(cellFlats F Z g σ)` over all `2 ^ r` sign patterns
`σ : Fin r → Bool` is bounded by `(2 * D + 1) ^ m * #F`. -/
theorem sum_card_cellFlats_le {m r D : ℕ} (F : Finset (ℝ^(m + 1) × ℝ^(m + 1)))
    (Z : Finset (ℝ^m × ℝ^(m + 1))) (d : Fin r → ℕ) (g : Fin r → (Fin (m + (m + 1)) → ℝ) → ℝ)
    (hg : ∀ s : Fin r, g s ∈ polySpan (m + (m + 1)) (d s))
    (hD : ∑ s : Fin r, d s ≤ D) :
    ∑ σ : Fin r → Bool, #(cellFlats F Z g σ) ≤ (2 * D + 1) ^ m * #F := by
  classical
  let P_inc : Finset ((Fin r → Bool) × (ℝ^(m + 1) × ℝ^(m + 1))) :=
    (Finset.univ ×ˢ F).filter (fun q ↦ q.2 ∈ cellFlats F Z g q.1)
  have hsum1 : ∑ σ : Fin r → Bool, #(cellFlats F Z g σ) = #P_inc := by
    have hmaps : ∀ q ∈ P_inc, q.1 ∈ (Finset.univ : Finset (Fin r → Bool)) :=
      fun _ _ ↦ Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have heq : cellFlats F Z g σ = (P_inc.filter (fun q ↦ q.1 = σ)).image Prod.snd := by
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
  have hsum2 : #P_inc ≤ ∑ f ∈ F, (2 * D + 1) ^ m := by
    have hmaps : ∀ q ∈ P_inc, q.2 ∈ F :=
      fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_le_sum fun f hf ↦ ?_
    let S_f : Finset (Fin r → Bool) :=
      Finset.univ.filter (fun σ ↦ f ∈ cellFlats F Z g σ)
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
    have hchoose : ∀ σ ∈ S_f, ∃ z ∈ signCell Z coordVec g σ, z ∈ Flat f.1 f.2 := by
      intro σ hσ
      simp only [S_f, cellFlats, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases hσ.2 with ⟨z, hz⟩
      exact ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
    choose w hw_cell hw_flat using hchoose
    let W : Finset (ℝ^m × ℝ^(m + 1)) := S_f.attach.image (fun σ ↦ w σ.1 σ.2)
    have hsign_of_mem : ∀ σ : S_f, ∀ s : Fin r,
        (0 < g s (coordVec (w σ.1 σ.2)) ↔ σ.1 s = true) ∧ g s (coordVec (w σ.1 σ.2)) ≠ 0 := by
      intro σ s
      have hz := (Finset.mem_filter.mp (hw_cell σ.1 σ.2)).2 s
      cases hσs : σ.1 s
      · rw [hσs, if_neg Bool.false_ne_true] at hz
        exact ⟨⟨fun hpos ↦ absurd hpos (not_lt_of_gt hz), fun h ↦ absurd h Bool.false_ne_true⟩,
          ne_of_lt hz⟩
      · rw [hσs, if_pos rfl] at hz
        exact ⟨⟨fun _ ↦ rfl, fun _ ↦ hz⟩, ne_of_gt hz⟩
    have hinj : Set.InjOn (fun σ : S_f ↦ w σ.1 σ.2) S_f.attach := by
      intro σ₁ _ σ₂ _ hw_eq
      dsimp at hw_eq
      ext s
      rw [Bool.eq_iff_iff, ← (hsign_of_mem σ₁ s).1, ← (hsign_of_mem σ₂ s).1, hw_eq]
    have hcard_W : #S_f = #W := by
      rw [← Finset.card_attach, ← Finset.card_image_of_injOn hinj]
    rw [hcard_W]
    refine card_flat_open_sign_cells_le Finset.univ d g (fun s _ ↦ hg s) hD f.1 f.2 W ?_ ?_ ?_
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨σ, _, rfl⟩
      exact hw_flat σ.1 σ.2
    · intro z hz s _
      rcases Finset.mem_image.mp hz with ⟨σ, _, rfl⟩
      exact (hsign_of_mem σ s).2
    · intro z₁ hz₁ z₂ hz₂ hsep
      rcases Finset.mem_image.mp hz₁ with ⟨σ₁, _, rfl⟩
      rcases Finset.mem_image.mp hz₂ with ⟨σ₂, _, rfl⟩
      congr 1
      ext s
      rw [Bool.eq_iff_iff, ← (hsign_of_mem σ₁ s).1, ← (hsign_of_mem σ₂ s).1]
      exact hsep s (Finset.mem_univ s)
  rw [hsum1]
  refine hsum2.trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- **Combined Heavy/Light Cellular Sum Inequality**: Splits all `2 ^ r` open sign cells into
light cells (bounded directly via Dual $K_{2,2}$-freeness `#Z_σ * k ≤ 2 * #F_σ`) and heavy cells
(`k ^ 2 ≤ 2 * #F_σ`, bounded via the inductive hypothesis and `sum_cells_le_of_rpow_bound`). -/
theorem sum_signCell_le_of_heavy_ind {m r D k : ℕ} {P : Finset (ℝ^(m + 1))}
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    {F : Finset (ℝ^(m + 1) × ℝ^(m + 1))} (hF : F ⊆ P ×ˢ P) (hk : 1 ≤ k)
    (Z : Finset (ℝ^m × ℝ^(m + 1))) (hZ : ∀ z ∈ Z, k ≤ #{f ∈ F | z ∈ Flat f.1 f.2})
    (d : Fin r → ℕ) (g : Fin r → (Fin (m + (m + 1)) → ℝ) → ℝ)
    (hg : ∀ s : Fin r, g s ∈ polySpan (m + (m + 1)) (d s)) (hD : ∑ s : Fin r, d s ≤ D)
    (hbisect : ∀ σ : Fin r → Bool, 2 ^ r * #(signCell Z coordVec g σ) ≤ #Z)
    {K γ : ℝ} (hK0 : 0 ≤ K) (hγ : 1 < γ)
    (hind : ∀ σ : Fin r → Bool, k ^ 2 ≤ 2 * #(cellFlats F Z g σ) →
      (#(signCell Z coordVec g σ) : ℝ) ≤ K * (#(cellFlats F Z g σ) : ℝ) ^ γ) :
    (∑ σ : Fin r → Bool, (#(signCell Z coordVec g σ) : ℝ)) ≤
      2 * ((2 * D + 1 : ℝ) ^ m * (#F : ℝ)) / (k : ℝ) +
        ((#Z : ℝ) / (2 : ℝ) ^ r) ^ (1 - 1 / γ) * K ^ (1 / γ) *
          ((2 * D + 1 : ℝ) ^ m * (#F : ℝ)) := by
  let M : (Fin r → Bool) → ℝ := fun σ ↦ (#(signCell Z coordVec g σ) : ℝ)
  let N : (Fin r → Bool) → ℝ := fun σ ↦ (#(cellFlats F Z g σ) : ℝ)
  let L : Finset (Fin r → Bool) :=
    Finset.univ.filter (fun σ ↦ #(signCell Z coordVec g σ) * k ≤ 2 * #(cellFlats F Z g σ))
  let H : Finset (Fin r → Bool) :=
    Finset.univ.filter (fun σ ↦ ¬(#(signCell Z coordVec g σ) * k ≤ 2 * #(cellFlats F Z g σ)))
  have hsplit : (∑ σ : Fin r → Bool, M σ) = (∑ σ ∈ L, M σ) + (∑ σ ∈ H, M σ) := by
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun σ ↦ #(signCell Z coordVec g σ) * k ≤ 2 * #(cellFlats F Z g σ)) M).symm
  have hsum_all : (∑ σ : Fin r → Bool, N σ) ≤ (2 * D + 1 : ℝ) ^ m * (#F : ℝ) := by
    dsimp [N]
    exact_mod_cast sum_card_cellFlats_le F Z d g hg hD
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hL_bound : (∑ σ ∈ L, M σ) ≤ 2 * ((2 * D + 1 : ℝ) ^ m * (#F : ℝ)) / (k : ℝ) := by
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
        ≤ (2 / (k : ℝ)) * ((2 * D + 1 : ℝ) ^ m * (#F : ℝ)) :=
          hsum_L.trans (mul_le_mul_of_nonneg_left hsum_all (by positivity))
      _ = 2 * ((2 * D + 1 : ℝ) ^ m * (#F : ℝ)) / (k : ℝ) := by ring
  have hH_bound : (∑ σ ∈ H, M σ) ≤
      ((#Z : ℝ) / (2 : ℝ) ^ r) ^ (1 - 1 / γ) * K ^ (1 / γ) *
        ((2 * D + 1 : ℝ) ^ m * (#F : ℝ)) := by
    have hM_max : ∀ σ ∈ H, M σ ≤ (#Z : ℝ) / (2 : ℝ) ^ r := by
      intro σ _
      rw [le_div_iff₀ (by positivity)]
      rw [mul_comm]
      dsimp [M]
      exact_mod_cast hbisect σ
    have hMN : ∀ σ ∈ H, M σ ≤ K * (N σ) ^ γ := by
      intro σ hσ
      have hnot : ¬(#(signCell Z coordVec g σ) * k ≤ 2 * #(cellFlats F Z g σ)) :=
        (Finset.mem_filter.mp hσ).2
      have hFσ_sub : cellFlats F Z g σ ⊆ P ×ˢ P :=
        (Finset.filter_subset _ F).trans hF
      have hZσ_rich : ∀ z ∈ signCell Z coordVec g σ,
          k ≤ #{f ∈ cellFlats F Z g σ | z ∈ Flat f.1 f.2} := by
        intro z hz
        rw [card_cellFlats_through_eq F Z g σ hz]
        exact hZ z (Finset.mem_filter.mp hz).1
      rcases card_rich_finset_mul_le_two_mul_or_sq_le hgen hFσ_sub (signCell Z coordVec g σ)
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

end Erdos1083
