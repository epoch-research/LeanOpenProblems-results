import Submission.SeamUniform

/-! # Actual representatives for joint signatures

Only the signatures indexed by `I k` are compared. Neither the whole index type nor the
signature alphabet needs to be finite. -/

open Filter Finset
open scoped BigOperators

namespace Erdos66.Seam

variable {α J S : Type*} [DecidableEq S]

/-- Select one actual target per realized joint signature. The full Cartesian product is
only used to count; tuples not realized on `T` need no representatives. -/
theorem exists_finset_signature_cover (T : Finset α) (I : Finset J) (σ : J → α → S) :
    ∃ H : Finset α, H ⊆ T ∧ H.card ≤ ∏ j ∈ I, (T.image (σ j)).card ∧
      ∀ n ∈ T, ∃ i ∈ H, ∀ j ∈ I, σ j n = σ j i := by
  classical
  let f (n : α) (j : J) (_ : j ∈ I) := σ j n
  obtain ⟨H, hHT, hinj, himg⟩ := exists_subset_injOn_image_eq_of_surjOn
    (T : Set α) (T.image f) (fun _ hy => mem_image.mp hy)
  refine ⟨H, hHT, ?_, ?_⟩
  · calc
      H.card = (T.image f).card := by rw [← himg, card_image_of_injOn hinj]
      _ ≤ (I.pi fun j => T.image (σ j)).card := by
        apply card_le_card
        intro y hy
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hy
        exact mem_pi.mpr fun j _ => mem_image_of_mem (σ j) hn
      _ = _ := card_pi ..
  · intro n hn
    have hy : f n ∈ H.image f := himg.symm ▸ mem_image_of_mem f hn
    obtain ⟨i, hi, he⟩ := mem_image.mp hy
    exact ⟨i, hi, fun j hj => congrFun (congrFun he.symm j) hj⟩

/-- A single eventual bound for *all* coordinates of the current block. -/
def UniformSignatureSubexp (T : ℕ → Finset α) (I : ℕ → Finset J)
    (σ : ℕ → J → α → S) (u : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ j ∈ I k,
    (((T k).image (σ k j)).card : ℝ) ≤ Real.exp (η * u k)

/-- For boundedly many coordinates, coordinatewise uniform subexponential bounds give a
subexponential cover. Eventual nonnegativity of the scale allows empty coordinate sets:
their empty product is one, not zero. -/
theorem exists_signature_cover (T : ℕ → Finset α) (I : ℕ → Finset J)
    (σ : ℕ → J → α → S) (u : ℕ → ℝ) (L : ℕ) (hu : ∀ᶠ k in atTop, 0 ≤ u k)
    (hL : ∀ k, (I k).card ≤ L) (hσ : UniformSignatureSubexp T I σ u) :
    ∃ H : ℕ → Finset α, (∀ k, H k ⊆ T k) ∧
      (∀ k, (H k).card ≤ ∏ j ∈ I k, ((T k).image (σ k j)).card) ∧ Subexp H u ∧
      ∀ k n, n ∈ T k → ∃ i ∈ H k, ∀ j ∈ I k, σ k j n = σ k j i := by
  choose H hsub hcard hcover using fun k => exists_finset_signature_cover (T k) (I k) (σ k)
  refine ⟨H, hsub, hcard, ?_, hcover⟩
  intro η hη
  let δ := η / ((L : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [hu, hσ δ hδ] with k huk hk
  have hc : ((I k).card : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast (hL k).trans (Nat.le_succ L)
  calc
    ((H k).card : ℝ) ≤ ∏ j ∈ I k, (((T k).image (σ k j)).card : ℝ) := by exact_mod_cast hcard k
    _ ≤ ∏ _j ∈ I k, Real.exp (δ * u k) := prod_le_prod (fun _ _ => Nat.cast_nonneg _) hk
    _ = Real.exp ((I k).card * (δ * u k)) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ Real.exp (((L : ℝ) + 1) * (δ * u k)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (mul_nonneg hδ.le huk))
    _ = Real.exp (η * u k) := by rw [← mul_assoc, show ((L : ℝ) + 1) * δ = η by dsimp [δ]; field_simp]

/-- If `T (b n)` contains every target `n`, representatives can be required to have the
same block, even if `T k` is only an overestimate of the fiber of `b`. -/
theorem exists_block_signature_cover (b : α → ℕ) (T : ℕ → Finset α) (I : ℕ → Finset J)
    (σ : ℕ → J → α → S) (u : ℕ → ℝ) (L : ℕ) (hT : ∀ n, n ∈ T (b n))
    (hu : ∀ᶠ k in atTop, 0 ≤ u k) (hL : ∀ k, (I k).card ≤ L)
    (hσ : UniformSignatureSubexp T I σ u) :
    ∃ H : ℕ → Finset α, (∀ k, H k ⊆ (T k).filter (fun i => b i = k)) ∧
      (∀ k, (H k).card ≤ ∏ j ∈ I k, ((T k).image (σ k j)).card) ∧ Subexp H u ∧
      ∀ n, ∃ i ∈ H (b n), b i = b n ∧ ∀ j ∈ I (b n), σ (b n) j n = σ (b n) j i := by
  let R k := (T k).filter (fun i => b i = k)
  have hcard k j : ((R k).image (σ k j)).card ≤ ((T k).image (σ k j)).card :=
    card_le_card (image_subset_image (filter_subset _ _))
  obtain ⟨H, hsub, hc, hH, hcov⟩ := exists_signature_cover R I σ u L hu hL fun η hη =>
    (hσ η hη).mono fun k hk j hj => (Nat.cast_le.mpr (hcard k j)).trans (hk j hj)
  refine ⟨H, hsub, fun k => (hc k).trans (prod_le_prod' fun j _ => hcard k j), hH, ?_⟩
  intro n
  obtain ⟨i, hi, he⟩ := hcov (b n) n (mem_filter.mpr ⟨hT n, rfl⟩)
  exact ⟨i, hi, (mem_filter.mp (hsub _ hi)).2, he⟩

end Erdos66.Seam
