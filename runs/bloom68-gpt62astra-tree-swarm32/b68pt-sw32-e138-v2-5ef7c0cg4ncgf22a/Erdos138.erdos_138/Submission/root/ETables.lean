import Submission.EProduct
import Submission.ELocal
import Submission.EShift
import Submission.EGlobal
import Submission.ENumSparse

/-! Sparse lookup tables with simultaneous local mixing and global correction bounds. -/

open Erdos138.Sparse
namespace E138
open Finset
open scoped Classical

private theorem choose_sparse_global {Y Z : Type*} [Fintype Y] [Fintype Z]
    {q k r : ℕ} (hq : 2 ≤ q) (A : Y → Finset (Z → Fin q))
    (hA : ∀ y, Fintype.card (Z → Fin q) ≤ 2*(A y).card)
    (G : Finset (Finset (Y × Z))) (hG : ∀ T ∈ G, T.card ≤ k)
    (hglob : (G.card:ℝ)*((2:ℝ)^(2*k)*(1/(q:ℝ))^r) < 1) :
    ∃ σ : Y → Z → Fin q, (∀ y, σ y ∈ A y) ∧
      ∀ T ∈ G, (T.filter (fun u ↦ (σ u.1 u.2).val = 0)).card < r := by
  classical
  letI : NeZero q := ⟨by omega⟩
  have hne (y:Y) : (A y).Nonempty := by
    apply Finset.card_pos.mp
    have hn := Fintype.card_pos (α := Z → Fin q)
    have h := hA y
    omega
  letI (y : Y) : Nonempty ↥(A y) := ⟨⟨(hne y).choose, (hne y).choose_spec⟩⟩
  let rare (x : (y:Y)→↥(A y)) (u:Y×Z) := ((x u.1).val u.2).val = 0
  obtain ⟨x, hx⟩ := exists_sparse_sets G k r (q := (q:ℝ))
    (by exact_mod_cast (show 1 ≤ q by omega)) hG rare (prob_prod_zero_le q hq A hA) hglob
  refine ⟨fun y ↦ (x y).val, fun y ↦ (x y).property, fun T hT ↦ ?_⟩
  convert hx T hT using 2
  ext; simp [rare]

theorem exists_sparse_robust {Y Z : Type*} [Fintype Y] [Fintype Z]
    (F : Y → Finset (Finset Z)) (G : Finset (Finset (Y × Z))) (q k r L : ℕ)
    (hq : 2 ≤ q) (hL : ∀ y S, S ∈ F y → L ≤ S.card) (hG : ∀ T ∈ G, T.card ≤ k)
    (hsmall : ∀ y, 4*((F y).card:ℝ)*(2:ℝ)^(-(L:ℝ)/(4*(q:ℝ))) ≤ 1/2)
    (hglob : (G.card:ℝ)*((2:ℝ)^(2*k)*(1/(q:ℝ))^r) < 1) :
    ∃ f : Y → Z → Bool,
      (∀ y S, S ∈ F y → ∀ b : Bool, S.card ≤ 16 * q * (S.filter (fun z ↦ f y z = b)).card) ∧
      ∀ T ∈ G, (T.filter fun u ↦ f u.1 u.2 = true).card < r := by
  classical
  have hs (y) := sparse_localFamily hq (F y) (hL y) (by
    refine le_trans ?_ (hsmall y)
    gcongr
    norm_num)
  choose A hA hrob using hs
  obtain ⟨σ, hmem, herr⟩ := choose_sparse_global hq A hA G hG hglob
  refine ⟨fun y z ↦ decide ((σ y z).val = 0), fun y S hS b ↦ ?_, ?_⟩
  · exact hrob y _ (hmem y) _ hS b
  · simpa using herr

theorem exists_sparse_mixed {Y Z : Type*} [Fintype Y] [Fintype Z]
    (F : Y → Finset (Finset Z)) (G : Finset (Finset (Y × Z))) (base : Y → Z → Bool)
    (q k r L : ℕ) (hq : 2 ≤ q) (hL : ∀ y S, S ∈ F y → L ≤ S.card) (hG : ∀ T ∈ G, T.card ≤ k)
    (hsmall : ∀ y, 2*((F y).card:ℝ)*(2:ℝ)^(-(L:ℝ)/(q:ℝ)) ≤ 1/2)
    (hglob : (G.card:ℝ)*((2:ℝ)^(2*k)*(1/(q:ℝ))^r) < 1) :
    ∃ f : Y → Z → Bool,
      (∀ y S, S ∈ F y → ∀ b : Bool, ∃ z ∈ S, (base y z ^^ f y z) = b) ∧
      ∀ T ∈ G, (T.filter fun u ↦ f u.1 u.2 = true).card < r := by
  classical
  let A (y:Y) := goodTabs q (base y) (F y)
  have hA y : Fintype.card (Z → Fin q) ≤ 2*(A y).card := by
    have hs := card_goodTabs_ge_half hq (base y) (F y) (hL y) <|
      le_trans (mul_le_mul_of_nonneg_left (miss_tail_dyadic L (by exact_mod_cast (show 1 ≤ q by omega))) (by positivity)) (hsmall y)
    exact_mod_cast (show (Fintype.card (Z → Fin q) : ℝ) ≤ 2*((A y).card:ℝ) by dsimp [A]; linarith)
  obtain ⟨σ, hmem, herr⟩ := choose_sparse_global hq A hA G hG hglob
  refine ⟨fun y z ↦ (σ y z).val == 0, fun y S hS b ↦ ?_, ?_⟩
  · obtain ⟨z, hz, hb⟩ := (mem_goodTabs_iff ..).mp (hmem y) S hS (!b)
    refine ⟨z, hz, ?_⟩
    change mixBit (base y) (σ y) z = b
    cases b <;> simpa using hb
  · simpa using herr

end E138
