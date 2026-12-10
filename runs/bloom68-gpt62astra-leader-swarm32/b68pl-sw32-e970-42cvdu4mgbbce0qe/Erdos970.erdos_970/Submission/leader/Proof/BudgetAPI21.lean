import Submission.Proof.MovingRows21

/-! # Additive excess-cost interface for actual prime pattern starts. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1100000
noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace Erdos970.Panel21

lemma product_cost {w : ℝ} (hw : 1 ≤ w) (cost : Shelf→ℝ) (L : List Shelf) (ρ : ℝ)
    (hh : ∀ s∈L, w^(-cost s-ρ) ≤ s.h) : w^(-(L.map cost).sum - L.length*ρ) ≤ (L.map Shelf.h).prod := by
  induction L with
  | nil => simp
  | cons s L ih =>
    have h₁ := hh s (List.mem_cons_self ..)
    have h₂ := ih (fun t ht => hh t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons,List.sum_cons,List.prod_cons,List.length_cons,Nat.cast_succ]
    rw [show -(cost s+(L.map cost).sum)-((L.length:ℝ)+1)*ρ = (-cost s-ρ) + (-(L.map cost).sum-L.length*ρ) by ring,Real.rpow_add (by linarith)]
    exact mul_le_mul h₁ h₂ (by positivity) ((Real.rpow_nonneg (by linarith) _).trans h₁)

/-- The arithmetic reason concentration only costs the SUM of the prime
bins' excess exponents (plus an arbitrarily small per-sample loss). -/
lemma affordable {w : ℝ} (hw : 1 ≤ w) {c N : ℕ} (L : List Shelf) (cost : Shelf→ℝ) (δ ρ σ t : ℝ)
    (H : Ready c 0 L) (hh : ∀ s∈L, w^(-cost s-ρ) ≤ s.h)
    (hp : ∀ s∈L, ∀p∈s.primes, w^(1+cost s-σ) ≤ (p:ℝ))
    (hs : δ+ρ+σ ≤ 1) (hprice : (L.map cost).sum+L.length*ρ+δ ≤ t) (hN : w^t ≤ N) :
    Ready c (w^δ) L ∧ w^δ ≤ NH L N := by
  have hw0 : 0<w := by linarith
  refine ⟨{ H with safe := fun s hs' p hp' => ?_ },?_⟩
  · calc
      _ ≤ w^((-cost s-ρ)+(1+cost s-σ)) := Real.rpow_le_rpow_of_exponent_le hw (by linarith)
      _ = _ := Real.rpow_add hw0 _ _
      _ ≤ _ := mul_le_mul (hh s hs') (hp s hs' p hp') (Real.rpow_nonneg hw0.le _) (H.hpos _ hs').le
  · calc
      _ ≤ w^(t+(-(L.map cost).sum-L.length*ρ)) := Real.rpow_le_rpow_of_exponent_le hw (by linarith)
      _ = _ := Real.rpow_add hw0 _ _
      _ ≤ _ := mul_le_mul hN (product_cost hw cost L ρ hh) (Real.rpow_nonneg hw0.le _) (Nat.cast_nonneg _)

/-- Any fixed polynomial rarity, no period/width/exponent preparation left:
the hypotheses use the actual affordable excess costs in a hypothetical
row. Tiny core labels yield arbitrary masks and may carry their own
arbitrary weights up to a tiny fixed power. -/
theorem affordable_catalog (m : ℕ) (δ : ℝ) (hd : 0<δ) : ∃ ε:ℝ, 0<ε ∧ ∀ R J:ℝ,
    ∀ᶠ w : ℝ in atTop, ∀ (c T : ℕ) [NeZero c] [NeZero T] (L : List Shelf) (N : ℕ)
    (A : Fin c → ∀p,Arc p) (S : Fin c→Finset ℕ) (u : Fin c→ℕ→ℝ) (lo hi : Fin T→Fin (N+1))
    (cost : Shelf→ℝ) (ρ σ t : ℝ), L.length ≤ m →
    (N+1:ℝ) ≤ w^J → (∀s∈L, ∀p∈s.primes, (p:ℝ) ≤ w^J) → c*period L ≤ T →
    Ready c 0 L → (∀ s∈L, w^(-cost s-ρ) ≤ s.h) → (∀ s∈L, ∀p∈s.primes, w^(1+cost s-σ) ≤ (p:ℝ)) →
    δ+ρ+σ ≤ 1 → (L.map cost).sum+L.length*ρ+δ ≤ t → w^t ≤ N →
    (∀x, S x ⊆ range N) → (∀ x j, j∈S x → |u x j| ≤ w^ε) →
    ((univ.filter (fun i : Fin T => NH L N/w^ε < |dev L A (cut S (lo i) (hi i)) u i|)).card:ℝ) ≤ T*w^(-R) := by
  obtain ⟨ε,he,hm⟩ := varying_catalog m δ hd
  refine ⟨ε,he,?_⟩; intro R J
  filter_upwards [hm R J,eventually_ge_atTop (1:ℝ)] with w hw h1 c T _ _ L N A S u lo hi cost ρ σ t hlen hN hQ hP H hh hp hs hprice hsize hS hu
  obtain ⟨H',hr⟩ := affordable h1 L cost δ ρ σ t H hh hp hs hprice hsize
  exact hw c T L N A S u lo hi hlen hN hQ hP H' hr hS hu

end Erdos970.Panel21
