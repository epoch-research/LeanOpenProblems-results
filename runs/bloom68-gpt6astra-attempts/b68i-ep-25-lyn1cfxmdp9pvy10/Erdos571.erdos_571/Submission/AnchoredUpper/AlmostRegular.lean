import Submission.AnchoredUpper.Selection
import Submission.AnchoredUpper.Auxiliary

/-! # The upper transfer on almost-regular hosts -/

namespace Erdos571Proof
namespace AnchoredUpper

open SimpleGraph
open scoped BigOperators

universe u v

/-- All combinatorial steps of the transfer, uniformly over finite hosts.
The constants are independent of the host order and degrees. -/
theorem almost_regular_bound {A : Type v} [Fintype A]
    (J : SimpleGraph A) (c : J.Coloring Bool) (hconn : J.Connected)
    {k : ℕ} (hk : 1 ≤ k) {γ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 < C)
    (hupper : ∀ n : ℕ, (extremalNumber n J : ℝ) ≤ C * (n : ℝ) ^ γ)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ (δ₀ : ℕ) (B : ℝ), 1 ≤ δ₀ ∧ 0 < B ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (D δ : ℕ), δ₀ ≤ δ →
        (∀ v, δ ≤ G.degree v) → (∀ v, G.degree v ≤ D) →
        (D : ℝ) ≤ K * (δ : ℝ) → (¬ AnchoredGraph.Q J c k ⊑ G) →
        (δ : ℝ) ^ ((k : ℝ) + 2 - γ) ≤ B * (Fintype.card V : ℝ) := by
  classical
  let η := scarcityEpsilon k K
  obtain ⟨hη, hη1, hsmall⟩ := scarcityEpsilon_spec k K hK
  obtain ⟨f, δh, hf, hmono, hδh, hscarce⟩ := exists_scarcity_thresholds.{u} k
    (Fintype.card A + 1) (Fintype.card A + 1) (by omega) (by omega) K η hK hη hη1
  let b : ℝ := (2 : ℝ) ^ (k + 3) * ((k + 3 : ℕ) : ℝ) ^ (k + 3) * (packingBudget f k : ℝ)
  have hbudget : 1 ≤ packingBudget f k := by
    have hh : 1 ≤ f k := by rw [← hf]; exact hmono hk
    exact hh.trans (Nat.le_add_right _ _)
  have hb : 0 < b := by
    have : (0 : ℝ) < packingBudget f k := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hbudget)
    dsimp [b]
    positivity
  let B : ℝ := b * C * (2 * K) ^ γ
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨max δh (2 * (k + 2)), B, hδh.trans (le_max_left _ _), hB, ?_⟩
  intro V instV instN G instG D δ hδ₀ hδ hD hreg hfree
  have hscarce' := hscarce G D δ ((le_max_left _ _).trans hδ₀) hδ hD hreg
    (fun h => hfree ((q_in_complete J c k).trans h))
  have hclean := many_clean_paths f k D δ K η hK hη.le hδ hD hreg
    ((le_max_right _ _).trans hδ₀) hsmall (fun l hl hk => (hscarce' l hl hk).le)
  obtain ⟨color, x, y, T, hx, hy, hcolor, hpair, hselect⟩ :=
    select_private_paths (G := G) f hf.ge (by omega : 0 < k)
  have hT := packed_card_bound J c hconn (by omega : 0 < k) hγ hC.le hupper
    color x y T hx hy hcolor hpair D hD hfree
  have hTR : (T.card : ℝ) ≤ C * (2 * K) ^ γ * (δ : ℝ) ^ γ := by
    calc
      _ ≤ C * (2 * (D : ℝ)) ^ γ := hT
      _ ≤ C * ((2 * K) * (δ : ℝ)) ^ γ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by nlinarith [hreg]) hγ) hC.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have hselectR : (Nat.card {p : Path G (k + 2) // Clean f k p} : ℝ) ≤
      ((k + 3 : ℕ) : ℝ) ^ (k + 3) * (Fintype.card V : ℝ) ^ 2 *
        (packingBudget f k : ℝ) * (T.card : ℝ) := by exact_mod_cast hselect
  have hcount : (Fintype.card V : ℝ) * (δ : ℝ) ^ (k + 2) ≤
      (Fintype.card V : ℝ) * (b * (Fintype.card V : ℝ) * (T.card : ℝ)) := by
    calc
      _ ≤ (2 : ℝ) ^ (k + 3) * (Nat.card {p : Path G (k + 2) // Clean f k p} : ℝ) := hclean
      _ ≤ (2 : ℝ) ^ (k + 3) * (((k + 3 : ℕ) : ℝ) ^ (k + 3) *
          (Fintype.card V : ℝ) ^ 2 * (packingBudget f k : ℝ) * (T.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hselectR (by positivity)
      _ = _ := by dsimp [b]; ring
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hcount' := (mul_le_mul_iff_right₀ hn).mp hcount
  have hfinal : (δ : ℝ) ^ (k + 2) ≤ B * (Fintype.card V : ℝ) * (δ : ℝ) ^ γ := by
    calc
      _ ≤ b * (Fintype.card V : ℝ) * (T.card : ℝ) := hcount'
      _ ≤ b * (Fintype.card V : ℝ) * (C * (2 * K) ^ γ * (δ : ℝ) ^ γ) :=
        mul_le_mul_of_nonneg_left hTR (by positivity)
      _ = _ := by dsimp [B]; ring
  have hδpos : (0 : ℝ) < δ := by
    have : 1 ≤ δ := hδh.trans ((le_max_left _ _).trans hδ₀)
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one this)
  have hpow : (δ : ℝ) ^ (k + 2) = (δ : ℝ) ^ ((k : ℝ) + 2 - γ) * (δ : ℝ) ^ γ := by
    rw [← Real.rpow_add hδpos]
    have he : (k : ℝ) + 2 - γ + γ = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [he, Real.rpow_natCast]
  rw [hpow] at hfinal
  exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hδpos γ)).mp hfinal

end AnchoredUpper
end Erdos571Proof
