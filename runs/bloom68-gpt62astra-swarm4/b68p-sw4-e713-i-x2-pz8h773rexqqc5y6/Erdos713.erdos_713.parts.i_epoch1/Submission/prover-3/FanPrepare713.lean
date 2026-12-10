import Submission.FanDeepTail713
import Submission.FanCapTrim713

/-! # Preparation of high-density fan-guest-free graphs

First delete the spines with very many disjoint detours. On what remains, the bounded-list
pruning estimate supplies the cap inequalities in every further subgraph. Since the deep-edge
coefficient is only `O(√k)` and the given density coefficient is close to `k`, this loses a
vanishing relative fraction for large `k`.
-/

open SimpleGraph Real
open scoped Classical
namespace Erdos713.FanPrepare
open FanGuest Stab
universe u

private lemma row_bound (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ζ ≤ 1 →
      (1-ζ) * sqrt (Fintype.card (AP k (extra k)) : ℝ) ≤
        2*((1-ζ/4)*(k:ℝ)) - 2*(sqrt (extra k : ℕ)/2+8001) - ζ := by
  obtain ⟨k₀,h₀⟩ := exists_nat_ge (max 1 (max (12/ζ^2) (16012/ζ)))
  refine ⟨k₀,fun k hk hζ₁ ↦ ?_⟩
  have h := h₀.trans (Nat.cast_le.mpr hk)
  have hk1 := (le_max_left ..).trans h
  have hm := (le_max_right ..).trans h
  have h₁ : 12 ≤ (k:ℝ)*ζ^2 := (div_le_iff₀ (sq_pos_of_pos hζ)).mp ((le_max_left ..).trans hm)
  have h₂ : 16012 ≤ (k:ℝ)*ζ := (div_le_iff₀ hζ).mp ((le_max_right ..).trans hm)
  have h₃ : sqrt (extra k : ℕ) ≤ ζ*k/2 := by
    apply (sqrt_le_iff).2 ⟨by positivity,?_⟩
    simp only [extra,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg k), hk1]
  have h₄ : sqrt (Fintype.card (AP k (extra k)) : ℝ) ≤ 2*(k:ℝ)+6 := by
    apply (sqrt_le_iff).2 ⟨by positivity,?_⟩
    rw [card_AP]
    simp only [extra,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have h₅ := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hζ₁)
  nlinarith only [h₅,h₃,h₂,hζ]

/-- For all sufficiently large fixed `k`, and then all sufficiently large host orders, a
near-peak `guest k`-free graph has a subgraph with the hereditary cap premise of relative
stability and with almost all the required flags. The order threshold may depend on `k`. -/
theorem prepare (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (guest k).Free G → n₀ ≤ Fintype.card V →
      (1-ζ/4)*(k:ℝ)*nr V*sqrt (nr V) ≤ G.edgeFinset.card →
      ∃ H : SimpleGraph V, H ≤ G ∧
        (1-ζ)*nr V*sqrt ((Fintype.card (AP k (extra k)):ℝ)*nr V) ≤ flags H ∧
        ∀ H' : SimpleGraph V, H' ≤ H → ∃ L : V → Finset V,
          Caps H' L (Fintype.card (AP k (extra k)):ℝ)
            (sqrt ((Fintype.card (AP k (extra k)):ℝ)*nr V)) ζ := by
  obtain ⟨k₀, hrow⟩ := row_bound ζ hζ
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨T,n₁,remove⟩ := FanDeepTail.exists_bookFree_le_eventually.{u} k (extra k) (pages k)
  have ht : pages k + 1 ≤ 2*Fintype.card (AP k (extra k)) := by
    rw [card_AP]; unfold pages extra; nlinarith
  obtain ⟨n₂,clean⟩ := FanCapTrim.exists_caps_le_eventually.{u} T k (extra k) (pages k) ζ hζ ht
  refine ⟨max n₁ n₂, ?_⟩
  intro V _ G hfree hn hdense
  obtain ⟨J,hJG,hbook,hloss⟩ := remove G hfree ((le_max_left ..).trans hn)
  have hJfree : (guest k).Free J := fun c ↦ hfree (c.trans (.of_le hJG))
  obtain ⟨H,hHJ,hf,hered⟩ := clean J hJfree hbook ((le_max_right ..).trans hn)
  refine ⟨H,hHJ.trans hJG,?_,hered⟩
  by_cases hζ₁ : ζ ≤ 1
  · rw [sqrt_mul (Nat.cast_nonneg _)]
    rw [FanBook.flags_eq_twice_card_edges J] at hf
    have hx := mul_le_mul_of_nonneg_right (hrow k hk hζ₁)
      (show 0 ≤ nr V * sqrt (nr V) by positivity)
    change (G.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + (sqrt (extra k : ℕ)/2+8001)*nr V*sqrt (nr V) at hloss
    linarith only [hx,hdense,hloss,hf]
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hζ₁))) (Nat.cast_nonneg _)) (sqrt_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
end Erdos713.FanPrepare
