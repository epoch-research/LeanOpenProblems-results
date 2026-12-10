import Submission.GraphRegularization
import Submission.ExtremalBounds

/-! # From uniform almost-regular degree bounds to global extremal bounds -/

namespace Erdos571Proof
namespace AnchoredUpper

open SimpleGraph
open scoped BigOperators

variable {A V : Type*}

/-- The elementary bound used at the finitely many exceptional orders. -/
theorem extremal_le_square (H : SimpleGraph A) (n : ℕ) : extremalNumber n H ≤ n ^ 2 := by
  classical
  have hh := (extremalNumber_le_iff (V := Fin n) H (n ^ 2)).mpr (by
    intro G instG hfree
    exact G.card_edgeFinset_le_card_choose_two.trans (by simpa using Nat.choose_le_pow n 2))
  simpa only [Fintype.card_fin] using hh

/-- An eventual positive power-law upper bound extends to all orders, including
zero. The constant is enlarged only by a finite-order term. -/
theorem upper_of_eventual (H : SimpleGraph A) {β C : ℝ} (hβ : 0 < β) (hC : 0 < C)
    (N : ℕ) (hbound : ∀ n : ℕ, N ≤ n → (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ β) :
    HasExtremalUpper H β := by
  refine ⟨C + (N : ℝ) ^ 2 + 1, by positivity, ?_⟩
  intro n
  by_cases hn : N ≤ n
  · exact (hbound n hn).trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (N : ℝ)])
      (Real.rpow_nonneg (Nat.cast_nonneg n) β))
  · have he : (extremalNumber n H : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast extremal_le_square H n
    by_cases hn0 : n = 0
    · subst n
      simpa only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), Real.zero_rpow hβ.ne', mul_zero] using he
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hpow : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ.le
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
      calc
        _ ≤ (n : ℝ) ^ 2 := he
        _ ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnN 2
        _ ≤ C + (N : ℝ) ^ 2 + 1 := by linarith
        _ ≤ (C + (N : ℝ) ^ 2 + 1) * (n : ℝ) ^ β :=
          le_mul_of_one_le_right (by positivity) hpow

/-- A large edge coefficient in a `K`-almost-regular graph gives a large
minimum-degree coefficient. A deliberately weaker handshaking bound suffices. -/
theorem minDegree_lower_of_edges [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : ℕ) (hK : 0 < K) (L ε : ℝ)
    (hreg : G.maxDegree ≤ K * G.minDegree)
    (hedges : (K : ℝ) * L * (Fintype.card V : ℝ) ^ (1 + ε) ≤ (G.edgeFinset.card : ℝ)) :
    L * (Fintype.card V : ℝ) ^ ε ≤ (G.minDegree : ℝ) := by
  have hE : G.edgeFinset.card ≤ Fintype.card V * (K * G.minDegree) := by
    calc
      _ ≤ 2 * G.edgeFinset.card := by omega
      _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _v : V, K * G.minDegree := Finset.sum_le_sum
        (fun v _ => (G.degree_le_maxDegree v).trans hreg)
      _ = _ := by simp
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hp : (Fintype.card V : ℝ) ^ (1 + ε) =
      (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ ε := by
    rw [Real.rpow_add hn, Real.rpow_one]
  apply (mul_le_mul_iff_right₀ (mul_pos hKR hn)).mp
  calc
    (K : ℝ) * (Fintype.card V : ℝ) * (L * (Fintype.card V : ℝ) ^ ε) =
        (K : ℝ) * L * (Fintype.card V : ℝ) ^ (1 + ε) := by rw [hp]; ring
    _ ≤ (G.edgeFinset.card : ℝ) := hedges
    _ ≤ (K : ℝ) * (Fintype.card V : ℝ) * (G.minDegree : ℝ) := by
      have hh : (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * ((K : ℝ) * (G.minDegree : ℝ)) := by
        exact_mod_cast hE
      nlinarith [hh]

set_option maxHeartbeats 1000000 in
/-- Uniform regularization transfers an almost-regular degree estimate to the
actual global `HasExtremalUpper` contract. Only finite hosts in universe zero
are needed, since extremal numbers are defined on `Fin n`. -/
theorem upper_of_regular_bound (H : SimpleGraph A) {a : ℝ} (ha : 1 < a)
    (hbound : ∀ K : ℕ, 0 < K → ∃ (δ₀ : ℕ) (B : ℝ), 0 < B ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        δ₀ ≤ G.minDegree → G.maxDegree ≤ K * G.minDegree → H.Free G →
        (G.minDegree : ℝ) ^ a ≤ B * (Fintype.card V : ℝ)) :
    HasExtremalUpper H (1 + 1 / a) := by
  classical
  have ha0 : 0 < a := by linarith
  let ε : ℝ := 1 / a
  have hε : 0 < ε := one_div_pos.mpr ha0
  obtain ⟨K, hK, hreg⟩ := exists_almost_regular_induced_subgraph_with_coefficient.{0} ε hε
  obtain ⟨δ₀, B, hB, hboundK⟩ := hbound K hK
  let L : ℝ := B + 1
  have hL : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  obtain ⟨m₀, hm₀⟩ := GraphRegularization.eventually_const_mul_rpow_ge hε hL (δ₀ : ℝ)
  obtain ⟨C, hC, N, hN, hregN⟩ := hreg ((K : ℝ) * L) (by positivity) m₀
  apply upper_of_eventual H (by change 0 < 1 + ε; linarith) hC N
  intro n hn
  have hmain : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], H.Free G →
      (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (1 + ε) := by
    intro G instG hfree
    by_contra hlarge
    have hlarge' : C * (Fintype.card (Fin n) : ℝ) ^ (1 + ε) ≤ (G.edgeFinset.card : ℝ) := by
      simpa only [Fintype.card_fin] using (le_of_lt (lt_of_not_ge hlarge))
    obtain ⟨s, hs, hm, he, hregular⟩ := hregN G (by simpa only [Fintype.card_fin] using hn) hlarge'
    let W := ↥(s : Set (Fin n))
    let : Nonempty W := by obtain ⟨v, hv⟩ := hs; exact ⟨⟨v, hv⟩⟩
    let Gs : SimpleGraph W := G.induce (s : Set (Fin n))
    have hcard : Fintype.card W = s.card := by simp [W]
    have hnW : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
    have he' : (K : ℝ) * L * (Fintype.card W : ℝ) ^ (1 + ε) ≤ (Gs.edgeFinset.card : ℝ) := by
      simpa only [hcard] using he
    have hreg' : Gs.maxDegree ≤ K * Gs.minDegree := hregular
    have hd := minDegree_lower_of_edges Gs K hK L ε hreg' he'
    have hcut : δ₀ ≤ Gs.minDegree := by
      have hh := (hm₀ s.card hm).trans (by simpa only [hcard] using hd)
      exact_mod_cast hh
    have hsub : Gs ⊑ G := ⟨⟨⟨Subtype.val, fun h => h⟩, Subtype.val_injective⟩⟩
    have hb := hboundK Gs hcut hreg' (fun h => hfree (h.trans hsub))
    have hLpow : L ≤ L ^ a := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL1 ha.le
    have hpow : ((Fintype.card W : ℝ) ^ ε) ^ a = (Fintype.card W : ℝ) := by
      rw [← Real.rpow_mul hnW.le]
      have heq : ε * a = 1 := by dsimp [ε]; field_simp
      rw [heq, Real.rpow_one]
    have hlower : L * (Fintype.card W : ℝ) ≤ (Gs.minDegree : ℝ) ^ a := by
      calc
        _ ≤ L ^ a * (Fintype.card W : ℝ) := mul_le_mul_of_nonneg_right hLpow hnW.le
        _ = (L * (Fintype.card W : ℝ) ^ ε) ^ a := by
          rw [Real.mul_rpow hL.le (by positivity), hpow]
        _ ≤ (Gs.minDegree : ℝ) ^ a := Real.rpow_le_rpow (by positivity) hd ha0.le
    dsimp [L] at hlower
    nlinarith
  have hh := (extremalNumber_le_iff_of_nonneg (V := Fin n) H
    (m := C * (n : ℝ) ^ (1 + ε)) (by positivity)).mpr (fun {G} _ h => hmain G h)
  simpa only [Fintype.card_fin] using hh

end AnchoredUpper
end Erdos571Proof
