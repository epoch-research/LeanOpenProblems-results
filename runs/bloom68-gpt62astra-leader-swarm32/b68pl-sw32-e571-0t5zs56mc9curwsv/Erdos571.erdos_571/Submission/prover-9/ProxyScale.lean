import FormalConjecturesUtil
/-! # Comparing the anchored-subdivision proxy with the old extremal bound -/
open Filter Finset SimpleGraph Asymptotics
namespace Erdos571.ProxyScale
lemma extremal_le_sq {W : Type*} (H : SimpleGraph W) (n : ℕ) :
    extremalNumber n H ≤ n^2 := by
  conv_lhs => rw [← Fintype.card_fin n]
  rw [extremalNumber_le_iff]
  intro G _ _
  exact G.card_edgeFinset_le_card_choose_two.trans (by simpa using Nat.choose_le_pow n 2)
lemma global_upper {W : Type*} (H : SimpleGraph W) {r : ℝ} (hr : 0 ≤ r)
    (hO : (fun m : ℕ ↦ (extremalNumber m H : ℝ)) =O[atTop] (fun m ↦ (m:ℝ)^r)) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, (extremalNumber m H : ℝ) ≤ B * (m:ℝ)^r := by
  obtain ⟨c,hc,hev⟩ := isBigO_iff'.mp hO
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hev
  refine ⟨max c ((m₀:ℝ)^2), lt_max_of_lt_left hc, fun m ↦ ?_⟩
  have hn : (0:ℝ) ≤ (m : ℝ)^r := Real.rpow_nonneg (by positivity) _
  by_cases hm : m₀ ≤ m
  · have h := hm₀ m hm
    simp only [Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (extremalNumber m H))] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  · rcases Nat.eq_zero_or_pos m with hzero | hpos
    · subst m
      have hz := extremal_le_sq H 0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, nonpos_iff_eq_zero] at hz
      rw [hz, Nat.cast_zero]
      positivity
    · have h1 : 1 ≤ (m : ℝ)^r := Real.one_le_rpow (by exact_mod_cast hpos) hr
      calc (extremalNumber m H : ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast extremal_le_sq H m
           _ ≤ (m₀:ℝ)^2 := by gcongr; omega
           _ ≤ max c ((m₀:ℝ)^2) := le_max_right ..
           _ ≤ _ := le_mul_of_one_le_right (hc.trans_le (le_max_left ..)).le h1
lemma proxy_threshold (k : ℕ) {u : ℝ} (hden : 0 < (k:ℝ)+1-u)
    {A B D : ℝ} (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (c₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ c₀ ≤ C ∧ ∀ (n : ℕ) (d : ℝ), 0 < n →
      C * (n:ℝ)^(((k:ℝ)+1-u)⁻¹) ≤ d →
        (A*n) * (B * (D*d)^(1+u)) < d^(k+2) := by
  let q : ℝ := (k:ℝ)+1-u
  have hq : 0 < q := hden
  let b : ℝ := A * B * D^(1+u)
  have hb : 0 < b := by positivity
  let C := max c₀ (b ^ q⁻¹ + 1)
  have hC : b^q⁻¹ < C := lt_of_lt_of_le (lt_add_one _) (le_max_right ..)
  have hC0 : 0 < C := (Real.rpow_pos_of_pos hb _).trans hC
  refine ⟨C,hC0,le_max_left ..,fun n d hn hd ↦ ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd' : 0 < d := (mul_pos hC0 (Real.rpow_pos_of_pos hn' _)).trans_le hd
  have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hb.le _) hC hq
  rw [Real.rpow_inv_rpow hb.le hq.ne'] at h1
  have h2 := Real.rpow_le_rpow (mul_nonneg hC0.le (Real.rpow_nonneg hn'.le _)) hd hq.le
  rw [Real.mul_rpow hC0.le (Real.rpow_nonneg hn'.le _), Real.rpow_inv_rpow hn'.le hq.ne'] at h2
  have h3 : b * n < d^q := (mul_lt_mul_of_pos_right h1 hn').trans_le h2
  have h4 := mul_lt_mul_of_pos_right h3 (Real.rpow_pos_of_pos hd' (1+u))
  rw [← Real.rpow_add hd', show q + (1+u) = (k+2:ℕ) by dsimp [q]; push_cast; ring, Real.rpow_natCast] at h4
  rw [Real.mul_rpow hD.le hd'.le]
  calc _ = b * n * d^(1+u) := by dsimp [b]; ring
       _ < _ := h4
open scoped Classical in
/-- The proxy graph contains the previous forbidden graph; `A,D` absorb all losses from
    palette selection, multiplicities, conflict thinning, and restricting vertex sets. -/
lemma proxy_contains {W : Type*} (H : SimpleGraph W) (k : ℕ) {u : ℝ}
    (hr : 0 ≤ 1+u) (hden : 0 < (k:ℝ)+1-u)
    (hO : (fun m : ℕ ↦ (extremalNumber m H : ℝ)) =O[atTop] (fun m ↦ (m:ℝ)^(1+u)))
    {A D : ℝ} (hA : 0 < A) (hD : 0 < D) (c₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ c₀ ≤ C ∧ ∀ (n : ℕ) (d : ℝ), 0 < n →
      C * (n:ℝ)^(((k:ℝ)+1-u)⁻¹) ≤ d → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        (Fintype.card V : ℝ) ≤ D * d →
          d^(k+2) ≤ (A * n) * (#G.edgeFinset : ℝ) → H ⊑ G := by
  classical
  obtain ⟨B,hB,hbound⟩ := global_upper H hr hO
  obtain ⟨C,hC,hc,h⟩ := proxy_threshold k hden hA hB hD c₀
  refine ⟨C,hC,hc,fun n d hn hd V _ G hV hG ↦ ?_⟩
  have hn' : 0 < (A * n : ℝ) := by positivity
  have hlt := lt_of_lt_of_le (h _ _ hn hd) hG
  replace hlt := (mul_lt_mul_iff_right₀ hn').mp hlt
  have hpow : (Fintype.card V : ℝ)^(1+u) ≤ (D*d)^(1+u) :=
    Real.rpow_le_rpow (by positivity) hV hr
  have hE := lt_of_le_of_lt (hbound (Fintype.card V)) ((mul_le_mul_of_nonneg_left hpow hB.le).trans_lt hlt)
  exact IsContained.of_extremalNumber_lt_card_edgeFinset (by exact_mod_cast hE)
end Erdos571.ProxyScale
