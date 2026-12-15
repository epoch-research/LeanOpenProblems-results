import Submission.AvParts
import Submission.Passage

/-! # From a strict weighted gain to small normalized prime gaps -/

open Finset Real Filter
open scoped Topology

namespace Erdos5.Av

/-- Without a close pair of primes, each base point can contribute to at most
one shift for any fixed time. -/
private lemma pair_of_gain {k w V X T : ℕ} (hs : primorial w * k * T ≤ V) (hw : 2 * w ≤ V)
    {f : ℕ → ℕ → ℝ} (hf : ∀ n t, 0 ≤ f n t)
    (hgain : log X * ((∑ t ∈ Icc 1 T, worth w X (fun n => f n t)) / T) <
      ∑ j : Fin k, gainSum V X (fun i => primorial w*i) T j f) :
    ∃ p q : ℕ, V < p ∧ q ≤ X ∧ p.Prime ∧ q.Prime ∧ p < q ∧ q - p ≤ primorial w * k * T := by
  by_contra! hsep
  apply hgain.not_ge
  unfold gainSum
  rw [← sum_product']
  simp only [sum_div, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨ht₁, htT⟩ := mem_Icc.mp ht
  let S := (univ : Finset (Fin k)) ×ˢ ((Ioc V X).filter Nat.Prime)
  have memS {x : Fin k × ℕ} (hx : x ∈ S) : (V < x.2 ∧ x.2 ≤ X) ∧ x.2.Prime := by
    simpa only [S, mem_product, mem_univ, true_and, mem_filter, mem_Ioc] using hx
  let shift (j : Fin k) := primorial w * j.val * t
  have hshift (j : Fin k) : shift j ≤ primorial w * k * T :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ j.isLt.le) htT
  let g (x : Fin k × ℕ) := x.2 - shift x.1
  have hinj : Set.InjOn g ↑S := by
    rintro ⟨i, p⟩ hip ⟨j, q⟩ hjq heq
    obtain ⟨⟨hVp, hpX⟩, hp⟩ := memS hip
    obtain ⟨⟨hVq, hqX⟩, hq⟩ := memS hjq
    change p - shift i = q - shift j at heq
    have hi := hshift i
    have hj := hshift j
    have hpq : p = q := by
      rcases lt_trichotomy p q with h | h | h
      · have := hsep p q hVp hqX hp hq h
        omega
      · exact h
      · have := hsep q p hVq hpX hq hp h
        omega
    have he : shift i = shift j := by omega
    have hij : i = j := Fin.ext (Nat.mul_left_cancel (primorial_pos w) (Nat.mul_right_cancel ht₁ he))
    exact Prod.ext hij hpq
  have hsub : S.image g ⊆ (Icc 1 X).filter (fun n => (primorial w).Coprime n) := by
    intro n hn
    obtain ⟨⟨j, m⟩, hjm, rfl⟩ := mem_image.mp hn
    obtain ⟨⟨hVm, hmX⟩, hm⟩ := memS hjm
    have hsm : shift j < m := ((hshift j).trans hs).trans_lt hVm
    have hd : primorial w ∣ shift j := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    change m - shift j ∈ _
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.sub_pos_of_lt hsm,
      (Nat.sub_le _ _).trans hmX⟩, ?_⟩
    rw [← Nat.coprime_add_iff_left hd, Nat.sub_add_cancel hsm.le, Nat.coprime_comm,
      hm.coprime_iff_not_dvd, hm.dvd_primorial_iff]
    omega
  have hsum : (∑ x ∈ S, f (g x) t) ≤ worth w X (fun n => f n t) := by
    rw [← sum_image (f := fun n => f n t) hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hf n t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)) (log_natCast_nonneg X))
  rw [sum_div, mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨⟨_, hmX⟩, hm⟩ := memS hx
  exact mul_le_mul_of_nonneg_right
    (log_le_log (by exact_mod_cast hm.pos) (by exact_mod_cast hmX))
    (div_nonneg (hf _ _) (Nat.cast_nonneg _))

private lemma gap_le_sub {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    primeGap p.primeCounting' ≤ q - p := by
  have h₁ : Nat.nth Nat.Prime p.primeCounting' = p := Nat.nth_count hp
  have h₂ : Nat.nth Nat.Prime q.primeCounting' = q := Nat.nth_count hq
  have hlt : p.primeCounting' < q.primeCounting' := by
    rw [← Nat.nth_lt_nth Nat.infinite_setOfPred_prime, h₁, h₂]
    exact hpq
  rw [primeGap, h₁]
  exact Nat.sub_le_sub_right ((Nat.nth_monotone Nat.infinite_setOfPred_prime hlt).trans_eq h₂) p

theorem gap_zero (h : ∀ ε : ℝ, 0 < ε → ∀ Y : ℕ,
    ∃ k w V X T : ℕ, Y ≤ V ∧ primorial w*k*T ≤ V ∧ 2*w ≤ V ∧ 0 < T ∧
      (primorial w:ℝ)*k*T ≤ ε * log V ∧ V ≤ X ∧
      ∃ f : ℕ → ℕ → ℝ, (∀ n t, 0 ≤ f n t) ∧
        log X * ((∑ t ∈ Icc 1 T, worth w X (fun n => f n t)) / T) <
          ∑ j : Fin k, gainSum V X (fun i => primorial w*i) T j f) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i)) atTop (𝓝 0) := by
  let d (i : ℕ) : ℝ := 1 / (i + 1 : ℝ)
  have hd (i : ℕ) : 0 < d i := by unfold d; positivity
  have he (i : ℕ) : ∃ p : ℕ, i ≤ p ∧ p.Prime ∧
      (primeGap p.primeCounting' : ℝ) / log p ≤ d i := by
    obtain ⟨k, w, V, X, T, hi, hs, hw, -, hb, -, f, hf, hgain⟩ := h (d i) (hd i) (i + 1)
    obtain ⟨p, q, hVp, -, hp, hq, hpq, hgap⟩ := pair_of_gain hs hw hf hgain
    have hV : 0 < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
    refine ⟨p, by omega, hp, (div_le_iff₀ (log_pos (by exact_mod_cast hp.one_lt))).mpr ?_⟩
    calc
      (primeGap p.primeCounting' : ℝ) ≤ (primorial w : ℝ) * k * T := by
        exact_mod_cast (gap_le_sub hp hq hpq).trans hgap
      _ ≤ d i * log V := hb
      _ ≤ d i * log p := mul_le_mul_of_nonneg_left
        (log_le_log hV (by exact_mod_cast hVp.le)) (hd i).le
  choose p hi hp hb using he
  have hpt : Tendsto p atTop atTop := tendsto_atTop_mono hi tendsto_id
  let n (i : ℕ) := (p i).primeCounting'
  have hn : Tendsto n atTop atTop := Nat.tendsto_primeCounting'.comp hpt
  have hdt : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall : Tendsto (fun i => (primeGap (n i) : ℝ) / log (p i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdt
      (fun i => div_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) hb
  have ht : Tendsto (fun i => (primeGap (n i) : ℝ) / log (n i)) atTop (𝓝 0) := by
    have hu := hsmall.div (log_index_ratio.comp hpt) one_ne_zero
    rw [zero_div] at hu
    refine hu.congr fun i => ?_
    have hl : 0 < log (p i) := log_pos (by exact_mod_cast (hp i).one_lt)
    exact div_div_div_cancel_right₀ hl.ne' _ _
  obtain ⟨φ, hφ, hm⟩ := strictMono_subseq_of_tendsto_atTop hn
  exact ⟨n ∘ φ, hm, ht.comp hφ.tendsto_atTop⟩

end Erdos5.Av
