import Submission.MarkPower
import Submission.SmoothTrim
import Submission.DegreeCap7

/-! Under the proposed power law, density peaks of the marked graph are attained by hosts of
suitably bounded maximum degree at *every* sufficiently large order. -/
open SimpleGraph Asymptotics Filter Topology
namespace Erdos713.Mark

private lemma exponent_ge {f : ℕ → ℝ} {c p s b : ℝ} (h : IsEquivalent atTop f
    (fun n : ℕ ↦ c*(n:ℝ)^p)) (hb : 0 < b) (hf : ∃ᶠ n : ℕ in atTop, b ≤ f n / (n:ℝ)^s) : s ≤ p := by
  obtain ⟨u,hu,he⟩ := isEquivalent_iff_exists_eq_mul.mp h
  by_contra! hp
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz : Tendsto (fun n : ℕ ↦ f n / (n:ℝ)^s) atTop (𝓝 0) := by
    apply (show Tendsto (fun n : ℕ ↦ c*u n * (n:ℝ)^(-(s-p))) atTop (𝓝 0) by
      simpa only [mul_one,mul_zero, Function.comp_def] using (hu.const_mul c).mul ht).congr'
    filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hn' : (0:ℝ) < n := by exact_mod_cast hn0
    change f n = u n * (c*(n:ℝ)^p) at hn
    rw [hn, show -(s-p) = p-s by ring, Real.rpow_sub hn']
    ring
  have := le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hz hf
  linarith

lemma nf_exponent_ge {d : ℕ} (hd : 0 < d) {α c : ℝ}
    (h : IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n (MarkNF d):ℝ))
      (fun n : ℕ ↦ c*(n:ℝ)^α)) : 3/2 ≤ α := by
  have hd' : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  exact exponent_ge (b:=Real.sqrt d / 4) h (by positivity) (often_nf_peak d hd (by linarith))

private lemma pow_three_halves (n : ℕ) (hn : 0 < n) : (n:ℝ)^((3:ℝ)/2) = n*Real.sqrt n := by
  rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add (by exact_mod_cast hn), Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private lemma exists_small_err (τ : ℝ) (hτ : 0 < τ) :
    ∃ m : ℕ, 4 ≤ m ∧ 64 / Real.sqrt m ≤ τ/2 := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨m, hm, h⟩ := ((eventually_ge_atTop (4 : ℕ)).and (ht.eventually_gt_atTop (128/τ))).exists
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hh : 128 < Real.sqrt m * τ := (div_lt_iff₀ hτ).mp h
  exact ⟨m,hm,(div_le_iff₀ (Real.sqrt_pos.mpr hm')).mpr (by linarith)⟩

open scoped Classical in
lemma bounded_nf_hosts (d : ℕ) (hd : 0 < d) (h : PowerLaw (MarkNF d)) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), (MarkNF d).Free G ∧ (G.maxDegree:ℝ) ≤ A * Real.sqrt n ∧
        (1-ε) * (Real.sqrt d / 2) * n * Real.sqrt n ≤ G.edgeFinset.card := by
  classical
  let τ := ε / 8
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hτ' : τ < 1/8 := by dsimp [τ]; linarith
  let b := Real.sqrt d / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hpk := eventually_nf_lower d hd h (a := (1-τ)*b) (by
    change (1-τ)*b < b; nlinarith only [mul_pos hτ hb])
  obtain ⟨p,c,hp,hc,hpow⟩ := h
  have hps := nf_exponent_ge hd hpow
  obtain ⟨m,hm,hm'⟩ := exists_small_err _ hτ
  have hcap := E713.SmoothTrim.eventually_cap hps hp.2.le hc hpow m hm
  obtain ⟨u,hu,hu'⟩ := isEquivalent_iff_exists_eq_mul.mp hpow
  let t := (1-2*τ) * b
  have ht : 0 < t := mul_pos (by linarith) hb
  let K := 16*(m:ℝ)
  have hK : 0 < K := by
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
    dsimp [K]; positivity
  refine ⟨2*K*t/τ + 1,by positivity, ?_⟩
  filter_upwards [hcap,hpk,hu.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num),hu',
    eventually_gt_atTop (0:ℕ)] with n hC hP hu hpow' hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hbot : MarkNF d ≠ ⊥ := by
    intro hh
    have he : (MarkNF d).Adj (.inl (.head 0)) (.inl (.tip 0)) := (Arc.mark (.unary 0)).adj
    rw [hh] at he
    exact he
  obtain ⟨G,decG,hE⟩ := exists_isExtremal_free (V := Fin n) hbot
  let _ := decG
  have hcG : G.edgeFinset.card = extremalNumber n (MarkNF d) := by
    simpa only [Fintype.card_fin] using card_edgeFinset_of_isExtremal_free hE
  let M := 4*m*c*(n:ℝ)^(p-1)
  let J := E713.SmoothTrim.cap G M
  obtain ⟨hL,hD⟩ := hC G hE.prop
  have hL' : (G.edgeFinset.card:ℝ) ≤ J.edgeFinset.card + (64/Real.sqrt m)*c*(n:ℝ)^p := by convert! hL
  have hD' : (J.maxDegree:ℝ) ≤ M := by convert! hD
  change (extremalNumber n (MarkNF d):ℝ) = u n * (c*(n:ℝ)^p) at hpow'
  have h0 : c*(n:ℝ)^p / 2 ≤ G.edgeFinset.card := by
    rw [hcG,hpow']; nlinarith only [mul_le_mul_of_nonneg_right hu.le
      (by positivity : 0 ≤ c*(n:ℝ)^p)]
  have hLJ : (1-τ) * G.edgeFinset.card ≤ (J.edgeFinset.card:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hm' (show 0 ≤ c*(n:ℝ)^p by positivity)
    have h2 := mul_le_mul_of_nonneg_left h0 hτ.le
    linarith only [hL',h1,h2]
  have hhalf : (G.edgeFinset.card:ℝ) ≤ 2*J.edgeFinset.card := by
    nlinarith only [hLJ, mul_nonneg (by linarith : 0 ≤ 1/2-τ) (Nat.cast_nonneg (α := ℝ) G.edgeFinset.card)]
  have hdeg : (J.maxDegree:ℝ)*n ≤ K*J.edgeFinset.card := calc
    _ ≤ M*n := by gcongr
    _ = 4*m*(c*(n:ℝ)^p) := by
      dsimp only [M]
      rw [Real.rpow_sub hn',Real.rpow_one]; field_simp
    _ ≤ 4*m*(4*J.edgeFinset.card) := mul_le_mul_of_nonneg_left (by linarith only [h0,hhalf]) (by positivity)
    _ = _ := by dsimp [K]; ring
  have hmass : t*n*Real.sqrt n ≤ J.edgeFinset.card := by
    rw [pow_three_halves _ hn,← hcG] at hP
    have h3 := mul_le_mul_of_nonneg_left hP.le (by linarith : 0 ≤ 1-τ)
    dsimp only [t]
    nlinarith only [h3,hLJ, mul_nonneg (sq_nonneg τ) (show 0 ≤ b*n*Real.sqrt n by positivity)]
  obtain ⟨T,hTJ,hTB,hTE⟩ := DegreeCap.thin_sqrt J hn ht hK hτ (by linarith) hmass hdeg
  have hTG : T ≤ G := hTJ.trans (E713.SmoothTrim.cap_le G _)
  refine ⟨T, (fun e ↦ hE.prop (e.trans (.of_le hTG))), hTB, ?_⟩
  have ht' : (1-ε)*b ≤ (1-τ)*t := by
    dsimp [t,τ]
    nlinarith only [mul_nonneg (sq_nonneg ε) hb.le, mul_nonneg hε.le hb.le]
  apply le_trans ?_ hTE
  gcongr

open scoped Classical in
lemma bounded_hosts_of_conjecture (h : Conjecture) (d : ℕ) (hd : 0 < d) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), (MarkNF d).Free G ∧ (G.maxDegree:ℝ) ≤ A * Real.sqrt n ∧
        (1-ε) * (Real.sqrt d / 2) * n * Real.sqrt n ≤ G.edgeFinset.card :=
  bounded_nf_hosts d hd (fin_power h (MarkNF d) (nf_bip d) (nf_edges d)) hε hε'

end Erdos713.Mark

#print axioms Erdos713.Mark.bounded_hosts_of_conjecture
