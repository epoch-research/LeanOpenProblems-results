import Submission.MarkNF

/-! Transport of the proposed power law and its implication from the characteristic-two peaks. -/

open SimpleGraph Asymptotics Filter Topology
namespace Erdos713.Mark

abbrev PowerLaw {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
    IsEquivalent atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ))
      (fun n : ℕ ↦ c * (n : ℝ)^α)

open scoped Classical in
abbrev Conjecture : Prop := ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite →
    2 ≤ G.edgeFinset.card → PowerLaw G

open scoped Classical in
lemma fin_power {V : Type*} [Fintype V] (h : Conjecture) (G : SimpleGraph V)
    (hb : G.IsBipartite) (he : 2 ≤ G.edgeFinset.card) : PowerLaw G := by
  classical
  let e := G.overFinIso (n := Fintype.card V) rfl
  have hpow := h _ _ (Colorable.of_hom e.symm.toHom hb) (he.trans_eq e.card_edgeFinset_eq)
  unfold PowerLaw at *
  simpa only [← extremalNumber_congr_right e] using hpow

private lemma peak_rewrite (x q : ℝ) (hx : 0 < x) (hq : 0 < q) :
    (Real.sqrt x / 2 * (1 - q⁻¹)) * (x * q^2)^((3:ℝ)/2) = x^2 * q^2 * (q-1) / 2 := by
  have h3 : (3:ℝ)/2 = 1/2 + 1 := by norm_num
  rw [h3,Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hx.le, Real.sqrt_sq hq.le]
  field_simp
  rw [Real.sq_sqrt hx.le]
  ring

/-- Any coefficient strictly below `√d/2` is repeatedly exceeded by the normalized extremal
number. These peaks do not assume the power-law conjecture. -/
lemma often_nf_peak (d : ℕ) (hd : 0 < d) {r : ℝ} (hr : r < Real.sqrt d / 2) :
    ∃ᶠ n : ℕ in atTop, r ≤ (extremalNumber n (MarkNF d) : ℝ) / (n : ℝ)^((3:ℝ)/2) := by
  let q (k : ℕ) := (2 : ℕ)^k
  let n (k : ℕ) := d * (q k)^2
  have hq : Tendsto q atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono (f := q) (g := n) (fun k ↦ by
    dsimp [q,n]
    have hq1 : 0 < (2:ℕ)^k := by positivity
    have hpow : (2:ℕ)^k ≤ (2^k)^2 := Nat.le_self_pow (by decide) _
    exact hpow.trans (Nat.le_mul_of_pos_left _ hd)) hq
  have hq' : Tendsto (fun k ↦ (q k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have hh : Tendsto (fun k ↦ Real.sqrt d / 2 * (1 - (q k : ℝ)⁻¹)) atTop (𝓝 (Real.sqrt d / 2)) := by
    simpa only [Pi.inv_apply,sub_zero,mul_one] using
      ((show Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub hq'.inv_tendsto_atTop).const_mul (Real.sqrt d / 2)
  apply hn.frequently
  apply Eventually.frequently
  filter_upwards [hh.eventually_const_lt hr, eventually_gt_atTop (0:ℕ)] with k hk hk0
  have hp : d^2 * (q k : ℝ)^2 * (q k - 1 : ℕ) ≤ 2 * (extremalNumber (n k) (MarkNF d) : ℝ) := by
    exact_mod_cast nf_peak d k hk0.ne'
  have hq0 : 0 < q k := by dsimp [q]; positivity
  rw [Nat.cast_sub (by omega : 1 ≤ q k)] at hp
  simp only [Nat.cast_one] at hp
  have hnk : 0 < n k := by dsimp [n]; positivity
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hnk) _)).2
  calc
    r * (n k : ℝ)^((3:ℝ)/2) ≤ (Real.sqrt (d:ℝ)/2 * (1-(q k : ℝ)⁻¹)) * (n k : ℝ)^((3:ℝ)/2) :=
      mul_le_mul_of_nonneg_right hk.le (by positivity)
    _ ≤ _ := by
      have hncast : (n k : ℝ) = d * (q k : ℝ)^2 := by dsimp only [n]; norm_cast
      rw [hncast, peak_rewrite (d : ℝ) (q k : ℝ) (by exact_mod_cast hd)
        (by exact_mod_cast hq0)]
      linarith

/-- For a power-law asymptotic, normalizing by any other fixed power gives a limit or divergence
to infinity. Thus frequently exceeding a level implies eventually exceeding any smaller level. -/
lemma eventually_lower_of_power {f : ℕ → ℝ} {p c s a b : ℝ} (hc : 0 < c)
    (h : IsEquivalent atTop f (fun n : ℕ ↦ c * (n : ℝ)^p)) (hab : a < b)
    (hb : ∃ᶠ n : ℕ in atTop, b ≤ f n / (n : ℝ)^s) :
    ∀ᶠ n : ℕ in atTop, a < f n / (n : ℝ)^s := by
  let g (n : ℕ) := f n / (n : ℝ)^p
  have hn : ∀ᶠ n : ℕ in atTop, (0:ℝ) < n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact_mod_cast hn
  have h₀ : ∀ᶠ n : ℕ in atTop, c * (n : ℝ)^p ≠ 0 := hn.mono fun n hn ↦ by positivity
  have hg : Tendsto g atTop (𝓝 c) := by
    have ht := (isEquivalent_iff_tendsto_one h₀).mp h
    apply (mul_one c ▸ ht.const_mul c).congr'
    filter_upwards [hn] with n hn
    dsimp [g]
    field_simp
  let ratio (n : ℕ) := f n / (n:ℝ)^s
  have heq : (fun n : ℕ ↦ g n * (n:ℝ)^(p-s)) =ᶠ[atTop] ratio := by
    filter_upwards [hn] with n hn
    rw [Real.rpow_sub hn]
    dsimp only [ratio,g]
    have hnp := (Real.rpow_pos_of_pos hn p).ne'
    field_simp
  have atLimit {L : ℝ} (hL : Tendsto ratio atTop (𝓝 L)) :
      ∀ᶠ n : ℕ in atTop, a < ratio n := by
    have hL' : b ≤ L := le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hL hb
    exact hL.eventually_const_lt (hab.trans_le hL')
  rcases lt_trichotomy p s with hp|hp|hp
  · apply atLimit
    apply Tendsto.congr' heq
    apply hg.mul
    rw [show p - s = -(s-p) by ring]
    exact (tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  · subst p
    apply atLimit
    apply hg.congr'
    simpa [sub_self,Real.rpow_zero,mul_one] using heq
  · have hh : Tendsto ratio atTop atTop := (Tendsto.pos_mul_atTop hc hg
      ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop)).congr' heq
    exact hh.eventually_gt_atTop a

/-- Consequence of the conjecture on a single marked graph: arbitrarily close to the full
characteristic-two density must then be achieved at *every* sufficiently large order. -/
lemma eventually_nf_lower (d : ℕ) (hd : 0 < d) (h : PowerLaw (MarkNF d)) {a : ℝ}
    (ha : a < Real.sqrt d / 2) : ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ)^((3:ℝ)/2) < (extremalNumber n (MarkNF d) : ℝ) := by
  rcases h with ⟨p,c,_,hc,h⟩
  obtain ⟨b,hab,hb⟩ := exists_between ha
  have hh := eventually_lower_of_power hc h hab (often_nf_peak d hd hb)
  filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with n hn hn0
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hn0) _)).mp hn

lemma conjecture_nf_lower (h : Conjecture) (d : ℕ) (hd : 0 < d) {a : ℝ}
    (ha : a < Real.sqrt d / 2) : ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ)^((3:ℝ)/2) < (extremalNumber n (MarkNF d) : ℝ) :=
  eventually_nf_lower d hd (fin_power h (MarkNF d) (nf_bip d) (nf_edges d)) ha

end Erdos713.Mark

#print axioms Erdos713.Mark.conjecture_nf_lower
