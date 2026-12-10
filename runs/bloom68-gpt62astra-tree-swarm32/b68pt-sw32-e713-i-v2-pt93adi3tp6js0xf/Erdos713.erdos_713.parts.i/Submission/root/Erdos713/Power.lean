import Submission.Erdos713.Lower

/-! # A pure leading power cannot separate the lacunary dense orders from other orders. -/
namespace Erdos713.Polar
open Filter Asymptotics SimpleGraph
open scoped Topology

/-- A normalized power-equivalent function that frequently approaches a positive lower bound is
above every strict relaxation of the same bound eventually (not merely on the subsequence). -/
lemma power_transfer {f : ℕ → ℝ} {α c p b : ℝ} (hc : 0 < c) (hb : 0 < b)
    (he : f ~[atTop] (fun n : ℕ => c*(n:ℝ)^α))
    (h : ∀ a < b, ∃ᶠ n : ℕ in atTop, a < f n/(n:ℝ)^p) :
    ∀ a < b, ∀ᶠ n : ℕ in atTop, a < f n/(n:ℝ)^p := by
  have r : Tendsto (fun n : ℕ => f n / (c*(n:ℝ)^α)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one ?_).mp he
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using
      mul_ne_zero hc.ne' (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  have e : (fun n : ℕ => f n/(c*(n:ℝ)^α)*(c*(n:ℝ)^(α-p))) =ᶠ[atTop]
      (fun n : ℕ => f n/(n:ℝ)^p) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    rw [Real.rpow_sub hn']
    field_simp [hc.ne', (Real.rpow_pos_of_pos hn' α).ne']
  rcases lt_trichotomy α p with hl|rfl|hg
  · have t0 : Tendsto (fun n : ℕ => (n:ℝ)^(α-p)) atTop (𝓝 0) := by
      simpa [neg_sub, Function.comp_def] using (tendsto_rpow_neg_atTop (sub_pos.mpr hl)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have t := (r.mul (t0.const_mul c)).congr' e
    have ht : ∀ᶠ n : ℕ in atTop, f n/(n:ℝ)^p < b/2 := by
      apply (tendsto_order.mp t).2; simpa using half_pos hb
    obtain ⟨n,h₁,h₂⟩ := ((h (b/2) (half_lt_self hb)).and_eventually ht).exists
    exact (lt_asymm h₁ h₂).elim
  · have t : Tendsto (fun n : ℕ => f n/(n:ℝ)^α) atTop (𝓝 c) := by
      simpa using (r.mul_const c).congr' (by simpa using e)
    have hb' : b ≤ c := by
      by_contra! hh
      obtain ⟨a,ha,hb⟩ := exists_between hh
      obtain ⟨n,h₁,h₂⟩ := ((h a hb).and_eventually ((tendsto_order.mp t).2 a ha)).exists
      exact lt_asymm h₁ h₂
    exact fun a ha => (tendsto_order.mp t).1 a (ha.trans_le hb')
  · have tp : Tendsto (fun n : ℕ => (n:ℝ)^(α-p)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hg)).comp tendsto_natCast_atTop_atTop
    exact fun a _ => ((Filter.Tendsto.pos_mul_atTop zero_lt_one r (tp.const_mul_atTop hc)).congr' e).eventually_gt_atTop a

lemma threeHalves (n : ℝ) (hn : 0 < n) : n ^ (3/2:ℝ) = Real.sqrt n * n := by
  rw [show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add_one hn.ne', ← Real.sqrt_eq_rpow]

lemma often_lower {f : ℕ → ℕ} {t : ℕ} (ht : 0 < t)
    (h : ∀ j : ℕ, 0 < j → let q := 2^j; q^2*t*(t*(q-1)) ≤ 2*f (q^2*t)) :
    ∀ a < Real.sqrt t / 2, ∃ᶠ n : ℕ in atTop, a < (f n : ℝ)/(n:ℝ)^(3/2:ℝ) := by
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have hs := Real.sqrt_pos.mpr ht'
  intro a ha
  let q (j : ℕ) := 2^j
  let n (j : ℕ) := (q j)^2*t
  have qlim : Tendsto q atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have nlim : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono _ qlim
    intro i
    dsimp [n]
    calc q i ≤ q i ^2 := Nat.le_self_pow (by decide) _
         _ ≤ _ := Nat.le_mul_of_pos_right _ ht
  apply nlim.frequently
  apply Eventually.frequently
  have qr : Tendsto (fun i => (q i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp qlim
  filter_upwards [eventually_gt_atTop (0:ℕ), qr.eventually_gt_atTop (Real.sqrt t/(Real.sqrt t-2*a))] with i hi hall
  have hq : 0 < q i := pow_pos (by decide) _
  have hqr : (0:ℝ)< q i := by exact_mod_cast hq
  have hn : (0:ℝ)< n i := by dsimp [n]; positivity
  have hsq : Real.sqrt (n i) = q i * Real.sqrt t := by
    simp [n, Real.sqrt_mul, Real.sqrt_sq hqr.le]
  have h₁ : ((n i : ℝ)*((t : ℝ)*((q i:ℝ)-1))) ≤ 2*(f (n i) : ℝ) := by
    have hh := h i hi
    change n i * (t * (q i-1)) ≤ 2 * f (n i) at hh
    have hh' := (Nat.cast_le (α:=ℝ)).mpr hh
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ q i from hq), Nat.cast_one, Nat.cast_ofNat] using hh'
  have h₂ := (div_lt_iff₀ (by linarith : 0 < Real.sqrt t-2*a)).mp hall
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos hn _), threeHalves _ hn, hsq]
  have h₃ : 2*a*((q i:ℝ)*Real.sqrt t)<t*((q i:ℝ)-1) := by
    nlinarith [mul_lt_mul_of_pos_right h₂ hs, Real.sq_sqrt ht'.le]
  nlinarith [mul_lt_mul_of_pos_right h₃ hn]

lemma eventually_many_edges {W : Type*} (H : SimpleGraph W) (t : ℕ) (ht : 0 < t)
    (hf : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], H.Free (clones (graph K) t))
    {α c : ℝ} (hc : 0 < c) (he : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
        (fun n : ℕ => c*(n:ℝ)^α)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1-ε)*(n:ℝ)*Real.sqrt ((t:ℝ)*n) < 2*(extremalNumber n H:ℝ) := by
  have hs : 0 < Real.sqrt (t:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast ht)
  have hh := power_transfer hc (half_pos hs) he (often_lower ht (fun j hj => lower_pow_two H t hf (j:=j) hj))
    ((1-ε)*Real.sqrt t/2) (by nlinarith)
  filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with n hn hnpos
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hnpos
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos hn' _), threeHalves _ hn'] at hn
  rw [Real.sqrt_mul (by positivity)]
  linarith
end Erdos713.Polar
