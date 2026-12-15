import Submission.AvWeigh
import Submission.AvEstimate
import Submission.AvPoint
import Submission.AvExpense
import Submission.AvError
import Submission.Passage

/-!
# Averaged lower bound at a designated prime site

Take the prime input between `Q^150` and `Q^200`. The zeroth mode of the
weight on this site multiplies a Chebyshev lower bound; the other modes are
controlled by `estimate`.
-/

open Finset Real Filter
noncomputable section
namespace Erdos5.Av

private theorem prime_mass : ∀ᶠ Q : ℕ in atTop,
    (Q:ℝ)^200 / 10 ≤ ∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p := by
  filter_upwards [(tendsto_pow_atTop (by decide : 200 ≠ 0)).eventually lower_pi,
    eventually_ge_atTop 10000] with Q hlo hq
  let I := (Ioc (Q^150) (Q^200)).filter Nat.Prime
  have hcard : (Q^200).primeCounting' ≤ Q^150 + 1 + I.card := by
    have hsub : Sift.small (Q^200) ⊆ range (Q^150+1) ∪ I := by
      intro p hp
      obtain ⟨hp,he⟩ := Sift.mem_small.mp hp
      by_cases h : Q^150 < p
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, he⟩, hp⟩)
      · exact mem_union_left _ (mem_range.mpr (by omega))
    refine (Nat.monotone_primeCounting' (Nat.le_succ _)).trans ?_
    rw [← Nat.primeCounting, ← Sift.small_eq]
    simpa only [card_range] using (card_le_card hsub).trans (card_union_le _ _)
  have hq' : 10000 ≤ (Q:ℝ) := by exact_mod_cast hq
  have hp : 1 ≤ (Q:ℝ) := by linarith
  have hl : 0 < log Q := log_pos (by linarith)
  have herr : ((Q:ℝ)^150+1) * (200*log Q) ≤ (Q:ℝ)^200/20 := by
    calc
      _ ≤ (Q^150+Q^150 : ℝ) * (200 * Q) := by gcongr; exact one_le_pow₀ hp; exact log_le_self (by positivity)
      _ = 400 * (Q:ℝ)^151 := by ring
      _ ≤ (Q:ℝ)^152 / 20 := by
        rw [show 152 = 151+1 from rfl, pow_succ (Q:ℝ) 151]
        linarith only [mul_le_mul_of_nonneg_left (show (8000:ℝ) ≤ Q by linarith) (by positivity : 0 ≤ (Q:ℝ)^151)]
      _ ≤ _ := by gcongr; norm_num
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at hlo
  have hle := (div_le_iff₀ (by positivity)).mp (hlo.trans (Nat.cast_le.mpr hcard))
  push_cast at hle
  have hlog : 3/10 ≤ log 2 / 2 := by linarith [log_two_gt_d9]
  calc
    _ ≤ (I.card:ℝ) * (150*log Q) := by
      linarith only [herr, hle, mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ (Q:ℝ)^200),
        (show 0 ≤ (Q:ℝ)^200 by positivity)]
    _ = ∑ _p ∈ I, 150 * log Q := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have h := (mem_Ioc.mp (mem_filter.mp hp).1).1
      simpa only [Nat.cast_pow, log_pow, Nat.cast_ofNat] using
        log_le_log (Nat.cast_pos.mpr (pow_pos (by omega : 0 < Q) _)) (Nat.cast_le.mpr h.le)

variable {k l z w Q R : ℕ} {W : ℕ → ℕ} {T : ℕ} {P : Finset ℕ} {x : Chart k}

private theorem scaled_estimate {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ S : Finset (Finset ℕ), ∀ f : Finset ℕ → ℕ → ℝ,
    ∀ A : ℝ, 0 < A → (∀ s ∈ S, Primes s ∧ s.Nonempty ∧ md s ≤ Q ∧ ∀ p ∈ s, b^2 ≤ p) →
    (∀ s ∈ S, Test s (f s)) →
    (∀ s ∈ S, ∑ x ∈ range (md s), |f s x| ≤ (b:ℝ)^s.card * A) →
    (∀ s ∈ S, ∀ m, |f s m| * (log (log Q))^(b^2+3) ≤ (b:ℝ)^s.card * A) →
    |∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p * ∑ s ∈ S, f s p| ≤
      ε * (Q:ℝ)^200 * A := by
  filter_upwards [estimate hb he] with Q h
  intro S f A ha hs hf h1 h2
  let g := fun s m => f s m / A
  have ht (s) (h : s ∈ S) : Test s (g s) := by
    constructor
    · simpa only [g, div_eq_inv_mul] using ((hf s h).center.scale A⁻¹)
    · intro m hm; simp [g, (hf s h).unit m hm]
  have hone (s) (h : s ∈ S) : ∑ x ∈ range (md s), |g s x| ≤ (b:ℝ)^s.card := by
    simp only [g, abs_div, abs_of_pos ha, ← sum_div]
    exact (div_le_iff₀ ha).mpr (h1 s h)
  have htwo (s) (h : s ∈ S) (m : ℕ) : |g s m| * (log (log Q))^(b^2+3) ≤ (b:ℝ)^s.card := by
    rw [show g s m = _ from rfl, abs_div, abs_of_pos ha, div_mul_eq_mul_div]
    exact (div_le_iff₀ ha).mpr (h2 s h m)
  have h' := h S g hs ht hone htwo
  simp only [g, ← sum_div, ← mul_div_assoc, abs_div, abs_of_pos ha] at h'
  exact (div_le_iff₀ ha).mp h'

private theorem small_drift (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ {l z : ℕ} {W : ℕ → ℕ} {R T : ℕ} {P : Finset ℕ} {x : Chart k},
      (∀ p ∈ P, p.Prime ∧ p ≤ Q ∧ (budget k)^2 ≤ p) →
      (∀ p ∈ P, Marks p k W (x p)) → 0 < T →
      (log (log Q))^((budget k)^2+3) ≤ sqrt T → R^2 = Q →
      ∀ (r s : Levels k l) (j : Fin k),
      |∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime,
          log p * ∑ D ∈ mods P (R^2), delta x P z W R T r s j D p| ≤
        ε * (Q:ℝ)^200 * (log Q)^(k+1) := by
  obtain ⟨K,hk,hk'⟩ := expense_est k
  have hb : 2 ≤ budget k := by unfold budget; exact le_trans (by norm_num : 2 ≤ 4) (Nat.le_mul_of_pos_right _ (by positivity))
  filter_upwards [scaled_estimate hb (div_pos he hk), eventually_ge_atTop 2] with Q h hQ
  intro l z W R T P x hp hx ht hlog hR r s j
  let A := K * (log Q)^(k+1)
  have hl := log_pos (Nat.one_lt_cast.mpr hQ)
  have hA : 0 < A := by unfold A; positivity
  have hD (D : Finset ℕ) (hd : D ∈ mods P (R^2)) : D ⊆ P ∧ D.Nonempty ∧ md D ≤ Q := by
    simpa only [mods, mem_filter, mem_powerset, hR] using hd
  have htest (D) (hd : D ∈ mods P (R^2)) := error_bounds (R := R) (z := z) (fun p h => (hp p h).1) hx ht r s j (hD D hd).2.1
  have hbnd (D) (hd : D ∈ mods P (R^2)) := hk' (R := R) (z := z) hQ
     (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) hx r s j (hD D hd).1
  refine (h _ (delta x P z W R T r s j) A hA ?_ (fun D hd => (htest D hd).1)
    (fun D hd => (htest D hd).2.1.trans (hbnd D hd)) ?_).trans_eq ?_
  · intro D hd
    exact ⟨fun p h => (hp p ((hD D hd).1 h)).1, (hD D hd).2.1, (hD D hd).2.2,
       fun p h => (hp p ((hD D hd).1 h)).2.2⟩
  · intro D hd m
    exact (mul_le_mul_of_nonneg_left hlog (abs_nonneg _)).trans (((htest D hd).2.2 m).trans (hbnd D hd))
  · unfold A; field_simp

private lemma gain_lower (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Q)
    (hx : ∀ p ∈ P, Marks p k W (x p)) (hrow : (∀ j : Fin k, W j.val*T ≤ Q^150))
    (r s : Levels k l) (j : Fin k) (e : ℝ)
    (herr : |∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime,
          log p * ∑ D ∈ mods P (R^2), delta x P z W R T r s j D p| ≤ e) :
    (∑ p ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime, log p) * mass x P z W R T r s j + -e ≤
      gainSum (Q^150) (Q^200) W T j (fun n t => scale x P z R r n t * scale x P z R s n t) := by
  rw [gainSum]
  have hpt (m) (hm : m ∈ (Ioc (Q^150) (Q^200)).filter Nat.Prime) :
      (∑ t ∈ Icc 1 T, scale x P z R r (m-W j.val*t) t * scale x P z R s (m-W j.val*t) t) / T =
      mass x P z W R T r s j + ∑ D ∈ mods P (R^2), delta x P z W R T r s j D m := by
    obtain ⟨hm,hmp⟩ := mem_filter.mp hm
    have hl := (mem_Ioc.mp hm).1
    have hn (p) (hp : p ∈ P) : ¬ p ∣ m := by
      have hlt := (hP p hp).2.trans_lt ((Nat.le_self_pow (by decide : 150 ≠ 0) Q).trans_lt hl)
      exact fun h => hlt.ne ((Nat.prime_dvd_prime_iff_eq (hP p hp).1 hmp).mp h)
    have hle : W j.val*T ≤ m := (hrow j).trans hl.le
    exact point (z := z) (R := R) (fun p h => (hP p h).1) hx hn r s j hle
  refine (add_le_add le_rfl (abs_le.mp herr).1).trans_eq ?_
  rw [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun m hm => by rw [hpt m hm, mul_add]

namespace SiteScale

variable (H : SiteScale w z k l)

include H

theorem width_pos : 0 < k := (Nat.two_pow_pos l).trans_le H.power

theorem height_pos : 0 < spanPower k l := by
  have := H.width_pos
  have hl := H.len
  unfold spanPower; positivity

omit H in
theorem radius_log (he : R = z^(spanPower k l)) (hq : R^2 = Q) :
    log Q = 2 * (spanPower k l : ℝ) * log z := by
  rw [← hq, he, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, Nat.cast_ofNat, mul_assoc]

theorem zone_max (hw : (budget k)^2 ≤ w) (he : R = z^(spanPower k l)) (hq : R^2 = Q) :
    ∀ p ∈ zone w z l, p.Prime ∧ p ≤ Q ∧ (budget k)^2 ≤ p := by
  intro p hp
  obtain ⟨h1,h2,h3⟩ := H.zone_primes p hp
  have ha := (Sift.mem_small.mp (mem_sdiff.mp hp).1).2
  refine ⟨h1,ha.trans ?_, hw.trans h2.le⟩
  have hz : 0 < z := lt_of_lt_of_le (by decide : 0 < 2) (H.size.trans H.base)
  have hn : k ≤ spanPower k l := (Nat.le_mul_of_pos_left _ (by decide : 0 < 100000)).trans
    (Nat.le_mul_of_pos_right _ H.len)
  rw [← hq,he]
  exact (Nat.pow_le_pow_right hz (H.power.trans hn)).trans (Nat.le_self_pow (by decide) _)

theorem mass_pos : 0 < model w z k l := by
  have hz : 0 < log z := log_pos (Nat.one_lt_cast.mpr (H.size.trans H.base))
  have := Sift.den_pos w
  have hl := H.len
  have h := level_bounds H.size H.base hl
  have hlin : 0 < lin w z l := lt_of_lt_of_le (by positivity) h.1
  have hquad : 0 < quad w z l := lt_of_lt_of_le (by positivity) h.2.1
  unfold model; positivity

omit H in
def rate (w k l : ℕ) := Sift.den w / (4 * spanPower k l)

theorem levels_min (he : R = z^(spanPower k l)) (hq : R^2 = Q) :
    rate w k l * log Q ≤ quad w z l ∧
      (rate w k l)^(k+1) * (log Q)^(k+1) ≤ model w z k l := by
  have hz : 0 < log z := log_pos (Nat.one_lt_cast.mpr (H.size.trans H.base))
  have hd := Sift.den_pos w
  have hn := H.height_pos
  have e : rate w k l * log Q = Sift.den w * log z / 2 := by
    rw [radius_log he hq, rate]
    field_simp
    ring
  obtain ⟨ha,hb,_⟩ := level_bounds H.size H.base H.len
  have hc : Sift.den w * log z / 2 ≤ lin w z l := by
    refine le_trans ?_ ha
    have hl := Nat.one_le_cast (α := ℝ) |>.mpr H.len
    gcongr
    exact le_mul_of_one_le_left hd.le hl
  have hk := H.width_pos
  rw [← mul_pow,e,show k+1 = 2+(k-1) by omega, pow_add, model]
  exact ⟨hb,by gcongr⟩

end SiteScale

theorem profit {k l w : ℕ} (hk : 0 < k) (hl : 0 < l) (hw : (budget k)^2 ≤ w) :
    ∀ᶠ Q : ℕ in atTop, ∀ {R z : ℕ} {W : ℕ → ℕ} {T : ℕ} {x : Chart k},
      SiteScale w z k l → R = z^(spanPower k l) → R^2 = Q → 1 < R →
      (∀ p ∈ zone w z l, Marks p k W (x p)) → (∀ j : Fin k, W j.val*T ≤ Q^150) → 0 < T →
      (log (log Q))^((budget k)^2+3) ≤ sqrt T → ∀ j : Fin k,
      (Q:ℝ)^200 * model w z k l / 40 ≤
        gainSum (Q^150) (Q^200) W T j (fun n t => (total x (zone w z l) z R l n t)^2) := by
  let a := (SiteScale.rate w k l)^(k+1)
  have hp : 0 < a := by
    have hd := Sift.den_pos w
    unfold a SiteScale.rate spanPower
    positivity
  let ε := a / (100 * (tax k l + 1))
  have ht := tax_nn k l
  have hε : 0 < ε := by unfold ε; positivity
  have htax : ε * tax k l ≤ a / 100 := by
    unfold ε
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hp]
  filter_upwards [prime_mass, small_drift k hε] with Q hsum hdrift
  intro R z W T x H he hq hr hx hrow ht' hlog j
  let e := ε * (Q:ℝ)^200 * (log Q)^(k+1)
  have hz := H.zone_max hw he hq
  have hlower (r s : Levels k l) := gain_lower (R := R) (z := z)
    (fun p h => ⟨(hz p h).1,(hz p h).2.1⟩) hx hrow r s j e (hdrift hz hx ht' hlog hq r s j)
  rw [gain_sq]
  refine le_trans ?_ (combine_mono hlower)
  rw [combine_add, combine_smul, combine_const]
  have hpos := H.mass_pos
  have hmain := mul_le_mul hsum (H.mass_total hx ht' hr he j)
    (half_pos hpos).le ((by positivity : 0 ≤ (Q:ℝ)^200 / 10).trans hsum)
  have hb : e * tax k l ≤ (Q:ℝ)^200 * model w z k l / 100 := by
    have h0 := log_natCast_nonneg Q
    calc
      _ = (ε * tax k l) * (Q:ℝ)^200 * (log Q)^(k+1) := by unfold e; ring
      _ ≤ (a/100) * (Q:ℝ)^200 * (log Q)^(k+1) := by gcongr
      _ = (Q:ℝ)^200 * (a * (log Q)^(k+1)) / 100 := by ring
      _ ≤ _ := by gcongr; exact (H.levels_min he hq).2
  have aux (X B Y Z e c : ℝ) (hp : 0 ≤ X*B) (h1 : X/10*(B/2) ≤ Y*Z)
      (h2 : e*c ≤ X*B/100) : X*B/40 ≤ Y*Z + -e*c := by linarith
  exact aux ((Q:ℝ)^200) (model w z k l) _ _ e (tax k l) (mul_nonneg (pow_nonneg (Nat.cast_nonneg Q) 200) hpos.le) hmain hb

end Erdos5.Av
