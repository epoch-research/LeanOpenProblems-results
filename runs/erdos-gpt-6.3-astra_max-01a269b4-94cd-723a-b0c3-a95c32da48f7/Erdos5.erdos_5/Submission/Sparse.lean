import Submission.Density
import Submission.SmoothLower
import Submission.Thin
import Submission.Middle

/-!
# A cover with a small, but nonvanishing, population in each prescribed interval

Write `x=t^m`. First remove all multiples of primes in `(t^114,x/B]`.
Each segment still contains a positive proportion of `t^114`-smooth numbers.
For the first few primes, use greedy averaging on the whole interval; for
all other primes up to `t^114`, control all the populations simultaneously.
-/

open Finset Filter Real

namespace Erdos5.Sift

lemma live_mono {u z : ℕ} {S T : Finset ℕ} (h : S ⊆ T) : live S u z ⊆ live T u z :=
  filter_subset_filter _ h

private lemma combine {z w : ℕ} (hw : z ≤ w) (v N : ℕ) :
    ∃ u : ℕ, live (Icc 0 N) u w = live (middle N z w) v z ∧
      ∀ S : Finset ℕ, live (smooth S z) v z ⊆ live S u w := by
  have hc : (∏ p ∈ small z, p).Coprime (∏ q ∈ band z w, q) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    obtain ⟨hp, hpz⟩ := mem_small.mp hp
    obtain ⟨hqz, hq⟩ := mem_filter.mp hq
    exact (Nat.coprime_primes hp hq).mpr (hpz.trans_lt (mem_Ioc.mp hqz).1).ne
  obtain ⟨u,hv,hu⟩ := Nat.chineseRemainder hc v 0
  have he (n : ℕ) : (∀ p ∈ small w, ¬ p ∣ u+n) ↔
      (∀ p ∈ band z w, ¬ p ∣ n) ∧ (∀ p ∈ small z, ¬ p ∣ v+n) := by
    have hz (p) (hp : p ∈ small z) : p ∣ u+n ↔ p ∣ v+n :=
      (hv.add_right n).dvd_iff (dvd_prod_of_mem (fun t => t) hp)
    have hl (p) (hp : p ∈ band z w) : p ∣ u+n ↔ p ∣ n := by
      simpa only [zero_add] using (hu.add_right n).dvd_iff (dvd_prod_of_mem (fun t => t) hp)
    constructor
    · intro h
      constructor
      · intro p hp hd
        obtain ⟨hp', hp''⟩ := mem_filter.mp hp
        exact h p (mem_small.mpr ⟨hp'', (mem_Ioc.mp hp').2⟩) ((hl p hp).mpr hd)
      · intro p hp hd
        obtain ⟨hp', hp''⟩ := mem_small.mp hp
        exact h p (mem_small.mpr ⟨hp', hp''.trans hw⟩) ((hz p hp).mpr hd)
    · rintro ⟨hb,hs⟩ p hp hd
      obtain ⟨hp,hpw⟩ := mem_small.mp hp
      rcases le_or_gt p z with h | h
      · have hm := mem_small.mpr ⟨hp,h⟩
        exact hs _ hm ((hz p hm).mp hd)
      · have hm : p ∈ band z w := mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hpw⟩,hp⟩
        exact hb _ hm ((hl p hm).mp hd)
  refine ⟨u, ?_, ?_⟩
  · ext n
    simp only [live, middle, mem_filter, he, and_assoc]
  · intro S n hn
    obtain ⟨hn,hs⟩ := mem_filter.mp hn
    obtain ⟨hn,hsm⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hn,(he n).mpr ⟨?_,hs⟩⟩
    intro p hp hd
    obtain ⟨hpz,hp⟩ := mem_filter.mp hp
    exact (mem_Ioc.mp hpz).1.not_ge (Nat.lt_succ_iff.mp (Nat.mem_smoothNumbers'.mp hsm p hp hd))

private lemma thin_scaled (I : Finset ℕ) (K : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ P : ℕ, ∀ {x z : ℕ} {A : ℕ → Finset ℕ}, P ≤ z → z ≤ K*x →
      (∀ i ∈ I, A i ⊆ Icc 0 (K*x)) → ∀ v : ℕ, ∃ u : ℕ, ∀ i ∈ I,
      |((live (A i) u z).card : ℝ) / den z - ((live (A i) v P).card : ℝ) / den P| ≤ e * x := by
  let L := I.card * (2*(K : ℝ))^2
  have hl : 0 ≤ L := by unfold L; positivity
  obtain ⟨P,hP⟩ := density_tail (show 0 < e^2 / (L+1) by positivity)
  refine ⟨P, ?_⟩
  intro x z A hz hz' hA v
  obtain ⟨u,hu⟩ := thin v hz hz' hA
  refine ⟨u, fun i hi => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (hu i hi).trans ?_
  rw [Nat.cast_mul, mul_pow, ← mul_assoc, mul_pow, mul_assoc]
  have htail : L * ∑ p ∈ Ioc P z, (1 / ((p : ℝ)*den p))^2 ≤ e^2 := by
    have := (le_div_iff₀ (show 0 < L+1 by positivity)).mp (hP z)
    linarith only [this, show 0 ≤ ∑ p ∈ Ioc P z, (1 / ((p : ℝ)*den p))^2 by positivity]
  unfold L at htail
  linarith only [mul_le_mul_of_nonneg_right htail (sq_nonneg (x : ℝ))]

private lemma smooth_supply {r : ℕ} {a b : ℕ → ℝ} (ha : ∀ i ≤ r, 0 < a i ∧ a i < b i)
    {m : ℕ} (hm : 114 < m) : ∃ c : ℝ, 0 < c ∧ ∀ P : ℕ, ∀ᶠ t : ℕ in atTop,
      ∀ i ≤ r, ∀ v : ℕ, c * ↑(t^m : ℕ) * den P ≤
        ((live (smooth (segment (a i) (b i) ↑(t^m : ℕ)) (t^114)) v P).card : ℝ) := by
  have hs (i : ℕ) (hi : i ≤ r) :=
    smooth_lower (ha i hi).1 (ha i hi).2 (by norm_num) prime_supply m
  choose! c hc hv using hs
  let I := range (r+1)
  have hn : I.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨I.inf' hn c, (lt_inf'_iff hn).mpr (fun i hi => hc i (Nat.lt_succ_iff.mp
    (mem_range.mp hi))), fun P => ?_⟩
  suffices ∀ᶠ t : ℕ in atTop, ∀ i ∈ I, ∀ v : ℕ, I.inf' hn c * ↑(t^m : ℕ) * den P ≤
      ((live (smooth (segment (a i) (b i) ↑(t^m : ℕ)) (t^114)) v P).card : ℝ) by
    simpa [I, Nat.lt_succ_iff] using this
  refine (eventually_all_finset I).mpr fun i hi => ?_
  filter_upwards [hv i (Nat.lt_succ_iff.mp (mem_range.mp hi)) P] with t ht v
  apply le_trans _ (ht v ↑(t^m : ℕ) (by exact_mod_cast Nat.le_self_pow (by omega : m ≠ 0) t)
    (by rw [Nat.cast_pow]))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (inf'_le _ hi) (Nat.cast_nonneg _)) (den_pos P).le

lemma segment_subset {a b : ℝ} {K x : ℕ} (ha : 0 < a) (hb : b ≤ K) :
    segment a b x ⊆ Icc 0 (K*x) := by
  intro n hn
  have h := ((mem_segment ha.le (Nat.cast_nonneg x)).mp hn).2
  have h' := h.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  exact mem_Icc.mpr ⟨Nat.zero_le _, by exact_mod_cast h'⟩

private lemma thin_family {r K x z P w : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ i ≤ r, 0 < a i ∧ a i < b i ∧ b i ≤ K)
    (hw : z ≤ w)
    {e c f : ℝ}
    (hsize : ((middle (K*x) z w).card : ℝ) ≤ f*x)
    (hs : ∀ i ≤ r, ∀ v : ℕ, c * x * den P ≤
      ((live (smooth (segment (a i) (b i) x) z) v P).card : ℝ))
    (hthin : ∀ {A : ℕ → Finset ℕ}, (∀ i ∈ range (r+2), A i ⊆ Icc 0 (K*x)) →
      ∀ v : ℕ, ∃ u : ℕ, ∀ i ∈ range (r+2),
      |((live (A i) u z).card : ℝ) / den z - ((live (A i) v P).card : ℝ) / den P| ≤ e * x) :
    ∃ u : ℕ, ((live (Icc 0 (K*x)) u w).card : ℝ) / den z ≤ (f+e)*x ∧
      ∀ i ≤ r, (c-e)*x ≤ ((live (segment (a i) (b i) x) u w).card : ℝ) / den z := by
  let S := middle (K*x) z w
  let A := fun i => if i ≤ r then smooth (segment (a i) (b i) x) z else S
  have hA (i) (_hi : i ∈ range (r+2)) : A i ⊆ Icc 0 (K*x) := by
    by_cases hi : i ≤ r
    · rw [show A i = _ from if_pos hi]
      exact (filter_subset ..).trans (segment_subset (ha i hi).1 (ha i hi).2.2)
    · simp only [A, if_neg hi]
      exact filter_subset ..
  obtain ⟨v,hv⟩ := thin_one S P
  obtain ⟨u,hu⟩ := hthin hA v
  obtain ⟨u',hu',hs'⟩ := combine hw u (K*x)
  refine ⟨u', ?_, ?_⟩
  · rw [hu']
    have h := (abs_le.mp (hu (r+1) (mem_range.mpr (by omega)))).2
    simp only [A, S, Nat.not_succ_le_self, ↓reduceIte] at h
    unfold S at hv
    linarith only [h,hv,hsize]
  · intro i hi
    have h := (abs_le.mp (hu i (mem_range.mpr (by omega)))).1
    simp only [A, if_pos hi] at h
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (hs' _))) (den_pos z).le)
    linarith only [h,(le_div_iff₀ (den_pos P)).mpr (hs i hi v)]

/-- There are arbitrarily large scales such that sieving through `x/B` leaves
at most `ε x/log x` shifts, yet the survivor count in each specified interval
is bounded below by a fixed positive multiple of `x/log x`, independent of `B`. -/
theorem sparse {r K : ℕ} {a b : ℕ → ℝ} {ε : ℝ}
    (ha : ∀ i ≤ r, 0 < a i ∧ a i < b i ∧ b i ≤ K) (hK : 0 < K) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ B : ℕ, 0 < B → ∀ Y : ℕ, ∃ x : ℕ, Y ≤ x ∧ 1 < x ∧
      ∃ u : ℕ, ((live (Icc 0 (K*x)) u (x/B)).card : ℝ) ≤ ε*x / log x ∧
        ∀ i ≤ r, c*x / log x ≤ ((live (segment (a i) (b i) x) u (x/B)).card : ℝ) := by
  obtain ⟨m,hm,hmid⟩ := middle_supply hK (half_pos hε)
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨c,hc,hc'⟩ := smooth_supply (a := a) (b := b)
    (fun i hi => ⟨(ha i hi).1, (ha i hi).2.1⟩) hm
  let f := ε/2 / (m:ℝ)
  let e := min (c/2) f
  have hf : 0 < f := by unfold f; positivity
  have he : 0 < e := lt_min (half_pos hc) hf
  obtain ⟨P,hP⟩ := thin_scaled (range (r+2)) K he
  refine ⟨c/112, by positivity, fun B hB Y => ?_⟩
  obtain ⟨t, hsize, hs, ht, htY, htP, htB⟩ := ((hmid B hB).and ((hc' P).and
    ((eventually_gt_atTop 1).and ((eventually_ge_atTop Y).and ((eventually_ge_atTop P).and
    (eventually_ge_atTop B)))))).exists
  let x := t^m
  let z := t^114
  have htx : t ≤ x := Nat.le_self_pow (by omega : m ≠ 0) t
  have htz : t ≤ z := Nat.le_self_pow (by norm_num) t
  have hzx : z ≤ x := Nat.pow_le_pow_right (by omega) hm.le
  have hw : z ≤ x/B := by
    rw [Nat.le_div_iff_mul_le hB]
    exact (Nat.mul_le_mul_left z htB).trans (Nat.pow_le_pow_right (by omega) hm)
  have hz := hzx.trans (Nat.le_mul_of_pos_left _ hK)
  have hm' : ((middle (K*x) z (x/B)).card : ℝ) ≤ f*x := by
    rw [← Nat.cast_pow] at hsize
    unfold f
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0, mul_comm _ (m:ℝ)]
    exact hsize
  obtain ⟨u,hu,hu'⟩ := thin_family ha hw hm' hs
    (hP (htP.trans htz) hz)
  have hx := ht.trans_le htx
  have hℓ : 0 < log x := log_pos (by exact_mod_cast hx)
  have hlog : log x = (m : ℝ) * log t := by rw [show x = t^m from rfl, Nat.cast_pow, log_pow]
  have hden : log x * den z ≤ (m:ℝ) := by
    rw [hlog, mul_assoc]
    have hl : log t * den z ≤ 1 := (mul_le_mul_of_nonneg_right
      (log_le_log (by positivity) (Nat.cast_le.mpr htz)) (den_pos z).le).trans
      (den_log (ht.trans_le htz)).2
    exact mul_le_of_le_one_right hm0.le hl
  have hden' : 1 ≤ 56 * log x * den z := (den_log (ht.trans_le htz)).1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (log_le_log (by unfold z; positivity) (Nat.cast_le.mpr hzx)) (by norm_num)) (den_pos z).le)
  have hx0 : 0 < (x : ℝ) := by positivity
  refine ⟨x, htY.trans htx, hx, u, ?_, fun i hi => ?_⟩
  · have he' : f + e ≤ ε / m := by
      have : e ≤ f := min_le_right ..
      unfold f at this ⊢
      linarith [show ε / (m:ℝ) = 2*(ε/2/m) by ring]
    have hup := (div_le_iff₀ (den_pos z)).mp hu
    rw [le_div_iff₀ hℓ]
    refine le_trans (mul_le_mul_of_nonneg_right hup hℓ.le) ?_
    calc
      _ = (f+e)*x*(log x * den z) := by ring
      _ ≤ ε/m*x*m := mul_le_mul (mul_le_mul_of_nonneg_right he' hx0.le) hden
        (mul_nonneg hℓ.le (den_pos z).le) (by positivity)
      _ = _ := by field_simp
  · refine le_trans ?_ ((le_div_iff₀ (den_pos z)).mp (hu' i hi))
    rw [div_le_iff₀ hℓ]
    have hc'' : c/2 ≤ c-e := by linarith only [show e ≤ c/2 from min_le_left ..]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc'' hx0.le) (den_pos z).le) hℓ.le)
    linarith only [mul_le_mul_of_nonneg_left hden' (by positivity : 0 ≤ c*x)]

end Erdos5.Sift
