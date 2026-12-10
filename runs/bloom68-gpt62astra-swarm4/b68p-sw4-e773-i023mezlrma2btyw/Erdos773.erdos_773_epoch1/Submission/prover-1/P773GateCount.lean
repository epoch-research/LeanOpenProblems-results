import Submission.P773GateData
import Submission.P773ChartCS

/-! # Counting native records with a joint high site

The only analytic inputs beyond the chart and fold estimates are the three
stated second moments. We charge a high record once, independently of the
number of sites witnessing it. -/

namespace P773Gate
noncomputable section
open Finset P773Native P773Fold
open scoped BigOperators

/-- The fiber of `goodRecords` over one label. -/
def highTimes (N : ℕ) (C : Dirs) (f g w : ℤ → ℂ) (b : ℝ) : Finset ℤ := by
  classical
  exact (times N C.q).filter fun t => HighSite N C f g w t b

private theorem times_subset (N q : ℕ) : times N q ⊆ MidpointCombGram773.box (2*N) := by
  have h : ((2*N/q : ℕ):ℤ) ≤ ((2*N : ℕ):ℤ) := by exact_mod_cast Nat.div_le_self (2*N) q
  exact fun _ ht => Icc_subset_Icc (neg_le_neg h) h (mem_sdiff.mp ht).1

/-- The common enclosing box does not add times to the native record set. -/
theorem mem_goodRecords {α : Type*} {E : Finset α} {c : α → Dirs} {N : ℕ}
    {f g w : ℤ → ℂ} {b : ℝ} {i : α} {t : ℤ} :
    (i,t) ∈ goodRecords E c N f g w b ↔
      i ∈ E ∧ t ∈ times N (c i).q ∧ HighSite N (c i) f g w t b := by
  classical
  simp only [goodRecords, mem_filter, mem_product]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,times_subset _ _ h.2.1⟩,h.2⟩⟩

/-- Exact raw (unweighted) record count, fiber by fiber. -/
theorem goodRecords_card {α : Type*} (E : Finset α) (c : α → Dirs) (N : ℕ)
    (f g w : ℤ → ℂ) (b : ℝ) :
    (goodRecords E c N f g w b).card = ∑ i ∈ E, (highTimes N (c i) f g w b).card := by
  classical
  rw [goodRecords, card_filter, sum_product]
  apply sum_congr rfl
  intro i _
  have h : (MidpointCombGram773.box (2*N)).filter
      (fun t => t ∈ times N (c i).q ∧ HighSite N (c i) f g w t b) = highTimes N (c i) f g w b := by
    ext t
    simp only [highTimes, mem_filter]
    exact ⟨And.right,fun ht => ⟨times_subset _ _ ht.1,ht⟩⟩
  rw [←h, card_filter]

/-- The removed zero leaves exactly `2 * (2*N/q)` times, of total weight at most four. -/
private theorem times_weight {N : ℕ} (hN : 0 < N) (q : ℕ) :
    ((q:ℝ)/N)*(times N q).card ≤ 4 := by
  have h0 : (0:ℤ) ∈ MidpointCombGram773.box (2*N/q) :=
    mem_Icc.mpr ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
  have hc : (times N q).card = 2*(2*N/q) := by
    rw [times, ←erase_eq, card_erase_of_mem h0, MidpointCombGram773.box, Int.card_Icc]
    omega
  have h : (q:ℝ)*((2*N/q : ℕ):ℝ) ≤ 2*(N:ℝ) := by exact_mod_cast Nat.mul_div_le (2*N) q
  rw [hc, Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_mul_div]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
  linarith only [h]

/-- A square-root loss costs only a constant per time plus a second moment. -/
private theorem sqrt_budget {k : ℝ} (hk : 0 < k) (x : ℝ) :
    √x ≤ 1/k^4 + k^12*x^2 := by
  by_cases hx : 0 ≤ x
  · apply (mul_le_mul_iff_right₀ (pow_pos hk 4)).mp
    calc
      k^4*√x ≤ 1+(k^4*√x)^4 := by
        set y := k^4*√x
        nlinarith only [sq_nonneg (y-1), sq_nonneg (y^2-1), sq_nonneg (y^2)]
      _ = _ := by
        rw [mul_pow, show √x^4 = (√x^2)^2 by ring, Real.sq_sqrt hx]
        field_simp
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]; positivity

/-- Sum the high/crude and no-high estimates on the very same native times. -/
private theorem sum_records {ι : Type*} (S : Finset ι) (high : ι → Prop) [DecidablePred high]
    (T X Y Z : ι → ℝ) {d k : ℝ} (hd : 0 ≤ d) (hk : 0 < k)
    (hyes : ∀ t ∈ S, high t → T t ≤ 12*d*k)
    (hno : ∀ t ∈ S, ¬high t → T t ≤ 3*d*k*(√(X t)+√(Y t)+√(Z t))) :
    (∑ t ∈ S, T t) ≤ 12*d*k*(S.filter high).card + (9/k^3)*(d*S.card) +
      3*k^13*(d*(∑ t ∈ S, X t^2) + d*(∑ t ∈ S, Y t^2) + d*(∑ t ∈ S, Z t^2)) := by
  let M (t : ι) := d*(X t)^2 + d*(Y t)^2 + d*(Z t)^2
  have hstep (t : ι) (ht : t ∈ S) : T t ≤
      (if high t then 12*d*k else 0) + (9/k^3)*d + 3*k^13*M t := by
    by_cases hh : high t
    · rw [if_pos hh]
      calc
        _ ≤ _ := hyes t ht hh
        _ ≤ 12*d*k+(9/k^3)*d := le_add_of_nonneg_right (by positivity)
        _ ≤ _ := le_add_of_nonneg_right (by dsimp only [M]; positivity)
    · rw [if_neg hh, zero_add]
      calc
        _ ≤ _ := hno t ht hh
        _ ≤ 3*d*k*((1/k^4+k^12*X t^2)+(1/k^4+k^12*Y t^2)+(1/k^4+k^12*Z t^2)) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (sqrt_budget hk _) (sqrt_budget hk _))
            (sqrt_budget hk _)) (by positivity)
        _ = _ := by dsimp only [M]; field_simp; ring
  apply (sum_le_sum hstep).trans_eq
  simp only [M, sum_add_distrib, ←sum_filter high, sum_const, nsmul_eq_mul, ←mul_sum]
  ring

variable {α : Type*} {E : Finset α} {c : α → Dirs} {P N K : ℕ}

/-- The scale gives both the short complementary comb and a negligible zero shift. -/
private theorem short_bounds (H : Family E c P N K) (i : α) (hi : i ∈ E) :
    (c i).q ≤ N ∧ (c i).u*(c i).v ≤ N ∧ (c i).q*K^3 ≤ N := by
  let C := c i
  have hp := (H.proper i hi).2.2.2.2.2.2
  have hu : C.u ≤ C.q := (Nat.pow_le_pow_iff_left two_ne_zero).mp (by dsimp [C]; omega)
  have hv : C.v ≤ C.q := (Nat.pow_le_pow_iff_left two_ne_zero).mp (by dsimp [C]; omega)
  have hKP : K ≤ P := (Nat.le_self_pow (by decide : 4 ≠ 0) K).trans H.short
  have h16 : 16 ≤ P := ((by decide : 16 ≤ 65536).trans H.bigK).trans hKP
  have hP : 0 < P := by omega
  have hq : C.q ≤ P^3 := calc
    _ ≤ 16*P^2 := (H.heights i hi).2
    _ ≤ P*P^2 := Nat.mul_le_mul_right _ h16
    _ = _ := by ring
  have h6 : P^3*P^3 ≤ N := calc
    _ = P^6 := by ring
    _ ≤ N := H.scale ▸ Nat.pow_le_pow_right hP (by decide)
  exact ⟨hq.trans (H.scale ▸ Nat.pow_le_pow_right hP (by decide)),
    (Nat.mul_le_mul (hu.trans hq) (hv.trans hq)).trans h6,
    (Nat.mul_le_mul hq (Nat.pow_le_pow_left hKP 3)).trans h6⟩

/-- The window and the weight always use `q`, not the stride `r`. -/
private def lowMoment (N q r d : ℕ) (f : ℤ → ℂ) (b : ℝ) : ℝ :=
  ((q:ℝ)/N) * ∑ t ∈ times N q, supLow N d f ((r:ℤ)*t) b ^ 2

/-- One chart: diagonal and flat losses, counted high records, and the three native moments. -/
private theorem chart_one (H : Family E c P N K) (f a g w : ℤ → ℂ)
    (hf : slot N f) (ha : slot N a) (hg : slot N g) (hw : slot N w)
    (b : ℝ) (i : α) (hi : i ∈ E) :
    ‖chart N (c i) f a g w‖^2 ≤ 135/(K:ℝ)^3 +
      (576*(E.card:ℝ)*K^2/N)*(highTimes N (c i) f g w b).card +
      9*(K:ℝ)^13*(lowMoment N (c i).q (c i).q ((c i).u*(c i).v) f b +
        lowMoment N (c i).q (c i).u ((c i).q*(c i).v) g b +
        lowMoment N (c i).q (c i).v ((c i).q*(c i).u) w b) := by
  classical
  let C := c i
  let k : ℝ := K
  let d := (C.q:ℝ)/N
  let G := (highTimes N C f g w b).card
  let M := lowMoment N C.q C.q (C.u*C.v) f b + lowMoment N C.q C.u (C.q*C.v) g b +
    lowMoment N C.q C.v (C.q*C.u) w b
  have hc : C.Proper := H.proper i hi
  obtain ⟨hqN,hshort,hdiag⟩ := short_bounds H i hi
  have hN := hc.1.trans_le hqN
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hk : 0 < k := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) H.bigK)
  have hd : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) hn.le
  have hd3 : d ≤ 1/k^3 := by
    apply (div_le_div_iff₀ hn (pow_pos hk 3)).mpr
    rw [one_mul]; dsimp only [C,k]; exact_mod_cast hdiag
  have hR : aspect C ≤ k := by
    apply max_le
    · apply (div_le_iff₀ (Nat.cast_pos.mpr hc.2.1)).mpr
      dsimp only [C,k]; exact_mod_cast (H.angle i hi).1
    · apply (div_le_iff₀ (Nat.cast_pos.mpr hc.2.2.1)).mpr
      dsimp only [C,k]; exact_mod_cast (H.angle i hi).2
  have hrec : (∑ t ∈ times N C.q, trilinear N C f g w t) ≤
      12*d*k*G + (9/k^3)*(d*(times N C.q).card) + 3*k^13*M := by
    apply sum_records (times N C.q) (fun t => HighSite N C f g w t b) (trilinear N C f g w)
      (fun t => supLow N (C.u*C.v) f (C.q*t) b) (fun t => supLow N (C.q*C.v) g (C.u*t) b)
      (fun t => supLow N (C.q*C.u) w (C.v*t) b) hd hk
    · intro t _ _
      exact (tri_crude hN hc hshort f g w hf hg hw t).trans (mul_le_mul_of_nonneg_left hR (by positivity))
    · intro t _ ht
      apply (tri_no_high hN hc f g w hf hg hw t b ht).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by positivity)) (by positivity)
  have hcap : (C.q:ℝ) ≤ 16*((E.card:ℝ)*k) := by
    dsimp only [C,k]; exact_mod_cast (H.heights i hi).2.trans (Nat.mul_le_mul_left 16 H.dens)
  have hhigh : 12*d*k ≤ 192*(E.card:ℝ)*k^2/N := calc
    _ = (12*k*C.q)/N := by dsimp only [d]; ring
    _ ≤ (12*k*(16*((E.card:ℝ)*k)))/N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (by positivity)) hn.le
    _ = _ := by ring
  calc
    ‖chart N C f a g w‖^2 ≤ 27*d + 3 * ∑ t ∈ times N C.q, trilinear N C f g w t := by
      simpa only [d, mul_div_assoc] using P773ChartCS.chart_bound_strong hc hqN f a g w hf ha hg hw
    _ ≤ 27*(1/k^3) + 3 * ((192*(E.card:ℝ)*k^2/N)*G + (9/k^3)*4 + 3*k^13*M) := by
      apply add_le_add (mul_le_mul_of_nonneg_left hd3 (by norm_num)) (mul_le_mul_of_nonneg_left _ (by norm_num))
      exact hrec.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hhigh (Nat.cast_nonneg G))
        (mul_le_mul_of_nonneg_left (times_weight hN C.q) (by positivity : 0 ≤ 9/k^3))) le_rfl)
    _ = 135/k^3 + (576*(E.card:ℝ)*k^2/N)*G + 9*k^13*M := by ring


/-- Cauchy in the label, in the precise normalization of the signal. -/
private theorem signal_sq {α : Type*} (E : Finset α) (s : α → ℝ) {k : ℝ}
    (hm : 0 < (E.card:ℝ)) (hk : 0 < k) (hs : (E.card:ℝ) ≤ k*∑ i ∈ E, s i) :
    (E.card:ℝ)/k^2 ≤ ∑ i ∈ E, s i^2 := by
  have hcs : (∑ i ∈ E, s i)^2 ≤ (E.card:ℝ)*(∑ i ∈ E, s i^2) := sq_sum_le_card_mul_sum_sq
  have h := pow_le_pow_left₀ hm.le hs 2
  rw [mul_pow] at h
  apply (div_le_iff₀ (pow_pos hk 2)).mpr
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    _ = (E.card:ℝ)^2 := by ring
    _ ≤ k^2*((E.card:ℝ)*(∑ i ∈ E, s i^2)) := h.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
    _ = _ := by ring

private theorem absorb {m n k G : ℝ} (hm : 0 < m) (hn : 0 < n) (hk : 65536 ≤ k)
    (hG : 0 ≤ G) (he : m/k^2 ≤ m*(135/k^3) + (576*m*k^2/n)*G + 9*k^13*(m/k^48+m/k^48+m/k^48)) :
    n ≤ k^12*G := by
  have hk1 : 1 ≤ k := by linarith
  have hk0 := zero_lt_one.trans_le hk1
  have h35 : 9*k^13*(m/k^48+m/k^48+m/k^48) ≤ 27*m/k^3 := calc
    _ = 27*m/k^35 := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hk1 (by decide))
  have hsmall : m*(135/k^3)+27*m/k^3 ≤ m/(2*k^2) := calc
    _ = (m/k^3)*162 := by ring
    _ ≤ (m/k^3)*(k/2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp
  have hh : m/(2*k^2) ≤ (576*m*k^2/n)*G := by
    have hsplit : m/k^2 = m/(2*k^2) + m/(2*k^2) := by ring
    linarith only [hsplit,h35,hsmall,he]
  have hc : m*n ≤ m*(1152*k^4*G) := calc
    m*n = (m/(2*k^2))*(2*k^2*n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*k^2*n)
    _ = _ := by field_simp; ring
  have hkpow : 1152*k^4 ≤ k^12 := calc
    _ ≤ k*k^4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = k^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ hk1 (by decide)
  exact ((mul_le_mul_iff_right₀ hm).mp hc).trans (mul_le_mul_of_nonneg_right hkpow hG)

/-- From the label signal and the three native low moments, there are at least
`N/K^12` distinct `(label, nonzero time)` records admitting one joint high site. -/
theorem count_of_moments (H : Family E c P N K) (f a g w : ℤ → ℂ)
    (hf : slot N f) (ha : slot N a) (hg : slot N g) (hw : slot N w)
    (signal : (E.card:ℝ) ≤ (K:ℝ) * ∑ i ∈ E, ‖chart N (c i) f a g w‖)
    (mq : (∑ i ∈ E, ((c i).q:ℝ)/N * ∑ t ∈ times N (c i).q,
      supLow N ((c i).u*(c i).v) f (((c i).q:ℤ)*t) (1/(K:ℝ)^96) ^ 2) ≤ (E.card:ℝ)/(K:ℝ)^48)
    (mu : (∑ i ∈ E, ((c i).q:ℝ)/N * ∑ t ∈ times N (c i).q,
      supLow N ((c i).q*(c i).v) g (((c i).u:ℤ)*t) (1/(K:ℝ)^96) ^ 2) ≤ (E.card:ℝ)/(K:ℝ)^48)
    (mv : (∑ i ∈ E, ((c i).q:ℝ)/N * ∑ t ∈ times N (c i).q,
      supLow N ((c i).q*(c i).u) w (((c i).v:ℤ)*t) (1/(K:ℝ)^96) ^ 2) ≤ (E.card:ℝ)/(K:ℝ)^48) :
    N ≤ K^12 * (goodRecords E c N f g w (1/(K:ℝ)^96)).card := by
  classical
  let k : ℝ := K
  let m : ℝ := E.card
  let b := 1/k^96
  let D := 576*m*k^2/N
  let G (i : α) := (highTimes N (c i) f g w b).card
  let Q (i : α) := lowMoment N (c i).q (c i).q ((c i).u*(c i).v) f b
  let U (i : α) := lowMoment N (c i).q (c i).u ((c i).q*(c i).v) g b
  let V (i : α) := lowMoment N (c i).q (c i).v ((c i).q*(c i).u) w b
  change (∑ i ∈ E, Q i) ≤ m/k^48 at mq
  change (∑ i ∈ E, U i) ≤ m/k^48 at mu
  change (∑ i ∈ E, V i) ≤ m/k^48 at mv
  have hG : (∑ i ∈ E, (G i:ℝ)) = ((goodRecords E c N f g w b).card:ℝ) := by
    rw [goodRecords_card, Nat.cast_sum]
  have hi (i : α) (hi : i ∈ E) : ‖chart N (c i) f a g w‖^2 ≤
      135/k^3 + D*(G i:ℝ) + 9*k^13*(Q i+U i+V i) := chart_one H f a g w hf ha hg hw b i hi
  have hK : 0 < K := lt_of_lt_of_le (by decide) H.bigK
  have hP := (pow_pos hK 4).trans_le H.short
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (H.scale ▸ pow_pos hP 32)
  have hm : 0 < m := Nat.cast_pos.mpr (Nat.pos_of_mul_pos_right ((pow_pos hP 2).trans_le H.dens))
  have hk : 65536 ≤ k := by dsimp only [k]; exact_mod_cast H.bigK
  have h : m/k^2 ≤ m*(135/k^3) + D*(goodRecords E c N f g w b).card + 9*k^13*(m/k^48+m/k^48+m/k^48) := calc
    _ ≤ ∑ i ∈ E, ‖chart N (c i) f a g w‖^2 :=
      signal_sq E (fun i => ‖chart N (c i) f a g w‖) hm (Nat.cast_pos.mpr hK) signal
    _ ≤ _ := sum_le_sum hi
    _ = m*(135/k^3) + D*(goodRecords E c N f g w b).card +
        9*k^13*((∑ i ∈ E, Q i) + (∑ i ∈ E, U i) + (∑ i ∈ E, V i)) := by
      simp only [sum_add_distrib, ←mul_sum, sum_const, nsmul_eq_mul, hG, m]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add mq mu) mv)
      (by positivity)) _
  have hfin : (N:ℝ) ≤ (K:ℝ)^12*((goodRecords E c N f g w (1/(K:ℝ)^96)).card:ℝ) :=
    absorb hm hn hk (Nat.cast_nonneg _) h
  exact_mod_cast hfin

end
end P773Gate
