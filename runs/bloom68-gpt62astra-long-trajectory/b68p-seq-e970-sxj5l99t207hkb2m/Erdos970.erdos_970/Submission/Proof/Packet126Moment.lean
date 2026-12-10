import Submission.Proof.Packet126Egypt
import Submission.Proof.BilinearPhase93

/-! # Unnormalized trial-list moment, averaged over numerical primes

The arbitrary coefficient at a target can mask a whole Cartesian tuple. It
is never redrawn as the trial changes. Apply orthogonality *on its support*,
then charge the surviving words by `thin` or by the prime divisors of their
nonzero numerator. `Bank` can have any bounded normalized rational weights.
-/
namespace Erdos970.Research.Packet126
open Finset LinePack125 BilinearPhase93
noncomputable section

/-- Total character, including a harmless convention at modulus zero. -/
def phase (q : ℕ) (h : ℤ) (v : ZMod q) (n : ℕ) : ℂ :=
  if hq : q = 0 then 0 else
    have : NeZero q := ⟨hq⟩
    ZMod.stdAddChar (v * ((h : ZMod q) * (n : ZMod q)⁻¹))

theorem norm_phase_le (q : ℕ) (h : ℤ) (v : ZMod q) (n : ℕ) : ‖phase q h v n‖ ≤ 1 := by
  by_cases hq : q = 0
  · simp [phase,hq]
  · simp only [phase, dif_neg hq]; exact (Circle.norm_coe _).le

/-- Normalization is by *all* `k^r` Cartesian tuples, not eligible tuples. -/
def trial {r k : ℕ} (s : Names r k) (h : ℤ) (c : ℕ → Pick r k → ℂ)
    (q : ℕ) (v : ZMod q) : ℝ :=
  ‖∑ t, c q t * phase q h v (denom s t)‖ / (k : ℝ)^r

theorem trial_le_one {r k : ℕ} {s : Names r k} {h : ℤ} {c : ℕ → Pick r k → ℂ}
    (hk : 0 < k) {q : ℕ} (hc : ∀ t, ‖c q t‖ ≤ 1) (v : ZMod q) : trial s h c q v ≤ 1 := by
  unfold trial
  apply (div_le_one (by positivity)).mpr
  calc _ ≤ _ := norm_sum_le ..
       _ ≤ ∑ _ : Pick r k, (1 : ℝ) := sum_le_sum fun t _ => by
         rw [norm_mul]; exact mul_le_one₀ (hc t) (norm_nonneg _) (norm_phase_le ..)
       _ = _ := by simp [Pick]

/-- The inner sum is over *all* `v mod q`, without dividing by `q`. -/
def trialMoment {r k : ℕ} (s : Names r k) (h : ℤ) (c : ℕ → Pick r k → ℂ) (j q : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    have : NeZero q := ⟨hq⟩
    ∑ v : ZMod q, trial s h c q v ^ (2*j)

/-- Minimal numerical receipts at one prime, after orthogonality. -/
def pays {r k j : ℕ} (s : Names r k) (q : ℕ) (w : Word r k j) : Prop :=
  thin w ∨ (numerator (fun a => denom s (w a)) ≠ 0 ∧
    (q : ℤ) ∣ numerator (fun a => denom s (w a)))

def receipts {r k j : ℕ} (s : Names r k) (q : ℕ) : Finset (Word r k j) := by
  classical exact univ.filter (pays s q)

/-- At a target, orthogonality is applied on the eligible index subtype;
zero coefficients are not converted into extra resonances at nonunit names. -/
theorem moment_at_prime {r k j q : ℕ} {h : ℤ} (s : Names r k) (c : ℕ → Pick r k → ℂ)
    (sep : Function.Injective s) (hq : q.Prime) (hh : (h : ZMod q) ≠ 0)
    (hc : ∀ t, ‖c q t‖ ≤ 1) (eligible : ∀ t, c q t ≠ 0 →
      (∀ i, (s (i,t i)).Prime) ∧ (denom s t : ZMod q) ≠ 0) :
    trialMoment s h c j q ≤ ((q : ℝ) * (receipts (j := j) s q).card) / ((k : ℝ)^r)^(2*j) := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let T := univ.filter (fun t => c q t ≠ 0)
  let x (t : T) : ZMod q := (h : ZMod q) * (denom s t.val : ZMod q)⁻¹
  let a (t : T) := c q t.val
  have ha (t : T) := eligible t.val (mem_filter.mp t.property).2
  have e (v : ZMod q) : ∑ t, c q t * phase q h v (denom s t) = fourierSum ZMod.stdAddChar x a v := by
    unfold fourierSum
    simp only [phase, dif_neg hq.ne_zero, x, a]
    rw [sum_coe_sort T (fun t => c q t * ZMod.stdAddChar (v * ((h : ZMod q) * (denom s t : ZMod q)⁻¹)))]
    exact (sum_subset (filter_subset _ _) fun t _ ht => by
      have hzero : c q t = 0 := by simpa [T] using ht
      rw [hzero, zero_mul]).symm
  let pairWord (z : (Fin j → T) × (Fin j → T)) : Word r k j :=
    Sum.elim (fun i => (z.1 i).val) (fun i => (z.2 i).val)
  have card : additiveEnergy j x ≤ (receipts (j := j) s q).card := by
    rw [additiveEnergy_eq_card]
    apply card_le_card_of_injOn pairWord
    · intro z hz
      have he := (mem_filter.mp hz).2
      let w := pairWord z
      let n (b : Side j) := denom s (w b)
      have hp (b : Side j) : ∀ i, (s (i,w b i)).Prime := by
        cases b with | inl u => exact (ha (z.1 u)).1 | inr u => exact (ha (z.2 u)).1
      have hu (b : Side j) : (n b : ZMod q) ≠ 0 := by
        cases b with | inl u => exact (ha (z.1 u)).2 | inr u => exact (ha (z.2 u)).2
      apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
      by_cases hz : numerator n = 0
      · exact Or.inl (thin_of_zero sep hp hz)
      · refine Or.inr ⟨hz, dvd_numerator hu ?_⟩
        apply mul_left_cancel₀ hh
        simp only [mul_sum]; exact he
    · intro z _ z' _ he
      exact Prod.ext (funext fun i => Subtype.ext (congrFun he (.inl i)))
        (funext fun i => Subtype.ext (congrFun he (.inr i)))
  have m := fourierSum_moment_le ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar q) j x a (fun t => hc t.val)
  simp only [ZMod.card] at m
  simp only [trialMoment, dif_neg hq.ne_zero, trial, e, div_pow, ← sum_div]
  exact div_le_div_of_nonneg_right (m.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card)
    (Nat.cast_nonneg _))) (by positivity)

/-- Nonzero word bound per tuple from distinct prime divisors. -/
theorem prime_charge {B : Bank} {Y U j : ℕ} (hY : 1 < Y) (low : ∀ q ∈ B.Q, Y ≤ q)
    (n : Side j → ℕ) (hb : ∀ a, n a ≤ U) (hn : numerator n ≠ 0) :
    (B.Q.filter fun q : ℕ => (q : ℤ) ∣ numerator n).card ≤ Nat.log Y (2*j * U^(2*j-1)) := by
  apply (prime_receipts hY hn (fun q (hq : q ∈ B.Q.filter _) =>
    ⟨B.prime q (mem_filter.mp hq).1, low q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩)).2.trans
  exact Nat.log_mono_right (numerator_bound hb)

/-- Explicit (12): `Qhi` times a diagonal fraction and a divisor term.
For the uniform law `W = 1/#B.Q`. `U` bounds one *product*, not the lcm
of the entire packet. -/
def momentBudget (r k j Y U Qhi : ℕ) (W : ℝ) : ℝ :=
  (Qhi : ℝ) * ((j : ℝ)^(2*j*r) / (k : ℝ)^(r*j) + W * Nat.log Y (2*j*U^(2*j-1)))

theorem trial_moment {B : Bank} {r k j Y U Qhi : ℕ} {h : ℤ} {W : ℚ}
    (win : Window B Y W) (upper : ∀ q ∈ B.Q, q ≤ Qhi) (hk : 0 < k)
    (s : Names r k) (sep : Function.Injective s) (size : ∀ t, denom s t ≤ U)
    (c : ℕ → Pick r k → ℂ) (hh : ∀ q ∈ B.Q, (h : ZMod q) ≠ 0)
    (hc : ∀ q ∈ B.Q, ∀ t, ‖c q t‖ ≤ 1) (eligible : ∀ q ∈ B.Q, ∀ t, c q t ≠ 0 →
      (∀ i, (s (i,t i)).Prime) ∧ (denom s t : ZMod q) ≠ 0) :
    ∑ q ∈ B.Q, (B.weight q : ℝ) * trialMoment s h c j q ≤ momentBudget r k j Y U Qhi W := by
  classical
  let D (w : Word r k j) := numerator (fun a => denom s (w a))
  let L := Nat.log Y (2*j*U^(2*j-1))
  let K := ((k : ℝ)^r)^(2*j)
  have hK : 0 < K := by dsimp [K]; positivity
  have nonneg (q) (hq : q ∈ B.Q) : 0 ≤ (B.weight q : ℝ) := by exact_mod_cast B.nonneg q hq
  have total : (∑ q ∈ B.Q, (B.weight q : ℝ)) = 1 := by exact_mod_cast B.total
  have hQ : B.Q.Nonempty := by by_contra! he; simp [he] at total
  obtain ⟨q₀,hq₀⟩ := hQ
  have hW : (0 : ℝ) ≤ W := by exact_mod_cast (B.nonneg _ hq₀).trans (win.cap _ hq₀)
  let pay (q : ℕ) (w : Word r k j) : ℝ := if pays s q w then B.weight q else 0
  let diag (w : Word r k j) : ℝ := if thin w then 1 else 0
  have perWord (w : Word r k j) : ∑ q ∈ B.Q, pay q w ≤ diag w + W * L := by
    by_cases ht : thin w
    · simp only [pay, pays, ht, true_or, if_true, diag, total]
      exact le_add_of_nonneg_right (by positivity)
    · simp only [diag, ht, if_false, zero_add]
      by_cases hd : D w = 0
      · have no (q) : ¬pays s q w := by change ¬(thin w ∨ D w ≠ 0 ∧ _); simp [ht, hd]
        simp only [pay, no, if_false, sum_const_zero]; positivity
      · have e (q) : pay q w = if (q : ℤ) ∣ D w then (B.weight q : ℝ) else 0 := by
          simp [pay, pays, ht, D, show numerator (fun a => denom s (w a)) ≠ 0 from hd]
        simp_rw [e, ← sum_filter]
        calc _ ≤ ∑ _q ∈ B.Q.filter (fun q : ℕ => (q : ℤ) ∣ D w), (W : ℝ) :=
               sum_le_sum fun q hq => by exact_mod_cast win.cap q (mem_filter.mp hq).1
             _ = W * ((B.Q.filter (fun q : ℕ => (q : ℤ) ∣ D w)).card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
             _ ≤ _ := by
               apply mul_le_mul_of_nonneg_left _ hW
               exact_mod_cast prime_charge win.base win.lower _ (fun a => size (w a)) hd
  have receiptSum : ∑ q ∈ B.Q, (B.weight q : ℝ) * (receipts (j := j) s q).card ≤
      ((k^j*j^(2*j))^r : ℕ) + K * (W * L) := calc
    _ = ∑ q ∈ B.Q, ∑ w : Word r k j, pay q w := by
      apply sum_congr rfl; intro q _
      simp [pay, receipts, ← sum_filter, nsmul_eq_mul, mul_comm]
    _ = _ := sum_comm
    _ ≤ ∑ w : Word r k j, (diag w + W * L) := sum_le_sum fun w _ => perWord w
    _ = ((thinWords r k j).card : ℝ) + K * (W * L) := by
      rw [sum_add_distrib]; simp [diag, thinWords, K, Word, Pick, Side, two_mul, nsmul_eq_mul]
    _ ≤ _ := add_le_add_left (by exact_mod_cast card_thinWords r k j hk) _
  calc
    _ ≤ ∑ q ∈ B.Q, (B.weight q : ℝ) * ((Qhi : ℝ) * (receipts (j := j) s q).card / K) := by
      apply sum_le_sum; intro q hq; apply mul_le_mul_of_nonneg_left _ (nonneg q hq)
      exact (moment_at_prime s c sep (B.prime q hq) (hh q hq) (hc q hq) (eligible q hq)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast upper q hq) (by positivity)) hK.le)
    _ = Qhi / K * ∑ q ∈ B.Q, (B.weight q : ℝ) * (receipts (j := j) s q).card := by
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ Qhi / K * (((k^j*j^(2*j))^r : ℕ) + K * (W * L)) :=
      mul_le_mul_of_nonneg_left receiptSum (by positivity)
    _ = _ := by
      dsimp [momentBudget, L, K]; push_cast
      have hkr : (k : ℝ) ≠ 0 := by positivity
      field_simp; ring_nf

end
end Erdos970.Research.Packet126
