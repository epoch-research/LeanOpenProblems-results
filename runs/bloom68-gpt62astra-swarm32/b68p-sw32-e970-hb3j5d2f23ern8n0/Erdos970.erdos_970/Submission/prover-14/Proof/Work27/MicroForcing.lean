import Submission.Proof.Work27.AntichainGain
import Submission.Proof.W18.Charge18

/-!
# Forcing a signed floor remainder on the true micro row

The length is the integer `M`, and the starting point `x : ℤ` is the same in
*every* term. The scale `k` and the lower threshold for `B` are chosen before
both. Only the gain, slab and support laws from `Work27.AntichainGain` are
analytic inputs; the replacement inequality is a theorem of `W18.Charge18`.

`Budget18.Safe` is needed at the minus root: a prime below the cutoff must
pass its square test. It follows from the physical bound `w ≤ √M` (even its
ceiling suffices), or from `2 ≤ param`. `Good` and `param ≤ 4` alone are not
a substitute. There is no square-cutoff assumption on the signed origin.
-/

namespace Pass31.Inner27
open Finset Real Filter

abbrev rowState (M w : ℕ) : State := ⟨(M : ℝ),w,false⟩

/-- This also handles the strict real cutoff, encoded as its natural ceiling. -/
theorem safe_of_le_ceil_sqrt {M w : ℕ} (hw : w ≤ ⌈sqrt (M : ℝ)⌉₊) :
    Budget18.Safe (rowState M w) :=
  fun _ p hp hpr => Budget18.safe_sqrt M (Nat.cast_nonneg M) rfl p (lt_of_lt_of_le hp hw) hpr

theorem safe_of_le_sqrt {M w : ℕ} (hw : (w : ℝ) ≤ sqrt M) : Budget18.Safe (rowState M w) :=
  safe_of_le_ceil_sqrt (by exact_mod_cast hw.trans (Nat.le_ceil _))

/-- Alternative for callers carrying the lower half of the compact parameter range. -/
theorem safe_of_two_le_param {s : State} (hs : s.Good) (h : 2 ≤ s.param) : Budget18.Safe s := by
  have hw : 0 < (s.w : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hs.1)
  have he : 0 < s.E := hw.trans_le hs.2
  have hlog : 2 * log s.w ≤ log s.E := (le_div_iff₀ (Good.log_w_pos hs)).mp h
  have hsq : (s.w : ℝ)^2 ≤ s.E := (log_le_log_iff (pow_pos hw _) he).mp (by simpa [log_pow] using hlog)
  intro _ p hp _
  exact (pow_le_pow_left₀ (Nat.cast_nonneg p) (by exact_mod_cast hp.le) 2).trans hsq

/-- `relevel` retains the phase. It agrees with `up` *at a target*, not on
arbitrary paths of this minus-root tree. -/
theorem relevel_eq_up_of_target {t : ℝ} {e : State} (ht : Target t e) (L : ℝ) (k : ℕ) :
    Budget18.relevel e (e.E*L^k) = up e L k := by
  simp only [Budget18.relevel, up, ht.phase]

/-- W18's full signed extended floor remainder (not the absolute sum of
its terms, and with no extra `M / ps.prod` multiplier on any remainder). -/
noncomputable def microRemainder (x : ℤ) (M w : ℕ) (L : ℝ) (k : ℕ) : ℝ :=
  let s := rowState M w
  ∑ ps ∈ s.targetPaths (innerTime L k), Budget18.remainderSum x M ps.prod (up (endState s ps) L k)

/-- The actual replacement inequality at the integer row level. No root
compactness or asymptotic analytic input is required in this finite lemma. -/
theorem true_replacement_budget (x : ℤ) (M w : ℕ) {L : ℝ} (hL : 1 ≤ L) (k : ℕ)
    (hs : Budget18.Safe (rowState M w)) :
    microRemainder x M w L k ≤ Budget18.sift x M 1 w - M*Budget18.main (rowState M w) +
      2*(rowState M w).paths.card - gainSum Budget18.main (rowState M w) L k := by
  let s := rowState M w
  let t := innerTime L k
  let D := fun ps => (endState s ps).E*L^k
  let ex := fun ps => Budget18.relevel (endState s ps) (D ps)
  have hD (ps) (_ : ps ∈ s.targetPaths t) : (endState s ps).E ≤ D ps := by
    apply le_mul_of_one_le_right _ (one_le_pow₀ hL)
    rw [endState_E]; exact div_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg _)
  have eqOn (ps) (hp : ps ∈ s.targetPaths t) : ex ps = up (endState s ps) L k :=
    relevel_eq_up_of_target (mem_targetPaths.mp hp).2 L k
  have h := Budget18.extended_remainder x M s hs rfl t D hD
  have hrem : (∑ ps ∈ s.targetPaths t, Budget18.remainderSum x M ps.prod (ex ps)) =
      microRemainder x M w L k := sum_congr rfl fun ps hp => congrArg _ (eqOn ps hp)
  have hgain : (∑ ps ∈ s.targetPaths t, ((M:ℝ)/ps.prod)*
      (Budget18.main (ex ps) - Budget18.main (endState s ps))) = gainSum Budget18.main s L k := by
    apply sum_congr rfl; intro ps hp; rw [eqOn ps hp]
  rwa [← hrem, ← hgain]

/-- The two kinds of row count used downstream: numerator at offset `n` and
physical integer `x+n`. This bijection works even for intervals crossing zero. -/
theorem card_interval_eq_offsets (x : ℤ) (M : ℕ) (P : ℤ → Prop) [DecidablePred P] :
    ((Ioc x (x+M)).filter P).card = ((Icc 1 M).filter (fun n : ℕ => P (x+n))).card := by
  refine card_bij' (fun i _ => (i-x).toNat) (fun n _ => x+(n:ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_Ioc, mem_Icc] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, by rw [show x+((i-x).toNat:ℤ) = i by omega]; exact hi.2⟩
  · intro n hn
    simp only [mem_filter, mem_Ioc, mem_Icc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  · intro i hi; simp only [mem_filter, mem_Ioc] at hi; omega
  · intro n _; omega

/-- The one-based row counted by the grid. The modulus is a *natural*
product before casting to either `ℤ` or `ℝ`. -/
def offsetRow (d : ℕ) (x : ℤ) (M : ℕ) : ℕ :=
  ((Icc 1 M).filter (fun n : ℕ => (d:ℤ) ∣ x+n)).card

theorem test_eq_offsetRow (x : ℤ) (M d : ℕ) : Budget18.test x M d = (offsetRow d x M : ℝ) := by
  exact congrArg ((↑) : ℕ → ℝ) (card_interval_eq_offsets x M fun i => (d:ℤ) ∣ i)

/-- In particular, `sift x M 1 w` is literally the count of local survivors
for the true CRT labels, not the signed subtree polynomial. -/
theorem sift_one_eq_offsets (x : ℤ) (M w : ℕ) : Budget18.sift x M 1 w =
    ((((Icc 1 M).filter (fun n : ℕ => ∀ p < w, Nat.Prime p → ¬ (p:ℤ) ∣ x+n)).card : ℕ) : ℝ) := by
  simp only [Budget18.sift, Budget18.sifted, Budget18.multiples, Nat.cast_one, one_dvd, filter_true]
  exact congrArg ((↑) : ℕ → ℝ) (card_interval_eq_offsets x M _)

/-- Numeric `T` and the exact discrepancy input to the downstream selector.
This is just an expansion/reindexing of W18's signed sum, not a box choice. -/
noncomputable def rowSum (x : ℤ) (M w : ℕ) (L : ℝ) (k : ℕ) (T : ℝ) : ℝ :=
  let s := rowState M w
  ∑ ps ∈ s.targetPaths (T*log L), ∑ qs ∈ (up (endState s ps) L k).paths,
    (-1:ℝ)^qs.length * ((offsetRow (ps.prod*qs.prod) x M : ℝ) - (M:ℝ)/(ps.prod*qs.prod : ℕ))

theorem microRemainder_eq_rowSum (x : ℤ) (M w : ℕ) (L : ℝ) (k : ℕ) :
    microRemainder x M w L k = rowSum x M w L k (100*(k:ℝ)) := by
  simp only [microRemainder, Budget18.remainderSum, innerTime, rowSum, test_eq_offsetRow]

/-- The fixed parameter order and arity room in `select_parameters`. -/
def Parameters (P : ℕ → ℝ → ℝ → Prop) : Prop :=
  ∃ (k : ℕ), 1 ≤ k ∧ ∃ B₀ ≥ (2:ℝ), ((1.1:ℝ)*2^(120*k+5)+1)*(100*k) ≤ B₀ ∧
    ∀ B ≥ B₀, ∀ᶠ L : ℝ in atTop, P k B L

/-- The conclusion for a whole late family of physical rows. The startup in
`L` may depend on `A, k, B` but not on `M`, `w`, or `x`. -/
def MicroForcing (A : ℝ) : Prop := Parameters fun k B L => ∀ (M w : ℕ) (x : ℤ),
  let s := rowState M w
  s.Good → s.param ≤ 4 → Budget18.Safe s → L^B/2 ≤ (M:ℝ) →
  Budget18.sift x M 1 w ≤ M*Budget18.main s + A*M*log L/(log M)^2 →
  microRemainder x M w L k ≤ -(log L)*((M:ℝ)/(log M)^2) ∧
    (M:ℝ)/(log M)^2 ≤ |microRemainder x M w L k|

/-- Turn the scalar selector into forcing on the actual W18 signed remainder.
The scalar argument is exactly the result of `select_parameters`, with the
three W31 laws specialized at the literal signed `Budget18.main`. -/
theorem micro_forcing_of_parameters {A : ℝ}
    (h : Parameters fun k B L => ∀ (s : State) (S Z : ℝ), s.Good → s.param ≤ 4 → L^B/2 ≤ s.E →
      S ≤ s.E*Budget18.main s + A*s.E*log L/s.ell^2 →
      Z ≤ S - s.E*Budget18.main s + 2*s.paths.card - gainSum Budget18.main s L k →
      Z ≤ -(log L)*(s.E/s.ell^2) ∧ s.E/s.ell^2 ≤ |Z|) : MicroForcing A := by
  obtain ⟨k,hk,B₀,hB₀,hroom,run⟩ := h
  refine ⟨k,hk,B₀,hB₀,hroom,?_⟩
  intro B hB
  filter_upwards [run B hB, eventually_ge_atTop (1:ℝ)] with L hforce hL
  intro M w x s hs hc hsafe hM hS
  exact hforce s _ _ hs hc hM hS (true_replacement_budget x M w hL k hsafe)

/-- Choose `k` and then `B₀` using the three exact laws; no remainder, floor,
interval budget, or upper bound on the CRT start is taken as a hypothesis. -/
theorem select_micro_forcing (hg : GainAtFour Budget18.main) (hf : SlabAtFour)
    (hn : SupportBound) (A : ℝ) : MicroForcing A :=
  micro_forcing_of_parameters (select_parameters hg hf hn A)

/-- Numeric-`T` physical form. In the micro window the upper cutoff bound
(including a possible ceiling) supplies safety without a charge-law input.
Here the first conclusion is strictly negative, and the second is `hErr`.
The weaker first bound `rowSum ≤ -M/log²M` is bundled for signed callers. -/
def RowForcing (A : ℝ) : Prop := Parameters fun k B L => ∀ (M w : ℕ) (x : ℤ),
  let s := rowState M w
  s.Good → s.param ≤ 4 → w ≤ ⌈sqrt (M:ℝ)⌉₊ → L^B/2 ≤ (M:ℝ) →
  Budget18.sift x M 1 w ≤ M*Budget18.main s + A*M*log L/(log M)^2 →
  let R := rowSum x M w L k (100*(k:ℝ))
  let Q := (M:ℝ)/(log M)^2
  R ≤ -(log L)*Q ∧ Q ≤ |R| ∧ R ≤ -Q ∧ R < 0

theorem MicroForcing.rows {A : ℝ} (h : MicroForcing A) : RowForcing A := by
  obtain ⟨k,hk,B₀,hB₀,hroom,run⟩ := h
  refine ⟨k,hk,B₀,hB₀,hroom,?_⟩
  intro B hB
  filter_upwards [run B hB, eventually_ge_atTop (exp 1)] with L hf hL
  intro M w x s hs hc hw hM hS
  have h := hf M w x hs hc (safe_of_le_ceil_sqrt hw) hM hS
  rw [microRemainder_eq_rowSum] at h
  have hlog : 1 ≤ log L := by simpa only [log_exp] using log_le_log (exp_pos 1) hL
  have he : 0 < (M:ℝ) := lt_of_lt_of_le (by exact_mod_cast zero_lt_two.trans_le hs.1) hs.2
  have hQ : 0 < (M:ℝ)/(log M)^2 := div_pos he (pow_pos (Good.ell_pos hs) 2)
  have hneg := h.1.trans (by simpa only [neg_mul, one_mul] using
    (neg_le_neg (mul_le_mul_of_nonneg_right hlog hQ.le)))
  exact ⟨h.1,h.2,hneg,hneg.trans_lt (neg_neg_of_pos hQ)⟩

theorem select_row_forcing (hg : GainAtFour Budget18.main) (hf : SlabAtFour)
    (hn : SupportBound) (A : ℝ) : RowForcing A := (select_micro_forcing hg hf hn A).rows

end Pass31.Inner27
