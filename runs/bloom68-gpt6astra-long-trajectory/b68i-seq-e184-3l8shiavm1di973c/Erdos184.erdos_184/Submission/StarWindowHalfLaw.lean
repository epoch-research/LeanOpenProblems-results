import Submission.StarWindowHalfProduct

/-!
# Unconditional independent finite puncture process

Every round samples ALL original labels independently; already deleted labels
are ignored. No round is conditioned on success. The final assignment has
exact product survival law `(1-q)^n`, not merely the correct one-point marginals.
-/

set_option linter.unusedSectionVars false
open scoped BigOperators Classical
noncomputable section
namespace StarWindowHalf
open FiniteLaw StarWindowFiniteKernel StarWindowBernoulli
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Constant-probability product law on the original labels. -/
def coin (V : Type*) [Fintype V] [DecidableEq V] (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Distribution (V → Bool) := sample (fun _ => p) (fun _ => h0) (fun _ => h1)

lemma coin_congr {p q : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} {hq0 : 0 ≤ q} {hq1 : q ≤ 1}
    (h : p = q) : coin V p hp0 hp1 = coin V q hq0 hq1 := by
  subst q
  rfl

def full : V → Bool := fun _ => true

def complement (x : V → Bool) : V → Bool := fun v => !(x v)

def thin (x y : V → Bool) : V → Bool := fun v => x v && !(y v)

@[simp] lemma complement_complement (x : V → Bool) : complement (complement x) = x := by
  funext v
  simp [complement]

lemma coin_one : coin V 1 (by norm_num) (by norm_num) = Distribution.pointMass full := by
  apply distribution_ext
  intro x
  by_cases hx : x = full
  · subst x
    simp [coin, sample, piLaw, bernoulli, Distribution.pointMass, full]
  · have hn : ¬ ∀ v, x v = true := by
      intro h
      exact hx (funext h)
    obtain ⟨v, hv⟩ := not_forall.mp hn
    simp only [coin, sample, piLaw, bernoulli, Distribution.pointMass, if_neg hx, sub_self]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

/-- Complementing a product sample changes p to 1-p, on the same labels. -/
lemma coin_complement {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (coin V p h0 h1).map complement = coin V (1 - p) (sub_nonneg.mpr h1) (by linarith) := by
  unfold coin sample complement
  rw [pi_map]
  congr 1
  funext v
  exact bernoulli_not h0 h1

/-- One independent puncture thins a Bernoulli-p set to Bernoulli-p(1-q). -/
lemma coin_thin {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    StarWindowFiniteKernel.bind (coin V p hp0 hp1)
      (fun x => (coin V q hq0 hq1).map (thin x)) =
    coin V (p * (1 - q)) (mul_nonneg hp0 (sub_nonneg.mpr hq1)) (by nlinarith) := by
  unfold coin sample thin
  rw [pi_bind_map (fun _ : V => bernoulli p hp0 hp1)
    (fun _ : V => bernoulli q hq0 hq1) (fun _ a b => a && !b)]
  congr 1
  funext v
  exact bernoulli_thin hp0 hp1 hq0 hq1

/-- Unconditioned transition: the puncture law never depends on a passing event. -/
def kernel (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : V → Bool) :
    Distribution (V → Bool) := (coin V q hq0 hq1).map (thin x)

/-- The genuine finite stage law, defined even after a graph test has failed. -/
def stages (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) : Distribution (V → Bool) :=
  stateLaw (Distribution.pointMass full) (fun _ => kernel q hq0 hq1) n

lemma stages_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    stages (V := V) q hq0 hq1 0 = Distribution.pointMass full := rfl

lemma stages_succ {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    stages (V := V) q hq0 hq1 (n + 1) =
      StarWindowFiniteKernel.bind (stages q hq0 hq1 n) (kernel q hq0 hq1) := rfl

/-- Exact product law, hence independence of ALL final vertex indicators. -/
theorem stages_eq_coin {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    stages (V := V) q hq0 hq1 n = coin V ((1 - q) ^ n)
      (pow_nonneg (sub_nonneg.mpr hq1) n) (pow_le_one₀ (by linarith) (by linarith)) := by
  induction n with
  | zero => simpa only [pow_zero, stages_zero] using (coin_one (V := V)).symm
  | succ n ih =>
    rw [stages_succ, ih]
    exact (coin_thin (V := V) (pow_nonneg (sub_nonneg.mpr hq1) n)
      (pow_le_one₀ (by linarith : 0 ≤ 1 - q) (by linarith)) hq0 hq1).trans
        (coin_congr (pow_succ (1 - q) n).symm)

/-- Deterministic execution of an entire list of independent puncture assignments. -/
def run : (n : ℕ) → History (V → Bool) n → V → Bool
  | 0, _ => full
  | n + 1, h => thin (run n (Fin.init h)) (h (Fin.last n))

@[simp] lemma run_snoc (n : ℕ) (h : History (V → Bool) n) (x : V → Bool) :
    run (n + 1) (Fin.snoc h x) = thin (run n h) x := by simp [run]

/-- The rounds themselves form a product law, not a success-conditioned process. -/
theorem independent_history (μ : Distribution (V → Bool)) (n : ℕ) :
    historyLaw (fun _ _ => μ) n = piLaw (fun _ : Fin n => μ) := by
  apply distribution_ext
  intro h
  change (historyLaw (fun _ _ => μ) n).weight h = ∏ i, μ.weight (h i)
  induction n with
  | zero => simp [historyLaw, Distribution.pointMass, Subsingleton.elim h Fin.elim0]
  | succ n ih =>
    conv_lhs => rw [← Fin.snoc_init_self h]
    rw [historyLaw_weight_snoc, ih, Fin.prod_univ_castSucc]
    rfl

/-- The Markov-state presentation is exactly the pushforward of independent rounds. -/
theorem history_map_run {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    (historyLaw (fun _ _ => coin V q hq0 hq1) n).map (run n) = stages q hq0 hq1 n := by
  induction n with
  | zero =>
    apply ext_expectation
    intro f
    simp only [Distribution.expectation_map, historyLaw, run, stages_zero, expect_pointMass]
  | succ n ih =>
    apply ext_expectation
    intro f
    rw [Distribution.expectation_map, historyLaw_expectation_succ, stages_succ,
      expectation_bind, ← ih, Distribution.expectation_map]
    simp only [run_snoc, kernel, Distribution.expectation_map]

/-- The ordinary half-label law; the complement is NOT a second independent half. -/
def half (V : Type*) [Fintype V] [DecidableEq V] : Distribution (V → Bool) :=
  coin V (1 / 2) (by norm_num) (by norm_num)

lemma half_complement : (half V).map complement = half V := by
  simpa only [half, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] using
    (coin_complement (V := V) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1))

lemma half_prob_complement (P : (V → Bool) → Prop) :
    (half V).prob (fun x => P (complement x)) = (half V).prob P := by
  rw [← prob_map, half_complement]

/-- Unused original-label bits can be discarded exactly at each fixed current graph. -/
lemma coin_restrict {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (U : Finset V) :
    (coin V p h0 h1).map (fun x (v : {v : V // v ∈ U}) => x v) =
      coin {v : V // v ∈ U} p h0 h1 := by
  exact pi_restrict (fun _ : V => bernoulli p h0 h1) (fun v => v ∈ U)

end StarWindowHalf
