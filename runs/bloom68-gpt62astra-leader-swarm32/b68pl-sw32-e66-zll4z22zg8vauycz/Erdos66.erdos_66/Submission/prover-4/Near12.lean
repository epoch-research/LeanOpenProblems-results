import Submission.Base
import Submission.Rough12

/-! # Deterministic interpolation of a neighboring raw pair's normalized mean

This module compares the sum of *independent-pair* marginals (i.e. with the
product weight even on loops) over an actual pair set `M.pairs n t s` to its
archimedean target.  The diagonal discrepancy from literal activation must be
handled separately.  The modular mean assumption is on the single finite range
`[0,P)`.  All stage endpoints and key indices are the concrete `Roll.Model` ones.
-/
namespace Erdos66.Roll.Near12
open Finset Erdos66.PeriodicTransfer
variable (M : Model)

/-- Input for a digit coordinate is periodic as soon as the whole corresponding
mixed-radix digit (offset and digit modulus) divides the period. -/
lemma div_mod_in_mod (a P d q : ℕ) (h : d*q ∣ P) : a%P / d % q = a/d%q := by
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h, Nat.mod_mul_right_div_self]

lemma U_step_dvd {c t : ℕ} (hct : c ≤ t) : M.U c ∣ M.U t := by
  induction t, hct using Nat.le_induction with
  | base => rfl
  | succ t _ ih => exact dvd_trans ih (by simp [Model.U])

lemma xy_mod_period {c P : ℕ} (h : M.U (c+1) ∣ P) (a : ℕ) :
    M.x c (a%P) = M.x c a ∧ M.y c (a%P) = M.y c a := by
  constructor
  · simp only [Model.x, Model.block, Nat.div_div_eq_div_mul]
    apply div_mod_in_mod; apply dvd_trans _ h
    exact ⟨M.b c * M.p c, by simp [Model.U, Model.rad, Nat.mul_assoc, pow_two]⟩
  · simp only [Model.y, Model.block, Nat.div_div_eq_div_mul]
    apply div_mod_in_mod; apply dvd_trans _ h
    simp [Model.U, Model.rad, Nat.mul_assoc, pow_two]

/-- Concrete periodicity, including dependence of the scope on the low label. -/
lemma raw_mod_iff {t P : ℕ} (hU : M.U t ∣ P) (hlabel : M.k t ∣ P) (a : ℕ) :
    M.raw t (a%P) ↔ M.raw t a := by
  have hh : M.label t (a%P) = M.label t a := Nat.mod_mod_of_dvd _ hlabel
  apply forall_congr'; intro c; apply forall_congr'; intro hc
  have hc' : c<t := (mem_Ico.mp hc).2
  rcases xy_mod_period M (dvd_trans (U_step_dvd M hc') hU) a with ⟨hx,hy⟩
  rw [hx,hy,hh]

/-- Residue complement used in the finite modular period sum. -/
def comp (P n x : ℕ) : ℕ := (n%P+P-x%P)%P

lemma comp_of_le {P x n : ℕ} (hP : 0 < P) (hx : x ≤ n) : comp P n x = (n-x)%P := by
  unfold comp
  apply Nat.ModEq.add_right_cancel (n:=P) (Nat.ModEq.refl (x%P))
  have hmod := Nat.mod_lt x hP
  have hn : x%P ≤ n%P+P := by omega
  simp only [Nat.ModEq, Nat.sub_add_cancel hn, Nat.add_mod_right, Nat.mod_mod,
    Nat.add_mod_mod, Nat.sub_add_cancel hx]

/-- Finite raw pair test extended periodically in the first summand, scaled so
that its expected average in the stable regime is one. -/
noncomputable def table (P n t s i : ℕ) : ℝ :=
  open scoped Classical in
  if M.raw t (i%P) ∧ M.raw s (comp P n i) then (M.den t : ℝ) * M.den s else 0

lemma table_periodic (P n t s : ℕ) : Function.Periodic (table M P n t s) P := by
  intro x; unfold table comp; rw [Nat.add_mod_right x P]

lemma table_nonneg (P n t s i : ℕ) : 0 ≤ table M P n t s i := by
  simp only [table]; split_ifs <;> positivity

open scoped Classical in
lemma table_eq_ite {P n t s : ℕ} (hP : 0 < P) (ht : M.U t ∣ P) (hs : M.U s ∣ P)
    (hkt : M.k t ∣ P) (hks : M.k s ∣ P) {i : ℕ} (hi : i ≤ n) :
    table M P n t s i = if M.raw t i ∧ M.raw s (n-i) then (M.den t:ℝ)*M.den s else 0 := by
  rw [table, comp_of_le hP hi, raw_mod_iff M ht hkt, raw_mod_iff M hs hks]

/-- Exact interval for the first summands when `keep=True`. -/
def lo (n t s : ℕ) : ℕ := max (M.N t) (n+1 - M.N (s+1))
def hi (n t s : ℕ) : ℕ := min (n+1) (min (M.N (t+1)) (n+1-M.N s))
def bin (n t s : ℕ) : Finset ℕ := Ico (lo M n t s) (hi M n t s)

lemma mem_bin {n t s x : ℕ} : x∈bin M n t s ↔
    x ≤ n ∧ M.N t ≤ x ∧ x < M.N (t+1) ∧ M.N s ≤ n-x ∧ n-x < M.N (s+1) := by
  simp only [bin,lo,hi,mem_Ico, max_le_iff,lt_min_iff]; omega

open scoped Classical in
lemma pairs_sum_eq_bin (n t s : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ e ∈ M.pairs n t s (fun _ _ ↦ True), F e.1 e.2 =
    ∑ x∈bin M n t s, if M.raw t x ∧ M.raw s (n-x) then F x (n-x) else 0 := by
  classical
  simp only [Model.pairs, sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, and_true]
  have hbin : bin M n t s = (range n.succ).filter (fun x ↦ x∈bin M n t s) := by
    ext x; simp [mem_bin]
  conv_rhs => rw [hbin,sum_filter]
  apply sum_congr rfl; intro x hx
  have hx' := Nat.lt_succ_iff.mp (mem_range.mp hx)
  by_cases hb : x ∈ bin M n t s
  · rcases (mem_bin M).mp hb with ⟨_,h1,h2,h3,h4⟩
    simp [hb,h1,h2,h3,h4]
  · rw [if_neg hb]
    apply if_neg
    intro h
    exact hb ((mem_bin M).mpr ⟨hx',h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)

/-- Finite-period raw ordered counts including all labels (no arch cutoff). -/
noncomputable def rawCycle (P n t s : ℕ) : ℕ := by
  classical
  exact ((range P).filter (fun i ↦ M.raw t i ∧ M.raw s (comp P n i))).card

lemma table_sum (P n t s : ℕ) :
    Erdos66.PeriodicTransfer.block (table M P n t s) 0 P =
      (rawCycle M P n t s : ℝ) * (M.den t:ℝ) * M.den s := by
  classical
  simp only [Erdos66.PeriodicTransfer.block, table, Nat.zero_add]
  rw [show ∑ i ∈ range P, (if M.raw t (i%P) ∧ M.raw s (comp P n i) then (M.den t:ℝ)*M.den s else 0) =
    ∑ i ∈ range P, (if M.raw t i ∧ M.raw s (comp P n i) then (M.den t:ℝ)*M.den s else 0) by
      apply sum_congr rfl; intro i hi; simp only [Nat.mod_eq_of_lt (mem_range.mp hi)]]
  rw [← sum_filter]; simp [rawCycle, mul_assoc]

/-- Product-rate surrogate, keeping diagonal and bad edges as independent for now. -/
noncomputable def idealMean (rate : Key → ℝ) (n t s : ℕ) : ℝ :=
    ∑ e ∈ M.pairs n t s (fun _ _ ↦ True), rate (M.key t e.1)*rate (M.key s e.2)

/-- Unweighted order of summation in a single common-period mask bin. -/
lemma idealMean_eq (rate : Key → ℝ) {A : ℕ → ℝ} {P n t s : ℕ} (hP : 0 < P)
    (ht : M.U t ∣ P) (hs : M.U s ∣ P) (hkt : M.k t ∣ P) (hks : M.k s ∣ P)
    (hqt : ∀ x, M.N t ≤ x → x < M.N (t+1) → rate (M.key t x) = M.den t * profile A (cellStart (M.U t) x))
    (hqs : ∀ x, M.N s ≤ x → x < M.N (s+1) → rate (M.key s x) = M.den s * profile A (cellStart (M.U s) x)) :
    idealMean M rate n t s = ∑ x ∈ bin M n t s,
       (profile A (cellStart (M.U t) x) * profile A (cellStart (M.U s) (n-x))) * table M P n t s x := by
  unfold idealMean; rw [pairs_sum_eq_bin M n t s (fun x y ↦ rate (M.key t x) * rate (M.key s y))]
  apply sum_congr rfl; intro x hx
  obtain ⟨hxn,h1,h2,h3,h4⟩ := (mem_bin M).mp hx
  rw [table_eq_ite M hP ht hs hkt hks hxn, hqt x h1 h2, hqs (n-x) h3 h4]
  split_ifs <;> ring

lemma prefix_pos (t : ℕ) : 0 < M.U t := by
  induction t with
  | zero => exact M.seed_pos
  | succ c ih => exact Nat.mul_pos ih (pow_pos (Nat.mul_pos (M.b_pos _) (M.prime_p _).pos) _)

/-- Main deterministic center estimate for a neighboring stage-pair. The modulus
is the larger top prefix. The *only modular counting input* is closeness to one
of the normalized raw full-cycle count; no assumptions about bad/diagonal tags.
The cut can be exactly `N_(epoch n-1)`, or any smaller common lower bound. -/
theorem idealMean_close (rate : Key → ℝ) {A : ℕ → ℝ} {n t s cut : ℕ} {ρ : ℝ}
    (hkt : M.k t ∣ M.U t) (hks : M.k s ∣ M.U s)
    (hA : Antitone A) (hAn : ∀ j, 0 ≤ A j) (hAb : ∀ j, A j ≤ 1/Real.sqrt (j+1:ℝ))
    (hlocal : ∀ {i j : ℕ} {C : ℝ}, 0 < i → i ≤ j → 1 ≤ C → (j:ℝ) ≤ C*i →
       profile A j ≤ C*profile A i ∧ profile A i ≤ C*profile A j)
    (hcut_t : cut ≤ M.N t) (hcut_s : cut ≤ M.N s) (hslack : 2 * M.U (max t s) ≤ cut)
    (hqt : ∀ x, M.N t ≤ x → x < M.N (t+1) → rate (M.key t x) = M.den t * profile A (cellStart (M.U t) x))
    (hqs : ∀ x, M.N s ≤ x → x < M.N (s+1) → rate (M.key s x) = M.den s * profile A (cellStart (M.U s) x))
    (hflat : |(rawCycle M (M.U (max t s)) n t s : ℝ) * M.den t * M.den s / M.U (max t s) - 1| ≤ ρ) :
    let P : ℝ := M.U (max t s)
    let δ := (1+2*P/cut)^2-1
    let W := ∑ x ∈ bin M n t s, profile A x*profile A (n-x)
    |idealMean M rate n t s - W| ≤
      (ρ+δ*(1+ρ))*W + (1+δ)*(3*(1+ρ)*P/(cut+1:ℝ)*Real.log (n+1:ℝ)) := by
  intro P δ W
  let Q := M.U (max t s)
  have hP := prefix_pos M (max t s)
  have ht : M.U t ∣ Q := U_step_dvd M (le_max_left t s)
  have hs : M.U s ∣ Q := U_step_dvd M (le_max_right t s)
  have hF : |Erdos66.PeriodicTransfer.block (table M Q n t s) 0 Q/(Q:ℝ)-1| ≤ ρ := by
    rw [table_sum]; exact hflat
  rw [idealMean_eq M rate hP ht hs (dvd_trans hkt ht) (dvd_trans hks hs) hqt hqs]
  let a := lo M n t s
  let b := hi M n t s
  by_cases h : b ≤ a
  · have hempty : bin M n t s = ∅ := Ico_eq_empty_of_le h
    have hρ : 0 ≤ ρ := (abs_nonneg _).trans hflat
    have hδ : 0 ≤ δ := by
      dsimp [δ]; have : (0:ℝ) ≤ 2*P/cut := by positivity
      nlinarith [sq_nonneg (2*P/cut)]
    have hlog : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by simp)
    simp only [W,hempty,sum_empty, sub_zero,abs_zero, mul_zero,zero_add]
    positivity
  · have hab : a < b := Nat.lt_of_not_ge h
    have hinit : a ∈ bin M n t s := mem_Ico.mpr ⟨le_rfl,hab⟩
    have hlast : b-1 ∈ bin M n t s := mem_Ico.mpr ⟨by change a ≤ b-1; omega, by change b-1 < b; omega⟩
    have hleft := hcut_t.trans ((mem_bin M).mp hinit).2.1
    have hright := hcut_s.trans ((mem_bin M).mp hlast).2.2.2.1
    have hbn : b-1 ≤ n := ((mem_bin M).mp hlast).1
    have hlen : a + (b-a) = b := by omega
    have z := block_coarse_arch_error_normalized hP (table_periodic M Q n t s) (table_nonneg M Q n t s) hF hA hAn hAb hlocal
      (prefix_pos M t) (prefix_pos M s) (Nat.le_of_dvd hP ht) (Nat.le_of_dvd hP hs)
      (by omega : a+(b-a) ≤ n+1) (by omega : cut ≤ a) (by omega : cut + (a+(b-a)) ≤ n+1) hslack
    simpa only [block_eq_Ico, hlen, W, bin, a, b, Q, δ, P] using z

end Erdos66.Roll.Near12
