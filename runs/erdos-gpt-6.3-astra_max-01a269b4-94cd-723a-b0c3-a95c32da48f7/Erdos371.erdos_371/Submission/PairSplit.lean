import Submission.PadBands

/-!
# Splitting the log-ratio walk over a band

At each prime the two conditional samples either agree or contribute one
of the two signed logarithms. After averaging, the latter moves each have
probability `b q`. To bound their contribution we charge each possible
move to a walk in which both samples agree at that prime.
-/

noncomputable section
namespace ET.PS
open ET.Pad Finset Real

variable {Q S : Finset ℕ} {q : ℕ}

/-- The weighted conditional probability of one specified disagreement. -/
def switchWeight (q x : ℕ) := factor q x * bias x q * (1 - bias x q)

lemma avg_switchWeight (hq : 0 < q) : avg q (switchWeight q) = b q := by
  have := A_pos
  have he : switchWeight q = fun x ↦ if q ∣ x then (q:ℝ) * b q else 0 := by
    funext x
    unfold switchWeight factor bias b
    split_ifs <;> field_simp <;> ring
  rw [he, avg_dvd hq, mul_zero, add_zero, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr hq.ne'

/-- The integrand of `pair`, including the density of the point. -/
def localPair (Q : Finset ℕ) (F : ℝ → ℝ) (x : ℕ) :=
  den Q x * ∑ S ∈ Q.powerset, post Q x S *
    ∑ T ∈ Q.powerset, post Q x T * F (size S - size T)

lemma localPair_periodic (Q : Finset ℕ) (F : ℝ → ℝ) :
    Function.Periodic (localPair Q F) (period Q) := by
  intro x
  simp only [localPair, den_periodic Q x, post_periodic Q x]

lemma post_insert_cases (hn : q ∉ Q) (hS : S ⊆ Q) (x : ℕ) :
    post (insert q Q) x S = (1 - bias x q) * post Q x S ∧
    post (insert q Q) x (insert q S) = bias x q * post Q x S := by
  unfold post coins
  rw [prod_insert hn, if_neg (notMem_mono hS hn), prod_insert hn, if_pos (mem_insert_self ..)]
  refine ⟨rfl, congrArg (bias x q * ·) (prod_congr rfl fun p hp ↦ ?_)⟩
  have h : p ≠ q := by rintro rfl; exact hn hp
  simp [h]

/-- Split both powersets. The two diagonal cases preserve the log-ratio. -/
lemma localPair_insert (h : Safe Q) (hn : q ∉ Q) (hq : 0 < q) (F : ℝ → ℝ) :
    localPair (insert q Q) F = fun x ↦
      (factor q x - 2 * switchWeight q x) * localPair Q F x +
      switchWeight q x * localPair Q (fun t ↦ F (t + log q) + F (t - log q)) x := by
  funext x
  have hd : den (insert q Q) x = factor q x * den Q x := prod_insert hn
  simp only [localPair, hd, sum_powerset_insert hn, mul_add, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S hS ↦ sum_congr rfl fun T hT ↦ ?_
  replace hS := mem_powerset.mp hS
  replace hT := mem_powerset.mp hT
  obtain ⟨eS, eS'⟩ := post_insert_cases hn hS x
  obtain ⟨eT, eT'⟩ := post_insert_cases hn hT x
  rw [eS, eS', eT, eT', size_insert (h.sub hS) (notMem_mono hS hn) hq,
    size_insert (h.sub hT) (notMem_mono hT hn) hq, add_sub_add_left_eq_sub,
    sub_add_eq_sub_sub_swap, add_sub_assoc, add_comm (log q) (size S - size T)]
  unfold switchWeight
  ring

/-- The new prime gives an independent three-point increment. -/
lemma pair_insert (h : Safe Q) (hn : q ∉ Q) (hq : Nat.Prime q) (F : ℝ → ℝ) :
    pair (insert q Q) F = (1 - 2 * b q) * pair Q F +
      b q * (pair Q (fun x ↦ F (x + log q)) + pair Q (fun x ↦ F (x - log q))) := by
  have hc : q.Coprime (period Q) := by
    refine Nat.Coprime.prod_right fun p hp ↦ (Nat.coprime_primes hq (h.prime p hp)).mpr ?_
    rintro rfl
    exact hn hp
  have hper : period (insert q Q) = q * period Q := prod_insert hn
  have hs : Function.Periodic (switchWeight q) q := by
    intro x; simp [switchWeight, factor, bias]
  have hz : Function.Periodic (fun x ↦ factor q x - 2 * switchWeight q x) q := by
    intro x; simp [factor, hs x]
  change avg (period (insert q Q)) (localPair (insert q Q) F) = _
  rw [hper, localPair_insert h hn hq.pos, avg_add,
    PD.avg_crt_mul hq.pos h.pos hc hz (localPair_periodic Q F),
    PD.avg_crt_mul hq.pos h.pos hc hs (localPair_periodic Q _),
    avg_sub, mul_avg, avg_factor hq.pos, avg_switchWeight hq.pos, ← pair_add]
  rfl

lemma b_bounds (hq : 10 * A < (q:ℝ)) :
    0 ≤ 1 - 2 * b q ∧ b q ≤ (1 - 2 * b q) * (2 / q) := by
  have h4 : (4:ℝ) ≤ q := by linarith [A_large]
  have hpos : (0:ℝ) < q := by linarith
  have hb : b q ≤ 1 / q := by
    have := A_pos
    unfold b
    apply (div_le_div_iff₀ (by positivity) hpos).mpr
    nlinarith
  have hm : 1 / 2 ≤ 1 - 2 * b q := by
    linarith [one_div_le_one_div_of_le (by norm_num) h4]
  refine ⟨by linarith, hb.trans ?_⟩
  rw [show 1 / (q:ℝ) = 1 / 2 * (2 / q) by ring]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

lemma pair_agree_le (h : Safe Q) (hn : q ∉ Q) (hq : Nat.Prime q)
    {F : ℝ → ℝ} (hF : ∀ x, 0 ≤ F x) :
    (1 - 2 * b q) * pair Q F ≤ pair (insert q Q) F := by
  have hb : 0 ≤ b q := by have := A_pos; unfold b; positivity
  rw [pair_insert h hn hq]
  refine le_add_of_nonneg_right (mul_nonneg hb ?_)
  exact add_nonneg (pair_nonneg h fun _ ↦ hF _) (pair_nonneg h fun _ ↦ hF _)

/-- Pay for one forced move by restricting the enlarged pair to agreement at `q`. -/
lemma pair_move_le (h : Safe Q) (hn : q ∉ Q) (hq : Nat.Prime q) (hlarge : 10 * A < q)
    {F : ℝ → ℝ} (hF : ∀ x, 0 ≤ F x) :
    b q * pair Q F ≤ (2 / q : ℝ) * pair (insert q Q) F := by
  calc
    _ ≤ ((1 - 2 * b q) * (2 / q)) * pair Q F :=
      mul_le_mul_of_nonneg_right (b_bounds hlarge).2 (pair_nonneg h hF)
    _ = (2 / q : ℝ) * ((1 - 2 * b q) * pair Q F) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pair_agree_le h hn hq hF) (by positivity)

end ET.PS

namespace ET.Pad
open Finset Real

/-- Separate agreement throughout `U` from a sum of single-prime moves,
all tested against the same enlarged pair law. -/
theorem pair_split {Q U : Finset ℕ} (hQ : Safe Q) (hU : Safe U) (hd : Disjoint Q U)
    (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    pair (Q ∪ U) F ≤ agree U * pair Q F + pair (Q ∪ U) (scatter U F) := by
  induction U using Finset.induction_on with
  | empty =>
    unfold scatter
    simp [agree, pair_const hQ]
  | @insert q U hu ih =>
    obtain ⟨hq, hlarge⟩ := hU q (mem_insert_self ..)
    obtain ⟨hn, hd'⟩ := disjoint_insert_right.mp hd
    have hU' := hU.sub (subset_insert q U)
    have hW : Safe (Q ∪ U) := fun p hp ↦ (mem_union.mp hp).elim (hQ p) (hU' p)
    have hnot : q ∉ Q ∪ U := notMem_union.mpr ⟨hn, hu⟩
    let G := fun x : ℝ ↦ F (x + log q) + F (x - log q)
    have hG : ∀ x, 0 ≤ G x := fun _ ↦ add_nonneg (hF _) (hF _)
    have hsc : ∀ x, 0 ≤ scatter U F x := fun _ ↦
      sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (add_nonneg (hF _) (hF _))
    have hmove := PS.pair_move_le hW hnot hq hlarge hG
    have hprior := PS.pair_agree_le hW hnot hq hsc
    have hi := mul_le_mul_of_nonneg_left (ih hU' hd') (PS.b_bounds hlarge).1
    have ha : agree (insert q U) = (1 - 2 * b q) * agree U := prod_insert hu
    have he : scatter (insert q U) F = fun x ↦ (2 / q : ℝ) * G x + scatter U F x := by
      funext x; exact sum_insert hu
    rw [union_insert, ha, he, pair_add, mul_pair, PS.pair_insert hW hnot hq, ← pair_add]
    refine (add_le_add hi hmove).trans ?_
    rw [mul_add, ← mul_assoc, add_assoc, add_comm ((1 - 2 * b q) * pair (Q ∪ U) (scatter U F))]
    exact add_le_add le_rfl (add_le_add le_rfl hprior)

end ET.Pad
