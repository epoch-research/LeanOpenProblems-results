import Submission.KTShift
import Submission.Primes

/-!
# Prime dilates and the hit-weighted sum

After writing `n = p*m`, the summand in the prime average is supported on
`dyad (N/p)`. In the second moment, two different primes thus give a single
interval on which to apply the shift estimate. The diagonals cost at most
`2*N/p` each.
-/

noncomputable section
namespace ET.KT
open Finset ComplexConjugate

lemma dyad_card {N : ℝ} (hN : 0 ≤ N) : ((dyad N).card:ℝ) ≤ 2*N := by
  rw [dyad, box, Nat.card_Ioc]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))

lemma dyad_sub {x N : ℝ} (hx : 0 ≤ x) (h : x ≤ N) : dyad x ⊆ box 0 (2*N) :=
  Ioc_subset_Ioc (Nat.floor_mono hx)
    (Nat.floor_mono (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)))

lemma scaled_sub {N : ℝ} (hN : 0 ≤ N) {p : ℕ} (hp : 0 < p) :
    dyad (N/p) ⊆ box 0 (2*N) :=
  dyad_sub (by positivity) (div_le_self hN (Nat.one_le_cast.mpr hp))

lemma mul_mem_dyad {N : ℝ} (hN : 0 ≤ N) {p m : ℕ} (hp : 0 < p) :
    p*m ∈ dyad N ↔ m ∈ dyad (N/p) := by
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp
  rw [mem_dyad hN, Nat.cast_mul, mem_dyad (div_nonneg hN hp'.le), ← mul_div_assoc,
    div_lt_iff₀ hp', le_div_iff₀ hp', mul_comm (p:ℝ)]

def cut (N : ℝ) (g : ℕ → ℂ) (p m : ℕ) : ℂ := if m ∈ dyad (N/p) then g (p*m) else 0

lemma hit_identity {N : ℝ} (hN : 0 ≤ N) {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {f : ℕ → ℝ} (hf : ∀ p ∈ s, ∀ m, f (p*m) = f m) (g : ℕ → ℂ) :
    (∑ n ∈ dyad N, (hits s n:ℂ) * ((f n:ℂ) * g n)) =
      ∑ m ∈ box 0 (2*N), (f m:ℂ) * ∑ p ∈ s, cut N g p m := by
  simp only [hits, Complex.ofReal_sum, sum_mul, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, ite_mul, one_mul, zero_mul, mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p hp ↦ ?_
  have hp₀ := (hs p hp).pos
  simp only [cut, mul_ite, mul_zero]
  rw [← sum_filter, sum_ite_mem, inter_eq_right.mpr (scaled_sub hN hp₀)]
  symm
  refine sum_bij (fun m _ ↦ p*m) (fun m hm ↦
    mem_filter.mpr ⟨(mul_mem_dyad hN hp₀).mpr hm, dvd_mul_right p m⟩)
    (fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hp₀ he) ?_ ?_
  · intro n hn
    obtain ⟨hn, ⟨m, rfl⟩⟩ := mem_filter.mp hn
    exact ⟨m, (mul_mem_dyad hN hp₀).mp hn, rfl⟩
  · intro m _
    rw [hf p hp m]

lemma cut_pair_sum {N : ℝ} (hN : 0 ≤ N) {p : ℕ} (hp : 0 < p) (q : ℕ) (g : ℕ → ℂ) :
    (∑ m ∈ box 0 (2*N), cut N g p m * conj (cut N g q m)) =
      ∑ m ∈ dyad (N/p) ∩ dyad (N/q), pair g p q m := by
  have he (m : ℕ) : cut N g p m * conj (cut N g q m) =
      if m ∈ dyad (N/p) ∩ dyad (N/q) then pair g p q m else 0 := by
    by_cases h : m ∈ dyad (N/p) <;> by_cases k : m ∈ dyad (N/q) <;> simp [cut, pair, h, k]
  simp_rw [he]
  rw [sum_ite_mem, inter_eq_right.mpr (inter_subset_left.trans (scaled_sub hN hp))]

lemma cut_pair_bound {z : ℂ} (hz : ‖z‖ = 1) (hirr : ∀ q : ℕ, 0 < q → z^q ≠ 1)
    {N τ : ℝ} (hN : 0 ≤ N) (hτ : 0 < τ) (hNτ : 1 ≤ N*τ) {g : ℕ → ℂ}
    (hg : ∀ n, ‖g n‖ ≤ 1) (hstep : ∀ n, ‖g (n+1) - z * g n‖ ≤ τ) {p : ℕ} (hp : 0 < p)
    (q : ℕ) : (∑ m ∈ box 0 (2*N), cut N g p m * conj (cut N g q m)).re ≤
      (if p = q then 2*N/p else 0) + N*τ * pairCost z p q := by
  refine (Complex.re_le_norm _).trans ?_
  rw [cut_pair_sum hN hp]
  have hc : ((dyad (N/p) ∩ dyad (N/q)).card:ℝ) ≤ 2*N/p := by
    rw [mul_div_assoc]
    exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (dyad_card (by positivity))
  split_ifs with he
  · refine le_add_of_le_of_nonneg (le_trans ?_ hc)
      (mul_nonneg (by positivity) (pairCost_nonneg _ _ _))
    simpa only [sum_const, nsmul_eq_mul, mul_one] using
      norm_sum_le_of_le (dyad (N/p) ∩ dyad (N/q)) fun m _ ↦ pair_bound hg p q m
  rw [zero_add]
  have hc' := hc.trans (div_le_self (by positivity) (Nat.one_le_cast.mpr hp))
  simp only [dyad, box, Ioc_inter_Ioc] at hc' ⊢
  exact off_diagonal hz hirr hτ hNτ hg hstep he hc'

lemma matrix_sq (S s : Finset ℕ) (w : ℕ → ℕ → ℂ) :
    (∑ m ∈ S, ‖∑ p ∈ s, w p m‖^2) =
      ∑ p ∈ s, ∑ q ∈ s, (∑ m ∈ S, w p m * conj (w q m)).re := by
  have he (m : ℕ) : ‖∑ p ∈ s, w p m‖^2 = ∑ p ∈ s, ∑ q ∈ s, (w p m * conj (w q m)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum]
    simp_rw [sum_mul, mul_sum, Complex.re_sum]
  simp_rw [he, Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_comm

def totalCost (z : ℂ) (s : Finset ℕ) : ℝ := ∑ p ∈ s, ∑ q ∈ s, pairCost z p q

lemma totalCost_nonneg (z : ℂ) (s : Finset ℕ) : 0 ≤ totalCost z s :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ pairCost_nonneg _ _ _

lemma cut_moment {z : ℂ} (hz : ‖z‖ = 1) (hirr : ∀ q : ℕ, 0 < q → z^q ≠ 1)
    {N τ : ℝ} (hN : 0 ≤ N) (hτ : 0 < τ) (hNτ : 1 ≤ N*τ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    (hstep : ∀ n, ‖g (n+1) - z * g n‖ ≤ τ) :
    (∑ m ∈ box 0 (2*N), ‖∑ p ∈ s, cut N g p m‖^2) ≤ 2*N*mass s + N*τ * totalCost z s := by
  rw [matrix_sq]
  have row (p : ℕ) (hp : p ∈ s) :
      (∑ q ∈ s, (∑ m ∈ box 0 (2*N), cut N g p m * conj (cut N g q m)).re) ≤
        2*N/p + N*τ * ∑ q ∈ s, pairCost z p q := by
    simpa only [sum_add_distrib, sum_ite_eq, if_pos hp, ← mul_sum] using
      sum_le_sum (s := s) fun q _ ↦ cut_pair_bound hz hirr hN hτ hNτ hg hstep (hs p hp).pos q
  simpa only [sum_add_distrib, EP.sum_scale_mass, ← mul_sum, totalCost] using sum_le_sum row

/-- Cauchy-Schwarz with a one-bounded multiplier. -/
lemma bounded_sum {s : Finset ℕ} {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1) (v : ℕ → ℂ) :
    ‖∑ n ∈ s, u n * v n‖^2 ≤ (s.card:ℝ) * ∑ n ∈ s, ‖v n‖^2 := by
  have h (n : ℕ) : ‖u n * v n‖ ≤ ‖v n‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hu n)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le s fun n _ ↦ h n) 2).trans
    sq_sum_le_card_mul_sum_sq

lemma hit_bound {z : ℂ} (hz : ‖z‖ = 1) (hirr : ∀ q : ℕ, 0 < q → z^q ≠ 1)
    {N τ : ℝ} (hN : 0 ≤ N) (hτ : 0 < τ) (hNτ : 1 ≤ N*τ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) {f : ℕ → ℝ} (hf : OneBounded f)
    (hstable : ∀ p ∈ s, ∀ m, f (p*m) = f m) {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 1)
    (hstep : ∀ n, ‖g (n+1) - z * g n‖ ≤ τ) :
    ‖∑ n ∈ dyad N, (hits s n:ℂ) * ((f n:ℂ) * g n)‖^2 ≤
      2*N * (2*N*mass s + N*τ * totalCost z s) := by
  have hfc (n : ℕ) : ‖(f n:ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hf n
  rw [hit_identity hN hs hstable]
  refine (bounded_sum hfc _).trans ?_
  have hc : ((box 0 (2*N)).card:ℝ) ≤ 2*N := by rw [EP.card_box]; exact Nat.floor_le (by positivity)
  exact mul_le_mul hc (cut_moment hz hirr hN hτ hNτ hs hg hstep) (by positivity) (by positivity)

lemma hit_error {N : ℝ} (hN : 0 ≤ N) {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    {u : ℕ → ℂ} (hu : ∀ n, ‖u n‖ ≤ 1) :
    ‖(∑ n ∈ dyad N, (hits s n:ℂ) * u n) - (mass s:ℂ) * ∑ n ∈ dyad N, u n‖^2 ≤
      2*N * (2*N*mass s + 4*(s.card:ℝ)^2) := by
  rw [mul_sum, ← sum_sub_distrib]
  have he (n : ℕ) : (hits s n:ℂ) * u n - (mass s:ℂ) * u n =
      u n * ((hits s n - mass s:ℝ):ℂ) := by rw [Complex.ofReal_sub, ← sub_mul, mul_comm]
  simp_rw [he]
  refine (bounded_sum hu _).trans ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul (dyad_card hN) ?_ (by positivity) (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg (dyad_sub hN le_rfl) fun _ _ _ ↦ sq_nonneg _).trans
    (hits_variance s hs (2*N) (by positivity))

end ET.KT
