import Submission.WalkSetup

/-!
# Complete and shifted means of periodic functions

For a periodic function, the partial sums after subtracting its complete mean
are periodic as well. This controls the error on any interval by the two
endpoint values of a bounded function. For coprime periods we compute a
complete mean by summing over pairs of residues.
-/

noncomputable section
namespace ET
open Finset Filter

theorem periodic_of_dvd {m n : ℕ} {f : ℕ → ℝ} (hf : Function.Periodic f m) (h : m ∣ n) :
    Function.Periodic f n := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_comm, ← Nat.nsmul_eq_mul]
  exact hf.nsmul k

namespace PD

lemma avg_range (X : ℕ) (f : ℕ → ℝ) :
    avg X f = (∑ i ∈ range X, f (i + 1)) / X := by
  rw [avg, ← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  simp only [zero_add, Nat.add_sub_cancel, Nat.add_comm 1]

/-- The centered sum on `(0,N]` with respect to the mean over a period. -/
def discrepancy (Q : ℕ) (f : ℕ → ℝ) (N : ℕ) :=
  ∑ i ∈ range N, (f (i + 1) - avg Q f)

lemma discrepancy_periodic {Q : ℕ} (hQ : 0 < Q) {f : ℕ → ℝ} (hf : Function.Periodic f Q) :
    Function.Periodic (discrepancy Q f) Q := by
  have hzero : discrepancy Q f Q = 0 := by
    rw [discrepancy, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, avg_range,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hQ.ne'), sub_self]
  intro x
  rw [Nat.add_comm x Q, discrepancy, sum_range_add, ← discrepancy, hzero, zero_add, discrepancy]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Nat.add_assoc, Nat.add_comm Q, hf]

lemma avg_sub {X : ℕ} (hX : 0 < X) (Q : ℕ) (f : ℕ → ℝ) (a : ℕ) :
    avg X (fun x ↦ f (a+x)) - avg Q f =
      (discrepancy Q f (a+X) - discrepancy Q f a) / X := by
  rw [avg_range, div_sub' (Nat.cast_ne_zero.mpr hX.ne'), discrepancy, sum_range_add,
    discrepancy, add_sub_cancel_left, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  simp only [Nat.add_assoc]

lemma abs_bounded {Q : ℕ} (hQ : 0 < Q) {f : ℕ → ℝ} (hf : Function.Periodic f Q) :
    ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  refine ⟨∑ i ∈ range Q, |f i|, fun x ↦ ?_⟩
  rw [← hf.map_mod_nat x]
  exact single_le_sum (fun i _ ↦ abs_nonneg (f i)) (mem_range.mpr (Nat.mod_lt x hQ))

end PD

theorem avg_shift {Q : ℕ} (hQ : 0 < Q) {f : ℕ → ℝ} (hf : Function.Periodic f Q) (a : ℕ) :
    avg Q (fun x ↦ f (a+x)) = avg Q f := by
  rw [← sub_eq_zero, PD.avg_sub hQ, PD.discrepancy_periodic hQ hf a, sub_self, zero_div]

theorem avg_multiple {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n)
    {f : ℕ → ℝ} (hf : Function.Periodic f m) : avg n f = avg m f := by
  have hp := periodic_of_dvd (PD.discrepancy_periodic hm hf) h
  simpa only [Nat.zero_add, hp.eq, sub_self, zero_div, sub_eq_zero] using PD.avg_sub hn m f 0

/-- Convergence of interval means with a threshold independent of the initial point. -/
theorem eventually_avg_shift {Q : ℕ} (hQ : 0 < Q) {f : ℕ → ℝ} (hf : Function.Periodic f Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ a : ℕ, |avg X (fun x ↦ f (a+x)) - avg Q f| ≤ ε := by
  obtain ⟨C, hC⟩ := PD.abs_bounded hQ (PD.discrepancy_periodic hQ hf)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((C+C)/ε)] with X hX hlarge
  intro a
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  rw [PD.avg_sub hX, abs_div, abs_of_pos hx, div_le_iff₀' hx]
  exact (abs_sub _ _).trans ((add_le_add (hC _) (hC _)).trans ((div_le_iff₀ hε).mp hlarge))

/-- Reducing both coordinates modulo their periods gives a bijection on the summation sets. -/
lemma PD.sum_crt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n)
    (F : ℕ → ℕ → ℝ) (h1 : ∀ y, Function.Periodic (fun x ↦ F x y) m)
    (h2 : ∀ x, Function.Periodic (F x) n) :
    (∑ x ∈ range (m*n), F x x) = ∑ i ∈ range m, ∑ j ∈ range n, F i j := by
  rw [← sum_product']
  refine sum_bij (fun x _ ↦ (x % m, x % n)) ?_ ?_ ?_ ?_
  · exact fun x _ ↦ mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hm),
      mem_range.mpr (Nat.mod_lt x hn)⟩
  · intro x hx y hy hxy
    have he : x ≡ y [MOD m*n] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp (Prod.mk.inj hxy)
    exact he.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  · rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    refine ⟨_, mem_range.mpr (Nat.chineseRemainder_lt_mul h i j hm.ne' hn.ne'), ?_⟩
    simpa only [Prod.mk.injEq, Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using (Nat.chineseRemainder h i j).2
  · intro x _
    exact ((h1 x).map_mod_nat x).symm.trans ((h2 (x % m)).map_mod_nat x).symm

theorem avg_crt {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n)
    (F : ℕ → ℕ → ℝ) (h1 : ∀ y, Function.Periodic (fun x ↦ F x y) m)
    (h2 : ∀ x, Function.Periodic (F x) n) :
    avg (m*n) (fun x ↦ F x x) = avg m (fun x ↦ avg n (F x)) := by
  have he := PD.sum_crt hm hn h (fun x y ↦ F (x+1) (y+1))
    (fun y ↦ (h1 (y+1)).add_const 1) (fun x ↦ (h2 (x+1)).add_const 1)
  simp only [PD.avg_range, Nat.cast_mul, ← sum_div]
  rw [he, div_div, mul_comm (n : ℝ)]

lemma PD.avg_crt_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n)
    {f g : ℕ → ℝ} (hf : Function.Periodic f m) (hg : Function.Periodic g n) :
    avg (m*n) (fun x ↦ f x * g x) = avg m f * avg n g := by
  rw [avg_crt hm hn h (fun x y ↦ f x * g y)
    (fun y ↦ hf.comp (· * g y)) (fun x ↦ hg.comp (f x * ·))]
  simp only [avg, ← sum_div, div_div, div_mul_div_comm, sum_mul_sum, mul_comm (n : ℝ) (m : ℝ)]

theorem product_means : ProductMeans := by
  intro P
  induction P using Finset.induction_on with
  | empty => simp [period, avg]
  | @insert p P hp ih =>
    intro hP f hf
    have pp := hP p (mem_insert_self ..)
    have hP' : ∀ q ∈ P, Nat.Prime q := fun q hq ↦ hP q (mem_insert_of_mem hq)
    have hf' : ∀ q ∈ P, Function.Periodic (f q) q := fun q hq ↦ hf q (mem_insert_of_mem hq)
    have hc : p.Coprime (period P) := by
      refine Nat.Coprime.prod_right fun q hq ↦ (Nat.coprime_primes pp (hP' q hq)).mpr ?_
      rintro rfl
      exact hp hq
    have hper : period (insert p P) = p * period P := by simp only [period, prod_insert hp]
    simp only [hper, prod_insert hp]
    rw [← ih hP' f hf']
    refine PD.avg_crt_mul pp.pos (period_pos hP') hc (hf p (mem_insert_self ..)) ?_
    intro x
    exact prod_congr rfl fun q hq ↦ periodic_of_dvd (hf' q hq) (dvd_period hq) x

end ET
