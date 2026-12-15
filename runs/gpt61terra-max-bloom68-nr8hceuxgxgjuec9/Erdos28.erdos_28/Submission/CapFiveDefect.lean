import Submission.Compactness
import Submission.DifferenceDescent_20261128
import Submission.GeneratingParity

/-!
# Coefficient-side cap-five reduction

The parity of the ordered representation function identifies odd-count
targets with doubled elements of `A`.  Under a global cap these targets
are sparse.  The quadratic defect `4r² - 24r + 25` is strictly negative
at the even values 2 and 4 and is bounded on every bounded range.

This file proves both finite-prefix and Abel-weighted upper estimates,
including explicit bounds for odd-count targets and finitely many initial
exceptions.  The conditional reductions do not assert their extra lower
certificates; `Submission.Six` later establishes the Abel certificate by
Fourier analysis.  No conjectural theorem from `Submission.Spec` is used.
-/
open Finset Set AdditiveCombinatorics
set_option linter.style.openClassical false
open scoped BigOperators Pointwise Classical
noncomputable section
namespace Erdos28CapFiveDefect

/-- The part of a set not exceeding `x`. -/
def setPrefix (A : Set ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.range (x+1)).filter (fun n => n ∈ A)

def oddReps (A : Set ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.range (x+1)).filter (fun n => sumRep A n % 2 = 1)

lemma mem_prefix (A : Set ℕ) (x n : ℕ) : n ∈ setPrefix A x ↔ n ≤ x ∧ n ∈ A := by
  classical simp [setPrefix]

/-- Odd ordered count is exactly the existence of the diagonal pair. -/
theorem odd_rep_iff (A : Set ℕ) (n : ℕ) :
    sumRep A n % 2 = 1 ↔ ∃ a ∈ A, n = 2*a := by
  classical
  constructor
  · intro h
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with h0 | h1
    · have he : n = 2 * (n / 2) := by omega
      rw [he, Erdos28GeneratingParity.rep_even_parity] at h
      by_cases ha : n / 2 ∈ A
      · exact ⟨n/2, ha, he⟩
      · simp [ha] at h
    · have he : n = 2 * (n / 2) + 1 := by omega
      rw [he, Erdos28GeneratingParity.rep_odd_parity] at h
      omega
  · rintro ⟨a,ha,rfl⟩
    rw [Erdos28GeneratingParity.rep_even_parity]
    simp [ha]

/-- A bounded ordered representation function enforces square-root-sized
prefixes.  The bound does not require a basis hypothesis. -/
theorem prefix_square_le (A : Set ℕ) (K x : ℕ)
    (hcap : ∀ n, sumRep A n ≤ K) :
    (setPrefix A x).card ^ 2 ≤ K * (2*x+1) := by
  classical
  let V := setPrefix A x
  let P := V ×ˢ V
  let f : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  have hc : P.card ≤ K * (P.image f).card := by
    apply Finset.card_le_mul_card_image P K
    intro n hn
    have hsub : P.filter (fun p => f p = n) ⊆ Erdos28DifferenceDescent.reps A n := by
      rintro ⟨a,b⟩ hp
      have hf := (Finset.mem_filter.mp hp).2
      have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have ha := (mem_prefix A x a).mp hp'.1
      have hb := (mem_prefix A x b).mp hp'.2
      exact (Erdos28DifferenceDescent.mem_reps A n a b).mpr ⟨hf, ha.2, hb.2⟩
    exact (Finset.card_le_card hsub).trans (by simpa [Erdos28DifferenceDescent.reps_card] using hcap n)
  have hsum : (P.image f).card ≤ 2*x+1 := by
    have hs : P.image f ⊆ Finset.range (2*x+1) := by
      intro n hn
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hn
      have hab' := Finset.mem_product.mp hab
      have ha := (mem_prefix A x a).mp hab'.1
      have hb := (mem_prefix A x b).mp hab'.2
      simp only [Finset.mem_range, f]
      omega
    simpa using Finset.card_le_card hs
  have hp : P.card = (setPrefix A x).card ^ 2 := by simp [P,V,pow_two]
  rw [hp] at hc
  exact hc.trans (Nat.mul_le_mul_left K hsum)

/-- The odd-count targets inject into the source set via the diagonal. -/
theorem odd_reps_card_le_prefix (A : Set ℕ) (x : ℕ) :
    (oddReps A x).card ≤ (setPrefix A x).card := by
  classical
  let f : ℕ → ℕ := fun n => n/2
  have hmap : Set.MapsTo f (oddReps A x : Set ℕ) (setPrefix A x : Set ℕ) := by
    intro n hn
    have hn' : n ≤ x ∧ sumRep A n % 2 = 1 := by
      simpa [oddReps, Nat.lt_succ_iff] using hn
    obtain ⟨a,ha,he⟩ := (odd_rep_iff A n).mp hn'.2
    apply (mem_prefix A x _).mpr
    have hdiv : n/2 = a := by omega
    exact ⟨by dsimp [f]; omega, by dsimp [f]; rw [hdiv]; exact ha⟩
  have hinj : Set.InjOn f (oddReps A x : Set ℕ) := by
    intro n hn m hm hnm
    have hn' : sumRep A n % 2 = 1 := (Finset.mem_filter.mp hn).2
    have hm' : sumRep A m % 2 = 1 := (Finset.mem_filter.mp hm).2
    obtain ⟨a,ha,he⟩ := (odd_rep_iff A n).mp hn'
    obtain ⟨b,hb,hf⟩ := (odd_rep_iff A m).mp hm'
    dsimp [f] at hnm
    omega
  exact Finset.card_le_card_of_injOn f hmap hinj

/-- Quantitative sparsity of diagonal/odd-count targets under any global cap. -/
theorem odd_reps_square_le (A : Set ℕ) (K x : ℕ)
    (hcap : ∀ n, sumRep A n ≤ K) :
    (oddReps A x).card ^ 2 ≤ K * (2*x+1) := by
  exact (Nat.pow_le_pow_left (odd_reps_card_le_prefix A x) 2).trans
    (prefix_square_le A K x hcap)


/-- An elementary, denominator-free formulation of zero density: for every
    `m`, the odd-count targets eventually occupy at most `1/m` of a prefix. -/
theorem odd_reps_sparse (A : Set ℕ) (K m : ℕ)
    (hcap : ∀ n, sumRep A n ≤ K) :
    ∀ x ≥ 2*K*m^2, m*(oddReps A x).card ≤ x+1 := by
  intro x hx
  have hs := odd_reps_square_le A K x hcap
  have hs' := Nat.mul_le_mul_right (m^2) hs
  have hx' := Nat.mul_le_mul_right (2*x+1) hx
  by_contra hn
  have hsq : (x+1)^2 < (m*(oddReps A x).card)^2 := by
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  nlinarith

/-- Four times `(r - 5/2)^2 - r`. -/
def defect (r : ℕ) : ℤ := 4*(r : ℤ)^2 - 24*(r : ℤ) + 25

/-- At counts 2 and 4 the defect is -7; the odd values 1, 3 and 5
    contribute at most 5. -/
lemma defect_small (r : ℕ) (hp : 0 < r) (hc : r ≤ 5) :
    defect r ≤ -7 + 12*(if r % 2 = 1 then (1:ℤ) else 0) := by
  interval_cases r <;> norm_num [defect] at *

lemma defect_global (r K : ℕ) (hc : r ≤ K) :
    defect r ≤ 4*(K : ℤ)^2 + 25 := by
  have hc' : (r : ℤ) ≤ K := by exact_mod_cast hc
  have hr : (0 : ℤ) ≤ r := by positivity
  have hk : (0 : ℤ) ≤ K := by positivity
  have hsq : (r : ℤ)^2 ≤ (K : ℤ)^2 := by nlinarith
  dsimp [defect]
  nlinarith

/-- The finite cap-five defect estimate for arbitrary nonnegative weights,
    including the precise cost of odd-count targets and the initial interval. -/
theorem weighted_defect_upper (A : Set ℕ) (K T : ℕ) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ S, 0 ≤ w n)
    (hglobal : ∀ n, sumRep A n ≤ K)
    (htail : ∀ n, T ≤ n → 0 < sumRep A n ∧ sumRep A n ≤ 5) :
    (∑ n ∈ S, w n * (defect (sumRep A n) : ℝ)) ≤
      -7 * (∑ n ∈ S, w n) +
      12 * (∑ n ∈ S.filter (fun n => sumRep A n % 2 = 1), w n) +
      (4*(K : ℝ)^2 + 32) * (∑ n ∈ S.filter (fun n => n < T), w n) := by
  classical
  have hp : ∀ n ∈ S, (defect (sumRep A n) : ℝ) ≤
      -7 + 12*(if sumRep A n % 2 = 1 then (1:ℝ) else 0) +
      (4*(K : ℝ)^2+32)*(if n<T then (1:ℝ) else 0) := by
    intro n hn
    by_cases ht : n < T
    · have hg := defect_global (sumRep A n) K (hglobal n)
      have hg' : (defect (sumRep A n) : ℝ) ≤ 4*(K : ℝ)^2+25 := by exact_mod_cast hg
      by_cases ho : sumRep A n % 2 = 1 <;> simp only [ht, ho, if_true, if_false] <;> linarith
    · have ht' : T ≤ n := by omega
      have hd := defect_small (sumRep A n) (htail n ht').1 (htail n ht').2
      have hd' : (defect (sumRep A n) : ℝ) ≤
          -7 + 12*(if sumRep A n % 2 = 1 then (1:ℝ) else 0) := by
        by_cases ho : sumRep A n % 2 = 1
        · simp only [ho, if_true] at hd ⊢; exact_mod_cast hd
        · simp only [ho, if_false] at hd ⊢; exact_mod_cast hd
      simpa [ht] using hd'
  calc
    _ ≤ ∑ n ∈ S, w n * (-7 + 12*(if sumRep A n % 2 = 1 then (1:ℝ) else 0) +
          (4*(K : ℝ)^2+32)*(if n<T then (1:ℝ) else 0)) := by
        exact Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hp n hn) (hw n hn)
    _ = _ := by
        have he (n : ℕ) :
            w n * (-7 + 12*(if sumRep A n % 2 = 1 then (1:ℝ) else 0) +
              (4*(K : ℝ)^2+32)*(if n<T then (1:ℝ) else 0)) =
            (-7)*w n + 12*(if sumRep A n % 2 = 1 then w n else 0) +
              (4*(K : ℝ)^2+32)*(if n<T then w n else 0) := by
          split_ifs <;> ring
        simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]


/-- The signed defect sum through `x`. -/
def prefixDefect (A : Set ℕ) (x : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (x+1), (defect (sumRep A n) : ℝ)

/-- If positivity and ordered cap five hold from `T` onward, then the
    unweighted fourfold defect is eventually at most `-5` per target.
    This is the coefficient-side half of the Abel contradiction. -/
theorem cap_five_prefix_defect (A : Set ℕ) (K T : ℕ)
    (hglobal : ∀ n, sumRep A n ≤ K)
    (htail : ∀ n, T ≤ n → 0 < sumRep A n ∧ sumRep A n ≤ 5) :
    ∀ x ≥ max (2*K*12^2) ((4*K^2+32)*T),
      prefixDefect A x ≤ -5 * ((x : ℝ)+1) := by
  classical
  intro x hx
  let S := Finset.range (x+1)
  let W : ℕ → ℝ := fun _ => 1
  have h := weighted_defect_upper A K T S W (by simp [W]) hglobal htail
  have hodd : 12*(oddReps A x).card ≤ x+1 :=
    odd_reps_sparse A K 12 hglobal x (le_trans (le_max_left _ _) hx)
  let E := S.filter (fun n => n < T)
  have hE : E.card ≤ T := by
    have hsub : E ⊆ Finset.range T := by
      intro n hn
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    simpa using Finset.card_le_card hsub
  have hE' : (E.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast hE
  have hodd' : 12*((oddReps A x).card : ℝ) ≤ (x : ℝ)+1 := by exact_mod_cast hodd
  have hx' : ((4*K^2+32)*T : ℕ) ≤ x := le_trans (le_max_right _ _) hx
  have hx'' : (4*(K : ℝ)^2+32)*(T : ℝ) ≤ x := by exact_mod_cast hx'
  have hmass : 0 ≤ 4*(K : ℝ)^2+32 := by positivity
  have hE'' : (4*(K : ℝ)^2+32)*(E.card : ℝ) ≤ (x : ℝ) :=
    (mul_le_mul_of_nonneg_left hE' hmass).trans hx''
  have h' : prefixDefect A x ≤
      -7*((x : ℝ)+1) + 12*((oddReps A x).card : ℝ) +
      (4*(K : ℝ)^2+32)*(E.card : ℝ) := by
    simpa [prefixDefect, oddReps, E, S, W] using h
  linarith

/-- The global cap can be chosen explicitly from an eventual cap. -/
lemma global_cap_of_eventual (A : Set ℕ) (T K : ℕ)
    (hcap : ∀ n, T ≤ n → sumRep A n ≤ K) :
    ∀ n, sumRep A n ≤ max K T := by
  intro n
  by_cases hn : T ≤ n
  · exact (hcap n hn).trans (le_max_left _ _)
  · have hsmall := Erdos28Compactness.sumRep_le_succ A n
    have hT : n+1 ≤ T := by omega
    exact hsmall.trans (hT.trans (le_max_right _ _))

/-- Conditional cap-five reduction: the only additional hypothesis is an
    explicit sequence-level lower certificate, supplied by the Fourier–Abel
    argument in the written proof but not proved by this theorem. -/
theorem six_from_prefix_defect_certificate (A : Set ℕ) (hcof : (A+A)ᶜ.Finite)
    (hcert : ∀ X : ℕ, ∃ x : ℕ, x ≥ X ∧ -5*((x : ℝ)+1) < prefixDefect A x) :
    ∀ T, ∃ n ≥ T, 6 ≤ sumRep A n := by
  classical
  intro T
  by_contra hn
  have hcap : ∀ n, T ≤ n → sumRep A n ≤ 5 := by
    intro n hT
    by_contra hh
    exact hn ⟨n, hT, by omega⟩
  let K := max 5 T
  have hglobal : ∀ n, sumRep A n ≤ K := global_cap_of_eventual A T 5 hcap
  obtain ⟨M,hM⟩ := hcof.bddAbove
  let U := max (M+1) T
  have htail : ∀ n, U ≤ n → 0 < sumRep A n ∧ sumRep A n ≤ 5 := by
    intro n hn'
    have hnM : M+1 ≤ n := (le_max_left _ _).trans hn'
    have hnT : T ≤ n := (le_max_right _ _).trans hn'
    have hsum : n ∈ A+A := by
      by_contra hnot
      have hb := hM (show n ∈ (A+A)ᶜ from hnot)
      omega
    exact ⟨(Erdos28Compactness.sumRep_pos_iff A n).mpr hsum, hcap n hnT⟩
  let threshold := max (2*K*12^2) ((4*K^2+32)*U)
  obtain ⟨x,hx,hpositive⟩ := hcert threshold
  have hnegative := cap_five_prefix_defect A K U hglobal htail x hx
  linarith


/-- A Boolean generating function at a real radius. -/
def sourceAbel (A : Set ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, if n ∈ A then t^n else 0

/-- The (un-normalized) geometric mass of odd representation counts. -/
def oddAbel (A : Set ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, if sumRep A n % 2 = 1 then t^n else 0

lemma summable_source (A : Set ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun n : ℕ => if n ∈ A then t^n else 0) := by
  apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (summable_geometric_of_lt_one ht0 ht1)
  · split_ifs <;> positivity
  · split_ifs <;> simp_all [pow_nonneg]

lemma summable_odd (A : Set ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun n : ℕ => if sumRep A n % 2 = 1 then t^n else 0) := by
  apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (summable_geometric_of_lt_one ht0 ht1)
  · split_ifs <;> positivity
  · split_ifs <;> simp_all [pow_nonneg]

lemma summable_rep (A : Set ℕ) (K : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hcap : ∀ n, sumRep A n ≤ K) :
    Summable (fun n : ℕ => (sumRep A n : ℝ)*t^n) := by
  apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_geometric_of_lt_one ht0 ht1).mul_left (K : ℝ))
  · positivity
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap n) (pow_nonneg ht0 n)

/-- Cauchy product recovers the ordered representation function. -/
theorem sourceAbel_square (A : Set ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (sourceAbel A t)^2 = ∑' n : ℕ, (sumRep A n : ℝ)*t^n := by
  let f : ℕ → ℝ := fun n => if n ∈ A then t^n else 0
  have hf : Summable (fun n => ‖f n‖) := (summable_source A t ht0 ht1).norm
  have hp := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hf
  change (∑' n, f n) * (∑' n, f n) = _ at hp
  rw [sourceAbel, sq, hp]
  apply tsum_congr
  intro n
  have he : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      f p.1 * f p.2 = if p.1 ∈ A ∧ p.2 ∈ A then t^n else 0 := by
    intro ⟨a,b⟩ hab
    have hab' : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    dsimp [f]
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
      simp [ha, hb, ← pow_add, hab']
  rw [Finset.sum_congr rfl he]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_const, nsmul_eq_mul]
  rw [sumRep_def]

/-- A global cap uniformly bounds the normalized real Abel mean. -/
theorem sourceAbel_square_bound (A : Set ℕ) (K : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hcap : ∀ n, sumRep A n ≤ K) :
    (1-t) * (sourceAbel A t)^2 ≤ K := by
  rw [sourceAbel_square A t ht0 ht1]
  have hr := summable_rep A K t ht0 ht1 hcap
  have hg := (summable_geometric_of_lt_one ht0 ht1).mul_left (K : ℝ)
  have hl : (∑' n : ℕ, (sumRep A n : ℝ)*t^n) ≤ ∑' n : ℕ, (K : ℝ)*t^n := by
    apply Summable.tsum_le_tsum (fun n => ?_) hr hg
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcap n) (pow_nonneg ht0 n)
  rw [tsum_mul_left, tsum_geometric_of_lt_one ht0 ht1] at hl
  have hp : 0 < 1-t := by linarith
  have := mul_le_mul_of_nonneg_left hl hp.le
  field_simp at this
  nlinarith

/-- Odd ordered counts have exactly the geometric mass of the diagonal `2A`. -/
theorem oddAbel_eq_source_sq_radius (A : Set ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) : oddAbel A t = sourceAbel A (t^2) := by
  let f : ℕ → ℝ := fun n => if sumRep A n % 2 = 1 then t^n else 0
  have hf := summable_odd A t ht0 ht1
  have he : Summable (fun n => f (2*n)) := hf.comp_injective (by
    intro x y h; omega)
  have ho : Summable (fun n => f (2*n+1)) := hf.comp_injective (by
    intro x y h; dsimp at h; omega)
  have hs := tsum_even_add_odd he ho
  have fe : (fun n => f (2*n)) = (fun n => if n ∈ A then (t^2)^n else 0) := by
    funext n
    dsimp [f]
    rw [Erdos28GeneratingParity.rep_even_parity]
    by_cases hn : n ∈ A
    · simp only [hn, ↓reduceIte]
      rw [← pow_mul, Nat.mul_comm]
    · simp [hn]
  have fo : (fun n => f (2*n+1)) = (fun _ => (0 : ℝ)) := by
    funext n
    dsimp [f]
    rw [Erdos28GeneratingParity.rep_odd_parity]
    norm_num
  change (∑' n, f n) = ∑' n, if n ∈ A then (t^2)^n else 0
  rw [← hs, fe, fo]
  simp

/-- Quantitative Abel negligibility of odd-count targets under a cap:
    their geometric probability has square at most `K*(1-t)`. -/
theorem oddAbel_mass_square_bound (A : Set ℕ) (K : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hcap : ∀ n, sumRep A n ≤ K) :
    ((1-t)*oddAbel A t)^2 ≤ (K : ℝ)*(1-t) := by
  rw [oddAbel_eq_source_sq_radius A t ht0 ht1]
  have ht20 : 0 ≤ t^2 := sq_nonneg t
  have ht21 : t^2 < 1 := by nlinarith
  have hsource := sourceAbel_square_bound A K (t^2) ht20 ht21 hcap
  have hf : 0 ≤ (sourceAbel A (t^2))^2 := sq_nonneg _
  have ht : 0 ≤ 1-t := by linarith
  have htcomp : (1-t)^2 ≤ (1-t)*(1-t^2) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right htcomp hf
  have h2 := mul_le_mul_of_nonneg_left hsource ht
  nlinarith


/-- Geometrically weighted defect, normalized to a probability mean. -/
def defectAbel (A : Set ℕ) (t : ℝ) : ℝ :=
  (1-t) * ∑' n : ℕ, (defect (sumRep A n) : ℝ) * t^n

lemma defect_abs_bound (r K : ℕ) (hc : r ≤ K) :
    |(defect r : ℝ)| ≤ 4*(K : ℝ)^2 + 24*K + 25 := by
  have hr : (0 : ℝ) ≤ r := by positivity
  have hk : (0 : ℝ) ≤ K := by positivity
  have hc' : (r : ℝ) ≤ K := by exact_mod_cast hc
  have hsq : (r : ℝ)^2 ≤ (K : ℝ)^2 := by nlinarith
  have hsq0 : 0 ≤ (r : ℝ)^2 := sq_nonneg _
  simp only [defect, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_pow, Int.cast_natCast]
  rw [abs_le]
  constructor <;> nlinarith

lemma summable_defect (A : Set ℕ) (K : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hcap : ∀ n, sumRep A n ≤ K) :
    Summable (fun n : ℕ => (defect (sumRep A n) : ℝ)*t^n) := by
  have hg := (summable_geometric_of_lt_one ht0 ht1).mul_left (4*(K : ℝ)^2 + 24*K + 25)
  apply Summable.of_norm_bounded hg
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 n)]
  exact mul_le_mul_of_nonneg_right (defect_abs_bound _ _ (hcap n)) (pow_nonneg ht0 n)

/-- The exact Abel-weighted upper bound: odd counts and the finite initial
interval are the only errors from the coefficient value `-7`. -/
theorem defectAbel_upper (A : Set ℕ) (K T : ℕ) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) (hglobal : ∀ n, sumRep A n ≤ K)
    (htail : ∀ n, T ≤ n → 0 < sumRep A n ∧ sumRep A n ≤ 5) :
    defectAbel A t ≤ -7 + 12*((1-t)*oddAbel A t) +
      (4*(K : ℝ)^2+32)*T*(1-t) := by
  classical
  let C : ℝ := 4*(K : ℝ)^2+32
  let odd : ℕ → ℝ := fun n => if sumRep A n % 2 = 1 then t^n else 0
  let early : ℕ → ℝ := fun n => if n<T then t^n else 0
  let geom : ℕ → ℝ := fun n => t^n
  have hgeom : Summable geom := summable_geometric_of_lt_one ht0 ht1
  have hodd : Summable odd := summable_odd A t ht0 ht1
  have hearly : Summable early := by
    apply Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgeom
    · dsimp [early]; split_ifs <;> positivity
    · dsimp [early, geom]; split_ifs <;> simp_all [pow_nonneg]
  have hdef := summable_defect A K t ht0 ht1 hglobal
  have hpoint : ∀ n, (defect (sumRep A n) : ℝ) ≤
      -7 + 12*(if sumRep A n % 2 = 1 then (1:ℝ) else 0) +
      C*(if n<T then (1:ℝ) else 0) := by
    intro n
    by_cases ht : n < T
    · have hg := defect_global (sumRep A n) K (hglobal n)
      have hg' : (defect (sumRep A n) : ℝ) ≤ 4*(K : ℝ)^2+25 := by exact_mod_cast hg
      by_cases ho : sumRep A n % 2 = 1 <;>
        simp only [ht, ho, if_true, if_false] <;> dsimp [C] <;> linarith
    · have ht' : T ≤ n := by omega
      have hd := defect_small (sumRep A n) (htail n ht').1 (htail n ht').2
      have hd' : (defect (sumRep A n) : ℝ) ≤
          -7 + 12*(if sumRep A n % 2 = 1 then (1:ℝ) else 0) := by
        by_cases ho : sumRep A n % 2 = 1
        · simp only [ho, if_true] at hd ⊢; exact_mod_cast hd
        · simp only [ho, if_false] at hd ⊢; exact_mod_cast hd
      simpa [ht] using hd'
  have hs : Summable (fun n => (-7)*geom n + 12*odd n + C*early n) :=
    ((hgeom.mul_left (-7)).add (hodd.mul_left 12)).add (hearly.mul_left C)
  have hsum : (∑' n, (defect (sumRep A n) : ℝ)*t^n) ≤
      ∑' n, ((-7)*geom n + 12*odd n + C*early n) := by
    apply Summable.tsum_le_tsum (fun n => ?_) hdef hs
    have hh := mul_le_mul_of_nonneg_right (hpoint n) (pow_nonneg ht0 n)
    dsimp [geom, odd, early]
    by_cases ho : sumRep A n % 2 = 1 <;> by_cases he : n<T <;>
      simp only [ho, he, if_true, if_false] at hh ⊢ <;> linarith
  rw [Summable.tsum_add ((hgeom.mul_left (-7)).add (hodd.mul_left 12))
      (hearly.mul_left C), Summable.tsum_add (hgeom.mul_left (-7)) (hodd.mul_left 12),
    tsum_mul_left, tsum_mul_left, tsum_mul_left] at hsum
  have hsgeom : (∑' n, geom n) = (1-t)⁻¹ := tsum_geometric_of_lt_one ht0 ht1
  have hsearly : (∑' n, early n) ≤ (T : ℝ) := by
    have hsum' : (∑' n, early n) = ∑ n ∈ Finset.range T, t^n := by
      rw [tsum_eq_sum (s := Finset.range T)]
      · apply Finset.sum_congr rfl
        intro n hn
        have hn' : n<T := Finset.mem_range.mp hn
        simp [early, hn']
      · intro n hn
        have hn' : ¬ n<T := by simpa using hn
        simp [early, hn']
    rw [hsum']
    calc
      _ ≤ ∑ _n ∈ Finset.range T, (1:ℝ) :=
        Finset.sum_le_sum (fun n hn => pow_le_one₀ ht0 ht1.le)
      _ = T := by simp
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht : 0 ≤ 1-t := by linarith
  have hm := mul_le_mul_of_nonneg_left hsum ht
  have hc := mul_le_mul_of_nonneg_left hsearly hC
  have hc' := mul_le_mul_of_nonneg_left hc ht
  have hne : 1-t ≠ 0 := by linarith
  rw [hsgeom] at hm
  change (1-t)*(∑' n, (defect (sumRep A n) : ℝ)*t^n) ≤ _
  change (1-t)*(∑' n, (defect (sumRep A n) : ℝ)*t^n) ≤ _ at hm
  have hoddEq : (∑' n, odd n) = oddAbel A t := rfl
  rw [hoddEq] at hm
  field_simp at hm
  dsimp [C] at hc' hm
  nlinarith


/-- Under an eventual ordered cap five and eventual positivity, the
    normalized Abel defect is at most `-5` throughout a punctured left
    neighborhood of one. The threshold is constructed explicitly. -/
theorem cap_five_abel_defect (A : Set ℕ) (K T : ℕ)
    (hglobal : ∀ n, sumRep A n ≤ K)
    (htail : ∀ n, T ≤ n → 0 < sumRep A n ∧ sumRep A n ≤ 5) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, 1-δ ≤ t → t < 1 → defectAbel A t ≤ -5 := by
  let C : ℝ := 4*(K : ℝ)^2+32
  let d : ℝ := 1+144*(K : ℝ)+C*(T : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by dsimp [d]; nlinarith [mul_nonneg hC (show (0:ℝ) ≤ T by positivity), show (0:ℝ) ≤ K by positivity]
  let δ : ℝ := 1/d
  have hδ : 0 < δ := one_div_pos.mpr hd
  have hδ1 : δ ≤ 1 := (div_le_one hd).mpr hd1
  refine ⟨δ, hδ, ?_⟩
  intro t ht ht1
  have ht0 : 0 ≤ t := by linarith
  have hdiff : 0 ≤ 1-t := by linarith
  have hclose : 1-t ≤ 1/d := by dsimp [δ] at ht; linarith
  have hbudget : (1-t)*d ≤ 1 := (le_div_iff₀ hd).mp hclose
  have hbudgetK : 144*(K : ℝ)*(1-t) ≤ 1 := by
    have hn : 0 ≤ (1-t)*(1+C*(T : ℝ)) := by positivity
    dsimp [d] at hbudget
    nlinarith
  have hbudgetE : C*(T : ℝ)*(1-t) ≤ 1 := by
    have hn : 0 ≤ (1-t)*(1+144*(K : ℝ)) := by positivity
    dsimp [d] at hbudget
    nlinarith
  have hodd := oddAbel_mass_square_bound A K t ht0 ht1 hglobal
  have hodd12 : 12*((1-t)*oddAbel A t) ≤ 1 := by
    nlinarith [sq_nonneg (12*((1-t)*oddAbel A t)+1)]
  have hu := defectAbel_upper A K T t ht0 ht1 hglobal htail
  dsimp [C] at hbudgetE
  linarith

/-- An explicit Fourier–Abel lower certificate suffices for the desired
    cap-five contradiction. The extra premise is not asserted here. -/
theorem six_from_abel_defect_certificate (A : Set ℕ) (hcof : (A+A)ᶜ.Finite)
    (hcert : ∀ δ : ℝ, 0 < δ → ∃ t : ℝ,
      1-δ < t ∧ t < 1 ∧ -5 < defectAbel A t) :
    ∀ T, ∃ n ≥ T, 6 ≤ sumRep A n := by
  classical
  intro T
  by_contra hn
  have hcap : ∀ n, T ≤ n → sumRep A n ≤ 5 := by
    intro n hT
    by_contra hh
    exact hn ⟨n, hT, by omega⟩
  let K := max 5 T
  have hglobal : ∀ n, sumRep A n ≤ K := global_cap_of_eventual A T 5 hcap
  obtain ⟨M,hM⟩ := hcof.bddAbove
  let U := max (M+1) T
  have htail : ∀ n, U ≤ n → 0 < sumRep A n ∧ sumRep A n ≤ 5 := by
    intro n hn'
    have hnM : M+1 ≤ n := (le_max_left _ _).trans hn'
    have hnT : T ≤ n := (le_max_right _ _).trans hn'
    have hsum : n ∈ A+A := by
      by_contra hnot
      have hb := hM (show n ∈ (A+A)ᶜ from hnot)
      omega
    exact ⟨(Erdos28Compactness.sumRep_pos_iff A n).mpr hsum, hcap n hnT⟩
  obtain ⟨δ,hδ,hneg⟩ := cap_five_abel_defect A K U hglobal htail
  obtain ⟨t,ht,ht1,hpos⟩ := hcert δ hδ
  have hcontr := hneg t ht.le ht1
  linarith

#print axioms cap_five_abel_defect
#print axioms six_from_abel_defect_certificate
#print axioms defectAbel_upper
#print axioms sourceAbel_square
#print axioms sourceAbel_square_bound
#print axioms oddAbel_eq_source_sq_radius
#print axioms oddAbel_mass_square_bound
#print axioms cap_five_prefix_defect
#print axioms six_from_prefix_defect_certificate
#print axioms odd_reps_sparse
#print axioms weighted_defect_upper
#print axioms odd_rep_iff
#print axioms prefix_square_le
#print axioms odd_reps_square_le
end Erdos28CapFiveDefect
