import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Submission.PhysicalSpaceCS

/-!
# Rademacher Khintchine Inequality & Croot–Sisask $L^{2m}$ Almost-Periodicity Engine

This module formalizes in pure `Finset` algebra (zero measure theory, zero probability monads):

1. **`choose_two_mul_le`**: Elementary binomial comparison $\binom{2m}{2j} \le \binom{m}{j} (2m)^j$
   for all $0 \le j \le m$.
2. **`rademacher_khintchine_even`**: Even-moment Khintchine inequality on the discrete hypercube
   `Fin K → Bool`:
   $$\sum_{\varepsilon : \mathrm{Fin}\, K \to \mathrm{Bool}}
       \left(\sum_{r : \mathrm{Fin}\, K} (\text{if } \varepsilon\, r \text{ then } a\, r \text{ else } -a\, r)\right)^{2m}
     \le 2^K \cdot (2m)^m \cdot \left(\sum_{r : \mathrm{Fin}\, K} (a\, r)^2\right)^m.$$
3. **`croot_sisask_empirical_moment_le`**: Croot–Sisask empirical-translate approximation in
   $L^{2m}(G)$ over $K$-tuples `b : Fin K → B` for any `B : Finset G` and `Φ : G → ℝ`:
   $$\sum_{b : \mathrm{Fin}\, K \to B} \sum_{x \in G}
       \left(|B| \sum_{r : \mathrm{Fin}\, K} \Phi(x - b\, r) - K \sum_{y \in B} \Phi(x - y)\right)^{2m}
     \le |B|^K \cdot (8 m K)^m \cdot |B|^{2m} \cdot \sum_{x \in G} \Phi(x)^{2m}.$$
-/

namespace Erdos3

section Khintchine

/-- Binomial domination $\binom{2m}{2j} \le \binom{m}{j} (2m)^j$ for all $j \le m$. -/
theorem choose_two_mul_le (m j : ℕ) (hj : j ≤ m) :
    Nat.choose (2 * m) (2 * j) ≤ Nat.choose m j * (2 * m) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_lt : j < m := Nat.lt_of_succ_le hj
    have ih' := ih hj_lt.le
    have h1 := Nat.choose_succ_right_eq (2 * m) (2 * j + 1)
    have h2 := Nat.choose_succ_right_eq (2 * m) (2 * j)
    have h3 := Nat.choose_succ_right_eq m j
    have hcomb :
        Nat.choose (2 * m) (2 * (j + 1)) * (2 * (j + 1) * (2 * j + 1)) =
          Nat.choose (2 * m) (2 * j) * ((2 * (m - j)) * (2 * m - (2 * j + 1))) := by
      have e1 : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
      have e2 : 2 * (m - j) = 2 * m - 2 * j := by omega
      rw [e1, e2]
      calc
        Nat.choose (2 * m) (2 * j + 1 + 1) * ((2 * j + 1 + 1) * (2 * j + 1))
            = (Nat.choose (2 * m) (2 * j + 1 + 1) * (2 * j + 1 + 1)) * (2 * j + 1) := by ring
        _ = (Nat.choose (2 * m) (2 * j + 1) * (2 * m - (2 * j + 1))) * (2 * j + 1) := by rw [h1]
        _ = (Nat.choose (2 * m) (2 * j + 1) * (2 * j + 1)) * (2 * m - (2 * j + 1)) := by ring
        _ = Nat.choose (2 * m) (2 * j) * ((2 * m - 2 * j) * (2 * m - (2 * j + 1))) := by
          rw [h2]; ring
    have hfactor_le : 2 * m - (2 * j + 1) ≤ (2 * j + 1) * (2 * m) := by
      have hsub : 2 * m - (2 * j + 1) ≤ 2 * m := Nat.sub_le _ _
      have hmul : 2 * m ≤ (2 * j + 1) * (2 * m) := Nat.le_mul_of_pos_left _ (by omega)
      exact hsub.trans hmul
    have hstep_mul :
        Nat.choose (2 * m) (2 * (j + 1)) * (2 * (j + 1) * (2 * j + 1)) ≤
          (Nat.choose m (j + 1) * (2 * m) ^ (j + 1)) * (2 * (j + 1) * (2 * j + 1)) := by
      calc
        Nat.choose (2 * m) (2 * (j + 1)) * (2 * (j + 1) * (2 * j + 1))
            = Nat.choose (2 * m) (2 * j) * ((2 * (m - j)) * (2 * m - (2 * j + 1))) := hcomb
        _ ≤ (Nat.choose m j * (2 * m) ^ j) * ((2 * (m - j)) * ((2 * j + 1) * (2 * m))) :=
          Nat.mul_le_mul ih' (Nat.mul_le_mul_left _ hfactor_le)
        _ = (Nat.choose m j * (m - j)) * (2 * (2 * j + 1) * (2 * m) ^ (j + 1)) := by
          rw [pow_succ]; ring
        _ = (Nat.choose m (j + 1) * (j + 1)) * (2 * (2 * j + 1) * (2 * m) ^ (j + 1)) := by
          rw [← h3]
        _ = (Nat.choose m (j + 1) * (2 * m) ^ (j + 1)) * (2 * (j + 1) * (2 * j + 1)) := by ring
    exact Nat.le_of_mul_le_mul_right hstep_mul (by positivity)

/-- Cancellation of odd powers in `(S + t)^(2m) + (S - t)^(2m)`. -/
theorem add_pow_add_sub_pow_even (S t : ℝ) (m : ℕ) :
    (S + t) ^ (2 * m) + (S - t) ^ (2 * m) =
      2 * ∑ j ∈ Finset.range (m + 1),
        (Nat.choose (2 * m) (2 * j) : ℝ) * S ^ (2 * (m - j)) * t ^ (2 * j) := by
  have h1 := add_pow t S (2 * m)
  have h2 := add_pow (-t) S (2 * m)
  have hcomm1 : S + t = t + S := add_comm S t
  have hcomm2 : S - t = (-t) + S := by ring
  rw [hcomm1, hcomm2, h1, h2, ← Finset.sum_add_distrib]
  have hcomb : ∀ k ∈ Finset.range (2 * m + 1),
      t ^ k * S ^ (2 * m - k) * (Nat.choose (2 * m) k : ℝ) +
        (-t) ^ k * S ^ (2 * m - k) * (Nat.choose (2 * m) k : ℝ) =
      (Nat.choose (2 * m) k : ℝ) * S ^ (2 * m - k) * (t ^ k + (-t) ^ k) := by
    intro k _; ring
  rw [Finset.sum_congr rfl hcomb]
  let evens : Finset ℕ := (Finset.range (m + 1)).image (fun j : ℕ ↦ 2 * j)
  have hsub_range : evens ⊆ Finset.range (2 * m + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    have hj_lt : j < m + 1 := Finset.mem_range.mp hj
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_subset hsub_range]
  · rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub_eq : 2 * m - 2 * j = 2 * (m - j) := by omega
    have heven : (-t) ^ (2 * j) = t ^ (2 * j) := (even_two_mul j).neg_pow t
    rw [hsub_eq, heven]
    ring
  · intro k hk hnot
    have hodd : Odd k := by
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | hodd
      · exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, by ring⟩
        have hk_lt : j + j < 2 * m + 1 := Finset.mem_range.mp hk
        omega
      · exact hodd
    rw [hodd.neg_pow]
    ring

/-- **Even-Moment Rademacher Khintchine Inequality**:
For every dimension `K : ℕ`, moment `m : ℕ`, and vector `a : Fin K → ℝ`,
$$\sum_{\varepsilon : \mathrm{Fin}\, K \to \mathrm{Bool}}
    \left(\sum_{r : \mathrm{Fin}\, K} (\text{if } \varepsilon\, r \text{ then } a\, r \text{ else } -a\, r)\right)^{2m}
  \le 2^K \cdot (2m)^m \cdot \left(\sum_{r : \mathrm{Fin}\, K} (a\, r)^2\right)^m.$$ -/
theorem rademacher_khintchine_even (K m : ℕ) (a : Fin K → ℝ) :
    ∑ ε : Fin K → Bool,
        (∑ r : Fin K, if ε r then a r else -a r) ^ (2 * m) ≤
      (2 : ℝ) ^ K * ((2 * m : ℝ) ^ m) * (∑ r : Fin K, (a r) ^ 2) ^ m := by
  classical
  induction K generalizing m with
  | zero =>
    rcases m with _ | m
    · simp
    · have hm0 : 2 * (m + 1) ≠ 0 := by omega
      simp [zero_pow hm0]
  | succ K ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (K + 1) ↦ Bool)).sum_comp]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ (b : Bool) (ε' : Fin K → Bool),
        (∑ r : Fin (K + 1),
            if (Fin.snocEquiv (fun _ : Fin (K + 1) ↦ Bool) (b, ε')) r
            then a r else -a r) =
          (∑ r : Fin K, if ε' r then a r.castSucc else -a r.castSucc) +
            (if b then a (Fin.last K) else -a (Fin.last K)) := by
      intro b ε'
      rw [Fin.sum_univ_castSucc]
      dsimp [Fin.snocEquiv]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hsplit]
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
    let S : (Fin K → Bool) → ℝ := fun ε' ↦
      ∑ r : Fin K, if ε' r then a r.castSucc else -a r.castSucc
    let t : ℝ := a (Fin.last K)
    let A : ℝ := ∑ r : Fin K, (a r.castSucc) ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hbool :
        (∑ ε' : Fin K → Bool,
            ((S ε' + if true = true then t else -t) ^ (2 * m) +
             (S ε' + if false = true then t else -t) ^ (2 * m))) =
          2 * ∑ j ∈ Finset.range (m + 1),
            (Nat.choose (2 * m) (2 * j) : ℝ) * t ^ (2 * j) *
              ∑ ε' : Fin K → Bool, (S ε') ^ (2 * (m - j)) := by
      have hpairs : ∀ ε' : Fin K → Bool,
          (S ε' + if true = true then t else -t) ^ (2 * m) +
            (S ε' + if false = true then t else -t) ^ (2 * m) =
          2 * ∑ j ∈ Finset.range (m + 1),
            (Nat.choose (2 * m) (2 * j) : ℝ) * (S ε') ^ (2 * (m - j)) * t ^ (2 * j) := by
        intro ε'
        simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]
        exact add_pow_add_sub_pow_even (S ε') t m
      refine (Finset.sum_congr rfl fun ε' _ ↦ hpairs ε').trans ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfactor : ∀ ε' : Fin K → Bool,
          (Nat.choose (2 * m) (2 * j) : ℝ) * (S ε') ^ (2 * (m - j)) * t ^ (2 * j) =
            ((Nat.choose (2 * m) (2 * j) : ℝ) * t ^ (2 * j)) * (S ε') ^ (2 * (m - j)) :=
        fun _ ↦ by ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum]
    change (∑ ε' : Fin K → Bool,
        ((S ε' + if true = true then t else -t) ^ (2 * m) +
         (S ε' + if false = true then t else -t) ^ (2 * m))) ≤ _
    rw [hbool]
    have hterm_le : ∀ j ∈ Finset.range (m + 1),
        (Nat.choose (2 * m) (2 * j) : ℝ) * t ^ (2 * j) *
            (∑ ε' : Fin K → Bool, (S ε') ^ (2 * (m - j))) ≤
          (2 : ℝ) ^ K * ((2 * m : ℝ) ^ m) *
            ((Nat.choose m j : ℝ) * A ^ (m - j) * (t ^ 2) ^ j) := by
      intro j hj
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hchoose : (Nat.choose (2 * m) (2 * j) : ℝ) ≤
          (Nat.choose m j : ℝ) * (2 * m : ℝ) ^ j := by
        exact_mod_cast choose_two_mul_le m j hj_le
      have hih := ih (m - j) (fun r ↦ a r.castSucc)
      have ht_nn : 0 ≤ t ^ (2 * j) := (even_two_mul j).pow_nonneg t
      have hS_nn : 0 ≤ ∑ ε' : Fin K → Bool, (S ε') ^ (2 * (m - j)) :=
        Finset.sum_nonneg fun ε' _ ↦ (even_two_mul (m - j)).pow_nonneg _
      have hpow_le : (2 * ((m - j : ℕ) : ℝ)) ^ (m - j) * (2 * m : ℝ) ^ j ≤ (2 * m : ℝ) ^ m := by
        have hbase : (2 * ((m - j : ℕ) : ℝ)) ≤ (2 * m : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le m j)
        have h1 : (2 * ((m - j : ℕ) : ℝ)) ^ (m - j) ≤ (2 * m : ℝ) ^ (m - j) :=
          pow_le_pow_left₀ (by positivity) hbase (m - j)
        calc
          (2 * ((m - j : ℕ) : ℝ)) ^ (m - j) * (2 * m : ℝ) ^ j
              ≤ (2 * m : ℝ) ^ (m - j) * (2 * m : ℝ) ^ j :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (2 * m : ℝ) ^ (m - j + j) := (pow_add _ _ _).symm
          _ = (2 * m : ℝ) ^ m := by rw [Nat.sub_add_cancel hj_le]
      have ht_pow : t ^ (2 * j) = (t ^ 2) ^ j := pow_mul t 2 j
      calc
        (Nat.choose (2 * m) (2 * j) : ℝ) * t ^ (2 * j) *
            (∑ ε' : Fin K → Bool, (S ε') ^ (2 * (m - j)))
            ≤ ((Nat.choose m j : ℝ) * (2 * m : ℝ) ^ j) * t ^ (2 * j) *
                ((2 : ℝ) ^ K * ((2 * ((m - j : ℕ) : ℝ)) ^ (m - j)) * A ^ (m - j)) := by
          have hc1 := mul_le_mul_of_nonneg_right hchoose ht_nn
          exact mul_le_mul hc1 hih hS_nn (by positivity)
        _ = (2 : ℝ) ^ K * ((2 * ((m - j : ℕ) : ℝ)) ^ (m - j) * (2 * m : ℝ) ^ j) *
              ((Nat.choose m j : ℝ) * A ^ (m - j) * (t ^ 2) ^ j) := by
          rw [ht_pow]
          ring
        _ ≤ (2 : ℝ) ^ K * ((2 * m : ℝ) ^ m) *
              ((Nat.choose m j : ℝ) * A ^ (m - j) * (t ^ 2) ^ j) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by positivity)) ?_
          positivity
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum] at hsum_le
    have hbinom :
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * A ^ (m - j) * (t ^ 2) ^ j =
          (A + t ^ 2) ^ m := by
      have hcomm : A + t ^ 2 = t ^ 2 + A := add_comm A (t ^ 2)
      rw [hcomm, add_pow (t ^ 2) A m]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hA_last : A + t ^ 2 = ∑ r : Fin (K + 1), (a r) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
    rw [hbinom, hA_last] at hsum_le
    have h2 : 2 * ((2 : ℝ) ^ K * (2 * (m : ℝ)) ^ m * (∑ r : Fin (K + 1), (a r) ^ 2) ^ m) =
        (2 : ℝ) ^ (K + 1) * (2 * (m : ℝ)) ^ m * (∑ r : Fin (K + 1), (a r) ^ 2) ^ m := by
      rw [pow_succ']
      ring
    linarith

end Khintchine

section CrootSisaskSymmetrization

/-- Self-contained Bernoulli inequality `1 + p * u ≤ (1 + u) ^ p` for `u ≥ -1`. -/
theorem bernoulli_one_add_pow {u : ℝ} (hu : -1 ≤ u) (p : ℕ) :
    1 + (p : ℝ) * u ≤ (1 + u) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ]
    push_cast
    have h1u : 0 ≤ 1 + u := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1u
    nlinarith [sq_nonneg u]

/-- **Elementary Finite Power-Mean / Jensen Inequality for All `p ≥ 1`**
(proved via Bernoulli's inequality with zero convexity imports):
For any `s : Finset ι`, `f : ι → ℝ` non-negative on `s`, and `p ≥ 1`,
`(∑ i ∈ s, f i) ^ p ≤ (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, (f i) ^ p`. -/
theorem finset_sum_nonneg_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℕ} (hp : 1 ≤ p) :
    (∑ i ∈ s, f i) ^ p ≤
      (s.card : ℝ) ^ (p - 1) * ∑ i ∈ s, (f i) ^ p := by
  by_cases hs : s.Nonempty
  · let S : ℝ := ∑ i ∈ s, f i
    by_cases hS0 : S = 0
    · change S ^ p ≤ _
      rw [hS0, zero_pow (by omega)]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i hi ↦ pow_nonneg (hf i hi) p)
    · have hS_nn : 0 ≤ S := Finset.sum_nonneg hf
      have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hN_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
      let c : ℝ := S / (s.card : ℝ)
      have hc_pos : 0 < c := div_pos hS_pos hN_pos
      have hbernoulli : ∀ i ∈ s,
          (p : ℝ) * c ^ (p - 1) * f i ≤
            ((p - 1 : ℕ) : ℝ) * c ^ p + (f i) ^ p := by
        intro i hi
        have hge : (-1 : ℝ) ≤ f i / c - 1 := by
          have hdiv_nn : 0 ≤ f i / c := div_nonneg (hf i hi) hc_pos.le
          linarith
        have hb := bernoulli_one_add_pow hge p
        have h1 : 1 + (f i / c - 1) = f i / c := by ring
        rw [h1, div_pow] at hb
        have hc_pow_pos : 0 < c ^ p := pow_pos hc_pos p
        have hmul := mul_le_mul_of_nonneg_right hb hc_pow_pos.le
        have hdiv_cancel : ((f i) ^ p / c ^ p) * c ^ p = (f i) ^ p :=
          div_mul_cancel₀ ((f i) ^ p) hc_pow_pos.ne'
        have hsplit_c : c ^ p = c * c ^ (p - 1) := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
        have hmul_c : (f i / c) * c ^ p = f i * c ^ (p - 1) := by
          rw [hsplit_c, ← mul_assoc, div_mul_cancel₀ (f i) hc_pos.ne']
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp, Nat.cast_one]
        rw [hdiv_cancel] at hmul
        rw [hcast]
        nlinarith
      have hsum_b := Finset.sum_le_sum hbernoulli
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_b
      have hcN : (s.card : ℝ) * c = S := mul_div_cancel₀ S hN_pos.ne'
      have hc_pow : (s.card : ℝ) ^ p * c ^ p = S ^ p := by
        rw [← mul_pow, hcN]
      have hc_pow1 : (s.card : ℝ) ^ (p - 1) * (c ^ (p - 1) * S) = S ^ p := by
        calc
          (s.card : ℝ) ^ (p - 1) * (c ^ (p - 1) * S)
              = ((s.card : ℝ) * c) ^ (p - 1) * S := by rw [mul_pow]; ring
          _ = S ^ (p - 1) * S := by rw [hcN]
          _ = S ^ p := by
            conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
      have hscale := mul_le_mul_of_nonneg_left hsum_b
        (pow_nonneg hN_pos.le (p - 1))
      have hcard_c :
          (s.card : ℝ) ^ (p - 1) * ((s.card : ℝ) * (((p - 1 : ℕ) : ℝ) * c ^ p)) =
            ((p - 1 : ℕ) : ℝ) * S ^ p := by
        calc
          (s.card : ℝ) ^ (p - 1) * ((s.card : ℝ) * (((p - 1 : ℕ) : ℝ) * c ^ p))
              = ((p - 1 : ℕ) : ℝ) * (((s.card : ℝ) ^ (p - 1) * (s.card : ℝ)) * c ^ p) := by
            ring
          _ = ((p - 1 : ℕ) : ℝ) * ((s.card : ℝ) ^ p * c ^ p) := by
            congr 2
            conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
          _ = ((p - 1 : ℕ) : ℝ) * S ^ p := by rw [hc_pow]
      have hlhs_eq :
          (s.card : ℝ) ^ (p - 1) * ((p : ℝ) * c ^ (p - 1) * S) =
            (p : ℝ) * S ^ p := by
        change (s.card : ℝ) ^ (p - 1) * ((p : ℝ) * c ^ (p - 1) * ∑ i ∈ s, f i) = _
        have hS_def : ∑ i ∈ s, f i = S := rfl
        rw [hS_def]
        calc
          (s.card : ℝ) ^ (p - 1) * ((p : ℝ) * c ^ (p - 1) * S)
              = (p : ℝ) * ((s.card : ℝ) ^ (p - 1) * (c ^ (p - 1) * S)) := by ring
          _ = (p : ℝ) * S ^ p := by rw [hc_pow1]
      have hsub1 : (p : ℝ) - ((p - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub hp, Nat.cast_one]
        ring
      have hsubS : (p : ℝ) * S ^ p - ((p - 1 : ℕ) : ℝ) * S ^ p = S ^ p := by
        rw [← sub_mul, hsub1, one_mul]
      rw [mul_add] at hscale
      change S ^ p ≤ _
      have hS_sum : ∑ i ∈ s, f i = S := rfl
      rw [hS_sum, hlhs_eq, hcard_c] at hscale
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [zero_pow (Nat.one_le_iff_ne_zero.mp hp)]

/-- Signed even-power specialization of `finset_sum_nonneg_pow_le`. -/
theorem finset_sum_even_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ s, f i) ^ (2 * m) ≤
      (s.card : ℝ) ^ (2 * m - 1) * ∑ i ∈ s, (f i) ^ (2 * m) := by
  have htri : (∑ i ∈ s, f i) ^ (2 * m) ≤ (∑ i ∈ s, |f i|) ^ (2 * m) := by
    rw [← (even_two_mul m).pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs f s) (2 * m)
  have hj := finset_sum_nonneg_pow_le s (fun i ↦ |f i|) (fun _ _ ↦ abs_nonneg _)
    (show 1 ≤ 2 * m by omega)
  have habs : ∑ i ∈ s, |f i| ^ (2 * m) = ∑ i ∈ s, (f i) ^ (2 * m) :=
    Finset.sum_congr rfl fun i _ ↦ (even_two_mul m).pow_abs (f i)
  rw [habs] at hj
  exact le_trans htri hj

/-- **Croot–Sisask $L^{2m}(G)$ Symmetrization & Empirical Approximation Theorem**:
For any finite additive abelian group `G`, subset `B : Finset G`, function `Φ : G → ℝ`, sample
count `K ≥ 1`, and moment `m ≥ 1`, the `(2 * m)`-th `L^{2m}(G)` deviation of the `K`-sample sum
from the `B`-sum satisfies:
$$\sum_{b : \mathrm{Fin}\, K \to B} \sum_{x \in G}
    \left(|B| \sum_{r : \mathrm{Fin}\, K} \Phi(x - b\, r) - K \sum_{y \in B} \Phi(x - y)\right)^{2m}
  \le |B|^K \cdot (8 m K)^m \cdot |B|^{2m} \cdot \sum_{x \in G} \Phi(x)^{2m}.$$
Dividing by `|B|^K * |G| * (K * |B|)^(2m)` gives the classic Croot–Sisask bound
`𝔼_b ‖A_b - Φ ∗ μ_B‖_{2m}^{2m} ≤ (8 m / K)^m ‖Φ‖_{2m}^{2m}`. -/
theorem croot_sisask_empirical_moment_le {G : Type*} [AddCommGroup G] [Fintype G]
    (B : Finset G) (Φ : G → ℝ) {K m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) :
    ∑ b : Fin K → B, ∑ x : G,
        ((B.card : ℝ) * (∑ r : Fin K, Φ (x - (b r : G))) -
          (K : ℝ) * ∑ y ∈ B, Φ (x - y)) ^ (2 * m) ≤
      (B.card : ℝ) ^ K * ((8 * m * K : ℝ) ^ m) * (B.card : ℝ) ^ (2 * m) *
        ∑ x : G, (Φ x) ^ (2 * m) := by
  classical
  by_cases hB : B.Nonempty
  · -- Step 1: Rewrite `(B.card * ∑_r Φ(x - b_r) - K * ∑_y Φ(x - y))` as `∑_{b' : Fin K → B}` average
    have hB_card_pos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB.card_pos
    have hdiff_id : ∀ (b : Fin K → B) (x : G),
        (B.card : ℝ) ^ (K - 1) *
            ((B.card : ℝ) * (∑ r : Fin K, Φ (x - (b r : G))) -
              (K : ℝ) * ∑ y ∈ B, Φ (x - y)) =
          ∑ b' : Fin K → B, ∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G))) := by
      intro b x
      simp_rw [Finset.sum_sub_distrib]
      have h1 : (∑ _b' : Fin K → B, ∑ r : Fin K, Φ (x - (b r : G))) =
          (B.card : ℝ) ^ K * ∑ r : Fin K, Φ (x - (b r : G)) := by
        simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_coe, Fintype.card_fin]
      have h2 : (∑ b' : Fin K → B, ∑ r : Fin K, Φ (x - (b' r : G))) =
          (K : ℝ) * ((B.card : ℝ) ^ (K - 1) * ∑ y ∈ B, Φ (x - y)) := by
        rw [Finset.sum_comm]
        have coord_sum : ∀ r : Fin K,
            (∑ b' : Fin K → B, Φ (x - (b' r : G))) =
              (B.card : ℝ) ^ (K - 1) * ∑ y ∈ B, Φ (x - y) := by
          intro r
          rw [← (Equiv.piSplitAt r (fun _ : Fin K ↦ B)).symm.sum_comp, Fintype.sum_prod_type]
          simp only [Equiv.piSplitAt_symm_apply, dite_true]
          have hrest : Fintype.card ({i : Fin K // i ≠ r} → B) = B.card ^ (K - 1) := by
            rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_subtype_compl,
              Fintype.card_fin, Fintype.card_unique]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hrest, Nat.cast_pow]
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.univ_eq_attach]
          exact Finset.sum_attach B (fun y ↦ Φ (x - y))
        simp only [coord_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [h1, h2]
      have hpowK : (B.card : ℝ) ^ K = (B.card : ℝ) ^ (K - 1) * (B.card : ℝ) := by
        conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
      rw [hpowK]
      ring
    -- Step 2: Apply `finset_sum_even_pow_le` over `b' : Fin K → B` for each `(b, x)`
    have hjensen : ∀ (b : Fin K → B) (x : G),
        (B.card : ℝ) ^ ((K - 1) * (2 * m)) *
            ((B.card : ℝ) * (∑ r : Fin K, Φ (x - (b r : G))) -
              (K : ℝ) * ∑ y ∈ B, Φ (x - y)) ^ (2 * m) ≤
          ((B.card : ℝ) ^ K) ^ (2 * m - 1) *
            ∑ b' : Fin K → B,
              (∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m) := by
      intro b x
      have hlhs_pow :
          (B.card : ℝ) ^ ((K - 1) * (2 * m)) *
              ((B.card : ℝ) * (∑ r : Fin K, Φ (x - (b r : G))) -
                (K : ℝ) * ∑ y ∈ B, Φ (x - y)) ^ (2 * m) =
            ((B.card : ℝ) ^ (K - 1) *
              ((B.card : ℝ) * (∑ r : Fin K, Φ (x - (b r : G))) -
                (K : ℝ) * ∑ y ∈ B, Φ (x - y))) ^ (2 * m) := by
        rw [mul_pow, ← pow_mul]
      rw [hlhs_pow, hdiff_id b x]
      have hj := finset_sum_even_pow_le (Finset.univ : Finset (Fin K → B))
        (fun b' : Fin K → B ↦ ∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G)))) hm
      have hcard_pi : ((Finset.univ : Finset (Fin K → B)).card : ℝ) = (B.card : ℝ) ^ K := by
        simp [Fintype.card_coe, Fintype.card_fin]
      rwa [hcard_pi] at hj
    -- Step 3: Symmetrize `(b, b')` with Rademacher signs `ε : Fin K → Bool`
    have hsymm : ∀ (ε : Fin K → Bool) (x : G),
        (∑ b : Fin K → B, ∑ b' : Fin K → B,
            (∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m)) =
          ∑ b : Fin K → B, ∑ b' : Fin K → B,
            (∑ r : Fin K,
              if ε r then Φ (x - (b r : G)) - Φ (x - (b' r : G))
              else -(Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m) := by
      intro ε x
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv
        { toFun := fun p : (Fin K → B) × (Fin K → B) ↦
            (fun r ↦ if ε r then p.1 r else p.2 r,
             fun r ↦ if ε r then p.2 r else p.1 r)
          invFun := fun p : (Fin K → B) × (Fin K → B) ↦
            (fun r ↦ if ε r then p.1 r else p.2 r,
             fun r ↦ if ε r then p.2 r else p.1 r)
          left_inv := fun ⟨b, b'⟩ ↦ by
            ext r <;> by_cases hε : ε r <;> simp [hε]
          right_inv := fun ⟨b, b'⟩ ↦ by
            ext r <;> by_cases hε : ε r <;> simp [hε] } _ _ fun ⟨b, b'⟩ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hε : ε r <;> simp [hε]
    -- Step 4: Average over `ε : Fin K → Bool` and apply `rademacher_khintchine_even` + Jensen
    have hkhintchine_x : ∀ x : G,
        (2 : ℝ) ^ K *
            (∑ b : Fin K → B, ∑ b' : Fin K → B,
              (∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m)) ≤
          (2 : ℝ) ^ K * ((2 * m : ℝ) ^ m * (K : ℝ) ^ (m - 1)) *
            ∑ b : Fin K → B, ∑ b' : Fin K → B, ∑ r : Fin K,
              (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ (2 * m) := by
      intro x
      have havg :
          (2 : ℝ) ^ K *
              (∑ b : Fin K → B, ∑ b' : Fin K → B,
                (∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m)) =
            ∑ b : Fin K → B, ∑ b' : Fin K → B, ∑ ε : Fin K → Bool,
              (∑ r : Fin K,
                if ε r then Φ (x - (b r : G)) - Φ (x - (b' r : G))
                else -(Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m) := by
        have h1 :
            (∑ ε : Fin K → Bool, ∑ b : Fin K → B, ∑ b' : Fin K → B,
                (∑ r : Fin K,
                  if ε r then Φ (x - (b r : G)) - Φ (x - (b' r : G))
                  else -(Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m)) =
              (2 : ℝ) ^ K *
                (∑ b : Fin K → B, ∑ b' : Fin K → B,
                  (∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m)) := by
          simp_rw [← hsymm _ x]
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
        rw [← h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      rw [havg]
      have hpt_bb : ∀ (b b' : Fin K → B),
          (∑ ε : Fin K → Bool,
              (∑ r : Fin K,
                if ε r then Φ (x - (b r : G)) - Φ (x - (b' r : G))
                else -(Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m)) ≤
            (2 : ℝ) ^ K * ((2 * m : ℝ) ^ m * (K : ℝ) ^ (m - 1)) *
              ∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ (2 * m) := by
        intro b b'
        have hrk := rademacher_khintchine_even K m
          (fun r : Fin K ↦ Φ (x - (b r : G)) - Φ (x - (b' r : G)))
        have hsq_jensen :
            (∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ 2) ^ m ≤
              (K : ℝ) ^ (m - 1) *
                ∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ (2 * m) := by
          have hj := finset_sum_nonneg_pow_le (Finset.univ : Finset (Fin K))
            (fun r : Fin K ↦ (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ 2)
            (fun _ _ ↦ sq_nonneg _) hm
          have hcard : ((Finset.univ : Finset (Fin K)).card : ℝ) = (K : ℝ) := by
            simp [Fintype.card_fin]
          have hpow2 : ∀ r : Fin K,
              ((Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ 2) ^ m =
                (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ (2 * m) :=
            fun r ↦ (pow_mul _ 2 m).symm
          simp_rw [hcard, hpow2] at hj
          exact hj
        calc
          (∑ ε : Fin K → Bool,
              (∑ r : Fin K,
                if ε r then Φ (x - (b r : G)) - Φ (x - (b' r : G))
                else -(Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m))
              ≤ (2 : ℝ) ^ K * ((2 * m : ℝ) ^ m) *
                  (∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ 2) ^ m := hrk
          _ ≤ (2 : ℝ) ^ K * ((2 * m : ℝ) ^ m) *
                ((K : ℝ) ^ (m - 1) *
                  ∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ (2 * m)) :=
              mul_le_mul_of_nonneg_left hsq_jensen (by positivity)
          _ = (2 : ℝ) ^ K * ((2 * m : ℝ) ^ m * (K : ℝ) ^ (m - 1)) *
                ∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ (2 * m) := by ring
      have hsum_bb := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → B))) fun b _ ↦
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → B))) fun b' _ ↦ hpt_bb b b'
      simp_rw [← Finset.mul_sum] at hsum_bb
      exact hsum_bb
    have htwo_pow : ∀ u v : ℝ,
        (u - v) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m - 1) * (u ^ (2 * m) + v ^ (2 * m)) := by
      intro u v
      have hj := finset_sum_even_pow_le (Finset.univ : Finset (Fin 2))
        (fun i : Fin 2 ↦ if i = 0 then u else -v) hm
      have hcard2 : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by norm_num
      have hl : (∑ i : Fin 2, if i = 0 then u else -v) = u - v := by
        rw [Fin.sum_univ_two]
        simp [sub_eq_add_neg]
      have hr : (∑ i : Fin 2, (if i = 0 then u else -v) ^ (2 * m)) =
          u ^ (2 * m) + v ^ (2 * m) := by
        rw [Fin.sum_univ_two]
        simp [(even_two_mul m).neg_pow]
      rw [hcard2, hl, hr] at hj
      exact hj
    have hsum_diff :
        ∑ x : G, ∑ b : Fin K → B, ∑ b' : Fin K → B, ∑ r : Fin K,
            (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ (2 * m) ≤
          (2 : ℝ) ^ (2 * m) * (K : ℝ) * (B.card : ℝ) ^ (2 * K) *
            ∑ x : G, (Φ x) ^ (2 * m) := by
      have hle1 :
          ∑ x : G, ∑ b : Fin K → B, ∑ b' : Fin K → B, ∑ r : Fin K,
              (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ (2 * m) ≤
            (2 : ℝ) ^ (2 * m - 1) *
              ∑ b : Fin K → B, ∑ b' : Fin K → B, ∑ r : Fin K,
                ((∑ x : G, (Φ (x - (b r : G))) ^ (2 * m)) +
                 (∑ x : G, (Φ (x - (b' r : G))) ^ (2 * m))) := by
        have hpt := Finset.sum_le_sum (s := (Finset.univ : Finset G)) fun x _ ↦
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → B))) fun b _ ↦
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → B))) fun b' _ ↦
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun r _ ↦
            htwo_pow (Φ (x - (b r : G))) (Φ (x - (b' r : G)))
        simp_rw [← Finset.mul_sum] at hpt
        refine le_trans hpt (le_of_eq ?_)
        rw [Finset.sum_comm]
        refine congrArg ((2 : ℝ) ^ (2 * m - 1) * ·) ?_
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        exact Finset.sum_add_distrib
      have hshift_Φ : ∀ y : G, ∑ x : G, (Φ (x - y)) ^ (2 * m) = ∑ x : G, (Φ x) ^ (2 * m) :=
        fun y ↦ Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ ↦ rfl
      simp_rw [hshift_Φ] at hle1
      refine le_trans hle1 (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow]
      have hpow2m : (2 : ℝ) ^ (2 * m - 1) * 2 = (2 : ℝ) ^ (2 * m) := by
        conv_rhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
      calc
        (2 : ℝ) ^ (2 * m - 1) *
            ((B.card : ℝ) ^ K * ((B.card : ℝ) ^ K * ((K : ℝ) *
              (∑ x : G, (Φ x) ^ (2 * m) + ∑ x : G, (Φ x) ^ (2 * m)))))
            = ((2 : ℝ) ^ (2 * m - 1) * 2) * (K : ℝ) * ((B.card : ℝ) ^ K * (B.card : ℝ) ^ K) *
                ∑ x : G, (Φ x) ^ (2 * m) := by ring
        _ = (2 : ℝ) ^ (2 * m) * (K : ℝ) * (B.card : ℝ) ^ (2 * K) *
              ∑ x : G, (Φ x) ^ (2 * m) := by
          rw [hpow2m, ← pow_add, ← two_mul]
    have htotal_jensen :
        (B.card : ℝ) ^ ((K - 1) * (2 * m)) *
            (∑ b : Fin K → B, ∑ x : G,
              ((B.card : ℝ) * (∑ r : Fin K, Φ (x - (b r : G))) -
                (K : ℝ) * ∑ y ∈ B, Φ (x - y)) ^ (2 * m)) ≤
          ((B.card : ℝ) ^ K) ^ (2 * m - 1) *
            ∑ x : G, ∑ b : Fin K → B, ∑ b' : Fin K → B,
              (∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m) := by
      have hj_sum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K → B))) fun b _ ↦
        Finset.sum_le_sum (s := (Finset.univ : Finset G)) fun x _ ↦ hjensen b x
      simp_rw [← Finset.mul_sum] at hj_sum
      refine le_trans hj_sum (le_of_eq ?_)
      congr 1
      exact Finset.sum_comm
    have hk_all :
        ∑ x : G, ∑ b : Fin K → B, ∑ b' : Fin K → B,
            (∑ r : Fin K, (Φ (x - (b r : G)) - Φ (x - (b' r : G)))) ^ (2 * m) ≤
          ((2 * m : ℝ) ^ m * (K : ℝ) ^ (m - 1)) *
            ∑ x : G, ∑ b : Fin K → B, ∑ b' : Fin K → B, ∑ r : Fin K,
              (Φ (x - (b r : G)) - Φ (x - (b' r : G))) ^ (2 * m) := by
      have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hsum_k := Finset.sum_le_sum (s := (Finset.univ : Finset G)) fun x _ ↦ hkhintchine_x x
      simp_rw [← Finset.mul_sum] at hsum_k
      rw [mul_assoc] at hsum_k
      exact le_of_mul_le_mul_left hsum_k h2K_pos
    have hcombined :
        (B.card : ℝ) ^ ((K - 1) * (2 * m)) *
            (∑ b : Fin K → B, ∑ x : G,
              ((B.card : ℝ) * (∑ r : Fin K, Φ (x - (b r : G))) -
                (K : ℝ) * ∑ y ∈ B, Φ (x - y)) ^ (2 * m)) ≤
          (B.card : ℝ) ^ ((K - 1) * (2 * m)) *
            ((B.card : ℝ) ^ K * ((8 * m * K : ℝ) ^ m) * (B.card : ℝ) ^ (2 * m) *
              ∑ x : G, (Φ x) ^ (2 * m)) := by
      refine le_trans htotal_jensen ?_
      refine le_trans (mul_le_mul_of_nonneg_left hk_all (by positivity)) ?_
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum_diff (by positivity)) (by positivity)) (le_of_eq ?_)
      have hB_exp : ((B.card : ℝ) ^ K) ^ (2 * m - 1) * (B.card : ℝ) ^ (2 * K) =
          (B.card : ℝ) ^ ((K - 1) * (2 * m)) * (B.card : ℝ) ^ K * (B.card : ℝ) ^ (2 * m) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        have h1le : 1 ≤ 2 * m := by omega
        have hk1 : K * (2 * m - 1) + 2 * K = (K - 1) * (2 * m) + K + 2 * m := by
          zify [h1le, hK]
          ring
        exact hk1
      have hK_exp : (K : ℝ) ^ (m - 1) * (K : ℝ) = (K : ℝ) ^ m := by
        conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      have h8mK : (2 * (m : ℝ)) ^ m * (2 : ℝ) ^ (2 * m) * (K : ℝ) ^ m =
          (8 * (m : ℝ) * (K : ℝ)) ^ m := by
        have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by
          rw [pow_mul]
          norm_num
        rw [h4, ← mul_pow, ← mul_pow]
        congr 1
        ring
      calc
        ((B.card : ℝ) ^ K) ^ (2 * m - 1) *
            (((2 * (m : ℝ)) ^ m * (K : ℝ) ^ (m - 1)) *
              ((2 : ℝ) ^ (2 * m) * (K : ℝ) * (B.card : ℝ) ^ (2 * K) *
                ∑ x : G, (Φ x) ^ (2 * m)))
            = (((B.card : ℝ) ^ K) ^ (2 * m - 1) * (B.card : ℝ) ^ (2 * K)) *
                ((2 * (m : ℝ)) ^ m * (2 : ℝ) ^ (2 * m) * ((K : ℝ) ^ (m - 1) * (K : ℝ))) *
                ∑ x : G, (Φ x) ^ (2 * m) := by ring
        _ = ((B.card : ℝ) ^ ((K - 1) * (2 * m)) * (B.card : ℝ) ^ K * (B.card : ℝ) ^ (2 * m)) *
              (8 * (m : ℝ) * (K : ℝ)) ^ m * ∑ x : G, (Φ x) ^ (2 * m) := by
          rw [hB_exp, hK_exp, h8mK]
        _ = (B.card : ℝ) ^ ((K - 1) * (2 * m)) *
              ((B.card : ℝ) ^ K * ((8 * (m : ℝ) * (K : ℝ)) ^ m) * (B.card : ℝ) ^ (2 * m) *
                ∑ x : G, (Φ x) ^ (2 * m)) := by ring
    exact le_of_mul_le_mul_left hcombined (pow_pos hB_card_pos _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
    have hempty : IsEmpty (Fin K → (∅ : Finset G)) := by
      refine ⟨fun b ↦ ?_⟩
      exact Finset.notMem_empty _ (b ⟨0, by omega⟩).2
    simp only [Finset.card_empty, Nat.cast_zero, Fintype.sum_empty]
    have hnn : 0 ≤ (0 : ℝ) ^ K * (8 * (m : ℝ) * (K : ℝ)) ^ m * (0 : ℝ) ^ (2 * m) *
        ∑ x : G, (Φ x) ^ (2 * m) := by
      refine mul_nonneg (by positivity) ?_
      exact Finset.sum_nonneg fun _ _ ↦ (even_two_mul m).pow_nonneg _
    exact hnn

end CrootSisaskSymmetrization

end Erdos3
