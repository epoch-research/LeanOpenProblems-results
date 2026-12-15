import Submission.Density

/-!
# A cubic Ramsey bound for the hypercube

For every `n`, this module proves the unconditional bound
`R(Q_n) ≤ 2^(3*n + 11) = 2048 * (2^n)^3`.  This improves the independent
quartic bound in `Submission.Density` but does not prove the conjectured
uniform linear bound.  The proof applies the finite dependent-random-choice
lemma from `Density` to an arbitrary half-dense bipartite relation.

At least one sixteenth of the left vertices have at least seven sixteenths of
the right vertices as neighbours.  Grouping the sample length into blocks of
three uses `(7/16)^3 ≥ 1/16`, and yields a cubic-size host without invoking
probability, convexity, or Jensen's inequality.
-/

namespace Erdos181Cubic

open Finset SimpleGraph Erdos181Density
open scoped BigOperators

noncomputable section

open Classical in
/-- A half-dense `N × N` relation, with `N = 16D`, has at least `D` left
vertices of degree at least `7D`. -/
theorem half_dense_high_seven (N D : ℕ) (hN : N = 16 * D) (hD : 0 < D)
    (R : Fin N → Fin N → Prop)
    (hdense : N * N ≤ 2 * ∑ x : Fin N, (univ.filter (R x) : Finset (Fin N)).card) :
    D ≤ (univ.filter (fun x : Fin N => 7 * D ≤ (univ.filter (R x) : Finset (Fin N)).card)).card := by
  classical
  let deg : Fin N → ℕ := fun x => (univ.filter (R x) : Finset (Fin N)).card
  let high : Finset (Fin N) := univ.filter (fun x => 7 * D ≤ deg x)
  let low : Finset (Fin N) := univ.filter (fun x => ¬ 7 * D ≤ deg x)
  have hdeg : ∀ x, deg x ≤ N := by
    intro x
    simpa [deg] using (Finset.card_le_univ (univ.filter (R x) : Finset (Fin N)))
  have hsplit : (∑ x ∈ high, deg x) + ∑ x ∈ low, deg x = ∑ x : Fin N, deg x := by
    simpa [high, low] using (Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin N))
      (fun x => 7 * D ≤ deg x) deg)
  have hhighsum : (∑ x ∈ high, deg x) ≤ high.card * N := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_card_nsmul high deg N (by intro x hx; exact hdeg x))
  have hlowdeg : ∀ x ∈ low, deg x ≤ 7 * D := by
    intro x hx
    have hx' : ¬ 7 * D ≤ deg x := (Finset.mem_filter.mp hx).2
    omega
  have hlowsum0 : (∑ x ∈ low, deg x) ≤ low.card * (7 * D) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul low deg (7 * D) hlowdeg
  have hlowsum : (∑ x ∈ low, deg x) ≤ N * (7 * D) := by
    exact hlowsum0.trans (Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ low))
  have hNpos : 0 < N := by omega
  change D ≤ high.card
  by_contra hn
  have hm : high.card * N < D * N := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hn) hNpos
  change N * N ≤ 2 * ∑ x : Fin N, deg x at hdense
  nlinarith

open Classical in
/-- A high-degree population gives a power-sum lower bound, with separate
population and degree thresholds. -/
theorem high_seven_power_sum (N D t : ℕ) (R : Fin N → Fin N → Prop)
    (h : D ≤ (univ.filter (fun x : Fin N => 7 * D ≤ (univ.filter (R x) : Finset (Fin N)).card)).card) :
    D * (7 * D) ^ t ≤ ∑ x : Fin N, ((univ.filter (R x) : Finset (Fin N)).card) ^ t := by
  classical
  let deg : Fin N → ℕ := fun x => (univ.filter (R x) : Finset (Fin N)).card
  let high : Finset (Fin N) := univ.filter (fun x => 7 * D ≤ deg x)
  change D ≤ high.card at h
  change D * (7 * D) ^ t ≤ ∑ x : Fin N, (deg x) ^ t
  have hpow : (∑ x ∈ high, (7 * D) ^ t) ≤ ∑ x ∈ high, (deg x) ^ t := by
    apply Finset.sum_le_sum
    intro x hx
    exact Nat.pow_le_pow_left (Finset.mem_filter.mp hx).2 t
  have hsub : (∑ x ∈ high, (deg x) ^ t) ≤ ∑ x : Fin N, (deg x) ^ t := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ high)
    intros
    exact Nat.zero_le _
  calc
    D * (7 * D) ^ t ≤ high.card * (7 * D) ^ t := Nat.mul_le_mul_right _ h
    _ = ∑ x ∈ high, (7 * D) ^ t := by simp
    _ ≤ ∑ x ∈ high, (deg x) ^ t := hpow
    _ ≤ ∑ x : Fin N, (deg x) ^ t := hsub

/-- The power-of-two estimate after multiplying the desired DRC inequality by
`16^ceil(n/2)`. -/
lemma cubic_scaled_numeric (n : ℕ) :
    let N := 2 ^ (3 * n + 10)
    let D := 2 ^ (3 * n + 6)
    let m := 2 ^ n
    let k := (n + 1) / 2
    let t := 3 * k
    16 ^ k * (m * N ^ t + N ^ n * m ^ t) < D * N ^ t := by
  dsimp only
  let k := (n + 1) / 2
  let t := 3 * k
  have hklo : n ≤ 2 * k := by dsimp [k]; omega
  have hkhi : 2 * k ≤ n + 1 := by dsimp [k]; omega
  have hkprod := Nat.mul_le_mul_left (3 * n) hklo
  have h1 : 4 * k + n + (3 * n + 10) * t + 2 ≤
      (3 * n + 6) + (3 * n + 10) * t := by
    dsimp [t]
    nlinarith
  have h2 : 4 * k + (3 * n + 10) * n + n * t + 2 ≤
      (3 * n + 6) + (3 * n + 10) * t := by
    dsimp [t]
    nlinarith
  have hp := sum_two_powers_lt h1 h2
  have hid1 : 16 ^ k * (2 ^ n * (2 ^ (3 * n + 10)) ^ t) =
      2 ^ (4 * k + n + (3 * n + 10) * t) := by
    have h16 : 16 ^ k = 2 ^ (4 * k) := by norm_num [pow_mul]
    rw [h16, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hid2 : 16 ^ k * ((2 ^ (3 * n + 10)) ^ n * (2 ^ n) ^ t) =
      2 ^ (4 * k + (3 * n + 10) * n + n * t) := by
    have h16 : 16 ^ k = 2 ^ (4 * k) := by norm_num [pow_mul]
    rw [h16, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hid3 : 2 ^ (3 * n + 6) * (2 ^ (3 * n + 10)) ^ t =
      2 ^ ((3 * n + 6) + (3 * n + 10) * t) := by
    rw [← pow_mul, ← pow_add]
  change 16 ^ k * (2 ^ n * (2 ^ (3 * n + 10)) ^ t +
      (2 ^ (3 * n + 10)) ^ n * (2 ^ n) ^ t) <
      2 ^ (3 * n + 6) * (2 ^ (3 * n + 10)) ^ t
  rw [mul_add, hid1, hid2, hid3]
  exact hp

/-- The numerical DRC hypothesis with a cubic-sized host. -/
lemma cubic_drc_numeric (n : ℕ) :
    let N := 2 ^ (3 * n + 10)
    let D := 2 ^ (3 * n + 6)
    let m := 2 ^ n
    let t := 3 * ((n + 1) / 2)
    m * N ^ t + N ^ n * m ^ t < D * (7 * D) ^ t := by
  dsimp only
  let N := 2 ^ (3 * n + 10)
  let D := 2 ^ (3 * n + 6)
  let m := 2 ^ n
  let k := (n + 1) / 2
  let t := 3 * k
  have hND : N = 16 * D := by
    dsimp [N, D]
    have he : 3 * n + 10 = (3 * n + 6) + 4 := by omega
    rw [he, pow_add]
    norm_num
    ring
  have hbase : N ^ 3 ≤ 16 * (7 * D) ^ 3 := by
    rw [hND]
    nlinarith [Nat.zero_le (D ^ 3)]
  have hpow : N ^ t ≤ 16 ^ k * (7 * D) ^ t := by
    calc
      N ^ t = (N ^ 3) ^ k := by simp [t, pow_mul]
      _ ≤ (16 * (7 * D) ^ 3) ^ k := Nat.pow_le_pow_left hbase k
      _ = 16 ^ k * (7 * D) ^ t := by simp [t, mul_pow, pow_mul]
  have hscaled : 16 ^ k * (m * N ^ t + N ^ n * m ^ t) < D * N ^ t := by
    simpa [N, D, m, k, t] using cubic_scaled_numeric n
  have hpow' : D * N ^ t ≤ 16 ^ k * (D * (7 * D) ^ t) := by
    calc
      D * N ^ t ≤ D * (16 ^ k * (7 * D) ^ t) := Nat.mul_le_mul_left D hpow
      _ = 16 ^ k * (D * (7 * D) ^ t) := by ring
  have h := hscaled.trans_le hpow'
  exact Nat.lt_of_mul_lt_mul_left h

open Classical in
/-- A half-dense square relation on `2^(3n+10)` vertices per side has a set
of `2^n` left vertices every `n` of which have at least `2^n` common right
neighbours. -/
theorem half_dense_drc_cubic (n : ℕ) (hn : 0 < n)
    (R : Fin (2 ^ (3 * n + 10)) → Fin (2 ^ (3 * n + 10)) → Prop)
    (hdense : (2 ^ (3 * n + 10)) * (2 ^ (3 * n + 10)) ≤
      2 * ∑ x, ((univ.filter (R x) : Finset (Fin (2 ^ (3 * n + 10)))).card)) :
    ∃ U : Finset (Fin (2 ^ (3 * n + 10))), 2 ^ n ≤ U.card ∧
      ∀ S : Finset (Fin (2 ^ (3 * n + 10))), S ⊆ U → S.card ≤ n →
        2 ^ n ≤ (common R S).card := by
  classical
  let N := 2 ^ (3 * n + 10)
  let D := 2 ^ (3 * n + 6)
  let m := 2 ^ n
  let t := 3 * ((n + 1) / 2)
  have hN : N = 16 * D := by
    dsimp [N, D]
    have he : 3 * n + 10 = (3 * n + 6) + 4 := by omega
    rw [he, pow_add]
    norm_num
    ring
  have hD : 0 < D := Nat.two_pow_pos _
  have hhigh : D ≤ (univ.filter (fun x : Fin N =>
      7 * D ≤ (univ.filter (R x) : Finset (Fin N)).card)).card :=
    half_dense_high_seven N D hN hD R hdense
  have hpower : D * (7 * D) ^ t ≤ ∑ x : Fin N,
      ((univ.filter (R x) : Finset (Fin N)).card) ^ t :=
    high_seven_power_sum N D t R hhigh
  have hnum : m * N ^ t + N ^ n * m ^ t < D * (7 * D) ^ t := by
    simpa [N, D, m, t] using cubic_drc_numeric n
  have hnum' : m * Fintype.card (Fin N) ^ t + Fintype.card (Fin N) ^ n * m ^ t <
      ∑ x : Fin N, ((univ.filter (R x) : Finset (Fin N)).card) ^ t := by
    simpa using hnum.trans_le hpower
  have hnle : n ≤ m := (Nat.lt_pow_self (a := 2) (by decide)).le
  exact dependent_random_choice R m m n t hn hnle hnum'

set_option maxHeartbeats 2000000 in
open Classical in
/-- Every bipartite graph of order at most `2^n` and maximum degree at most `n`
occurs in one of the colours on `2^(3n+11)` vertices, for positive `n`. -/
theorem bipartite_graph_monochromatic_cubic {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n)
    (hbip : G.IsBipartite) (hcard : Fintype.card V ≤ 2 ^ n)
    (hdegree : ∀ v, G.degree v ≤ n) :
    ∀ C : SimpleGraph (Fin (2 ^ (3 * n + 11))), G.IsContained C ∨ G.IsContained Cᶜ := by
  classical
  let N := 2 ^ (3 * n + 10)
  have hN : N + N = 2 ^ (3 * n + 11) := by
    dsimp [N]
    have he : 3 * n + 11 = (3 * n + 10) + 1 := by omega
    have hp : 2 ^ (3 * n + 11) = 2 ^ (3 * n + 10) * 2 := by
      conv_lhs => rw [he, pow_succ]
    rw [hp]
    omega
  have hwitness : ∀ C : SimpleGraph (Fin (N + N)), G.IsContained C ∨ G.IsContained Cᶜ := by
    intro C
    let R : Fin N → Fin N → Prop := crossRel C
    rcases relation_or_complement_half_dense N R with hR | hR
    · obtain ⟨U, hU, hcommon⟩ := half_dense_drc_cubic n hn R hR
      left
      exact embed_bipartite_graph G C n (2 ^ n) U hbip hcard hdegree hU hcommon
    · have hR' : N * N ≤ 2 * ∑ x : Fin N,
          (univ.filter (crossRel Cᶜ x) : Finset (Fin N)).card := by
        rw [crossRel_compl]
        simpa only [R] using hR
      obtain ⟨U, hU, hcommon⟩ := half_dense_drc_cubic n hn (crossRel Cᶜ) hR'
      right
      exact embed_bipartite_graph G Cᶜ n (2 ^ n) U hbip hcard hdegree hU hcommon
  rw [← hN]
  exact hwitness

open Classical in
/-- The cubic-size monochromatic witness, including dimension zero. -/
theorem cube_ramsey_witness_cubic (n : ℕ) :
    ∀ C : SimpleGraph (Fin (2 ^ (3 * n + 11))),
      (hypercube n).IsContained C ∨ (hypercube n).IsContained Cᶜ := by
  classical
  by_cases hn : n = 0
  · subst n
    intro C
    left
    rw [cube_zero_eq_bot, bot_isContained_iff_card_le]
    simp
  · apply bipartite_graph_monochromatic_cubic (hypercube n) n (Nat.pos_of_ne_zero hn)
    · exact cube_bipartite n
    · simp
    · intro v
      rw [cube_degree n v]

/-- The unconditional cubic Ramsey-number bound for every cube. -/
theorem cube_ramsey_le_pow (n : ℕ) :
    diagonalGraphRamsey (hypercube n) ≤ 2 ^ (3 * n + 11) :=
  Nat.sInf_le (cube_ramsey_witness_cubic n)

/-- The cubic bound written in terms of the number of cube vertices. -/
theorem cube_ramsey_cubic (n : ℕ) :
    diagonalGraphRamsey (hypercube n) ≤ 2048 * (Fintype.card (Fin n → Bool)) ^ 3 := by
  have heq : 2 ^ (3 * n + 11) = 2048 * (2 ^ n) ^ 3 := by
    rw [show 3 * n + 11 = n * 3 + 11 by omega, pow_add, pow_mul]
    norm_num
    ring
  simpa [Fintype.card_fun, heq] using cube_ramsey_le_pow n

end
end Erdos181Cubic
