import Mathlib

/-!
# Arithmetic of the two-apex subdivision orbit

This is an arithmetic-only result. It does not construct a graph, prove
balance, or assert any extremal upper bound. Lists are written from the
outermost operation to the innermost operation.
-/

namespace E571UniversalOrbitArithmetic

/-- The surplus transformation associated with an integer subdivision length. -/
def step (k : ℕ) (x : ℚ) : ℚ := 1 / ((k : ℚ) + 1 - x)

/-- An orbit starting from the reciprocal seed `1/m`. -/
def eval (m : ℕ) : List ℕ → ℚ
  | [] => 1 / (m : ℚ)
  | k :: ks => step k (eval m ks)

/-- Formal iteration of the claimed numerical nonroot/edge counts. -/
def counts (m : ℕ) : List ℕ → ℕ × ℕ
  | [] => (m-1, m)
  | k :: ks =>
      let ab := counts m ks
      (ab.1 + (k-1)*ab.2, ab.1 + k*ab.2)

/-- A positive step maps the open unit interval into itself. -/
theorem step_bounds (k : ℕ) (hk : 1 ≤ k) {x : ℚ} (hx : 0 < x) (hx1 : x < 1) :
    0 < step k x ∧ step k x < 1 := by
  have hkq : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have hd : (1 : ℚ) < (k : ℚ) + 1 - x := by linarith
  unfold step
  constructor
  · exact div_pos (by norm_num) (by linarith)
  · exact (div_lt_one₀ (by linarith)).2 hd

/-- The seed-and-operation lists never leave the open unit interval. -/
theorem eval_bounds (m : ℕ) (hm : 2 ≤ m) (ks : List ℕ)
    (hks : ∀ k ∈ ks, 1 ≤ k) : 0 < eval m ks ∧ eval m ks < 1 := by
  induction ks with
  | nil =>
    have hm' : (1 : ℚ) < m := by exact_mod_cast (show 1 < m by omega)
    simp only [eval]
    constructor
    · exact div_pos (by norm_num) (by linarith)
    · exact (div_lt_one₀ (by linarith)).2 hm'
  | cons k ks ih =>
    have hk : 1 ≤ k := hks k (by simp)
    have hks' : ∀ k ∈ ks, 1 ≤ k := by
      intro a ha
      exact hks a (by simp [ha])
    obtain ⟨h0, h1⟩ := ih hks'
    exact step_bounds k hk h0 h1

/-- For `k ≥ 1` the new edge count exceeds the new nonroot count by
exactly the old number of edges. -/
theorem after_count_gap (a b k : ℕ) (hk : 1 ≤ k) :
    a + k*b = (a + (k-1)*b) + b := by
  have hk' : k-1+1 = k := Nat.sub_add_cancel hk
  nlinarith

/-- The graph-count formulas induce exactly `step` on the surplus. This is
only a numerical identity: it does not count edges in any particular graph. -/
theorem surplus_step (a b k : ℕ) (ha : 0 < a) (hab : a < b) (hk : 1 ≤ k) :
    (1 : ℚ) - ((a+(k-1)*b : ℕ) : ℚ) / ((a+k*b : ℕ) : ℚ) =
      step k (1 - (a : ℚ)/b) := by
  have hb : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hd : (0 : ℚ) < (a : ℚ) + (k : ℚ) * b := by positivity
  have hbc : (b : ℚ) ≠ 0 := ne_of_gt hb
  have hdc : (a : ℚ) + (k : ℚ) * b ≠ 0 := ne_of_gt hd
  have hkm : ((k-1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub hk
  simp only [Nat.cast_add, Nat.cast_mul, hkm, step]
  have hexp : (k : ℚ) + 1 - (1 - (a : ℚ)/b) = ((a : ℚ) + k*b)/b := by
    field_simp
    ring
  rw [hexp]
  field_simp
  ring

/-- Valid seed counts remain positive and below their edge counts. -/
theorem counts_bounds (m : ℕ) (hm : 2 ≤ m) (ks : List ℕ)
    (hks : ∀ k ∈ ks, 1 ≤ k) : 0 < (counts m ks).1 ∧ (counts m ks).1 < (counts m ks).2 := by
  induction ks with
  | nil => simp only [counts]; omega
  | cons k ks ih =>
    have hk : 1 ≤ k := hks k (by simp)
    have hks' : ∀ i ∈ ks, 1 ≤ i := by
      intro i hi
      exact hks i (by simp [hi])
    obtain ⟨ha, hab⟩ := ih hks'
    have hb : 0 < (counts m ks).2 := by omega
    have hgap := after_count_gap (counts m ks).1 (counts m ks).2 k hk
    simp only [counts]
    constructor <;> omega

/-- The arithmetic count iteration and the rational orbit agree exactly. -/
theorem counts_eval (m : ℕ) (hm : 2 ≤ m) (ks : List ℕ)
    (hks : ∀ k ∈ ks, 1 ≤ k) :
    eval m ks = 1 - ((counts m ks).1 : ℚ) / ((counts m ks).2 : ℚ) := by
  induction ks with
  | nil =>
    simp only [eval, counts]
    have hmne : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    rw [Nat.cast_sub (show 1 ≤ m by omega)]
    field_simp
    ring
  | cons k ks ih =>
    have hk : 1 ≤ k := hks k (by simp)
    have hks' : ∀ i ∈ ks, 1 ≤ i := by
      intro i hi
      exact hks i (by simp [hi])
    obtain ⟨ha, hab⟩ := counts_bounds m hm ks hks'
    have hident := surplus_step (counts m ks).1 (counts m ks).2 k ha hab hk
    simp only [eval, counts]
    rw [ih hks']
    exact hident.symm

/-- Reduced `u/v` is attained with exact numerical counts `(v-u,v)`.
These are abstract numbers until the graph construction has been formalized. -/
theorem reduced_fraction_exact_counts : ∀ u v : ℕ, 0 < u → u < v → u.Coprime v →
    ∃ m : ℕ, ∃ ks : List ℕ,
      2 ≤ m ∧ (∀ k ∈ ks, 1 ≤ k) ∧ counts m ks = (v-u,v) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro v hu huv hcop
    have hdiv : v % u + u * (v / u) = v := Nat.mod_add_div v u
    have hrem : v % u < u := Nat.mod_lt _ hu
    have hquot : 1 ≤ v / u := Nat.div_pos (by omega) hu
    by_cases hz : v % u = 0
    · have huone : u = 1 := hcop.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero hz)
      subst u
      exact ⟨v, [], by omega, by simp, rfl⟩
    · have hr : 0 < v % u := Nat.pos_of_ne_zero hz
      have hu' : 0 < u - v % u := by omega
      have hlt : u - v % u < u := by omega
      have hrcop : (v%u).Coprime u := by
        change (v%u).gcd u = 1
        rw [← Nat.gcd_rec u v]
        exact hcop
      have hnext : (u-v%u).Coprime u :=
        (Nat.coprime_self_sub_left (le_of_lt hrem)).mpr hrcop
      obtain ⟨m, ks, hm, hks, hcounts⟩ := ih (u-v%u) hlt u hu' (by omega) hnext
      refine ⟨m, (v/u)::ks, hm, ?_, ?_⟩
      · intro i hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact hquot
        · exact hks i hi
      · have hcancel : u - (u-v%u) = v%u := by omega
        have hprod : (v/u-1)*u + u = (v/u)*u := by
          calc
            _ = ((v/u-1)+1)*u := by ring
            _ = (v/u)*u := by rw [Nat.sub_add_cancel hquot]
        have hden : v%u + (v/u)*u = v := by nlinarith [hdiv]
        have hnum : v%u + (v/u-1)*u = v-u := by omega
        simp only [counts, hcounts, hcancel]
        exact Prod.ext hnum hden

/-- Euclidean inversion, including the boundary case where `u` divides `v`.
No coprimality assumption is needed; the numerator is the termination measure. -/
theorem nat_fraction_in_orbit : ∀ u v : ℕ, 0 < u → u < v →
    ∃ m : ℕ, ∃ ks : List ℕ,
      2 ≤ m ∧ (∀ k ∈ ks, 1 ≤ k) ∧ eval m ks = (u : ℚ) / (v : ℚ) := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro v hu huv
    have hdiv : v % u + u * (v / u) = v := Nat.mod_add_div v u
    have hrem : v % u < u := Nat.mod_lt _ hu
    have hquot : 1 ≤ v / u := Nat.div_pos (by omega) hu
    by_cases hz : v % u = 0
    · have heq : u * (v / u) = v := by omega
      have hm : 2 ≤ v / u := by nlinarith
      refine ⟨v/u, [], hm, by simp, ?_⟩
      simp only [eval]
      have heqQ : (v : ℚ) = (u : ℚ) * ((v/u : ℕ) : ℚ) := by exact_mod_cast heq.symm
      have huQ : (u : ℚ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
      have hqQ : ((v/u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show v/u ≠ 0 by omega)
      rw [heqQ]
      field_simp
    · have hr : 0 < v % u := Nat.pos_of_ne_zero hz
      have hu' : 0 < u - v % u := by omega
      have hlt : u - v % u < u := by omega
      obtain ⟨m, ks, hm, hks, heval⟩ := ih (u - v % u) hlt u hu' (by omega)
      refine ⟨m, (v/u) :: ks, hm, ?_, ?_⟩
      · intro k hk
        simp only [List.mem_cons] at hk
        rcases hk with rfl | hk
        · exact hquot
        · exact hks k hk
      · simp only [eval, heval, step]
        have huQ : (u : ℚ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
        have hvQ : (v : ℚ) ≠ 0 := by exact_mod_cast (show v ≠ 0 by omega)
        have hsubQ : ((u - v%u : ℕ) : ℚ) = (u : ℚ) - ((v%u : ℕ) : ℚ) := by
          exact Nat.cast_sub (le_of_lt hrem)
        have hdivQ : ((v%u : ℕ) : ℚ) + (u : ℚ) * ((v/u : ℕ) : ℚ) = v := by
          exact_mod_cast hdiv
        have hdenQ : ((v/u : ℕ) : ℚ) + 1 -
            ((u : ℚ) - ((v%u : ℕ) : ℚ))/(u : ℚ) = (v : ℚ) / u := by
          field_simp
          nlinarith
        rw [hsubQ, hdenQ]
        field_simp

/-- Every rational in `(0,1)` lies in the reciprocal-seed orbit. -/
theorem rational_in_orbit (x : ℚ) (hx : 0 < x) (hx1 : x < 1) :
    ∃ m : ℕ, ∃ ks : List ℕ,
      2 ≤ m ∧ (∀ k ∈ ks, 1 ≤ k) ∧ eval m ks = x := by
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  let u : ℕ := x.num.natAbs
  let v : ℕ := x.den
  have hnumcast : (u : ℤ) = x.num := Int.natAbs_of_nonneg hnum.le
  have hu : 0 < u := by
    have h : (0 : ℤ) < u := by rw [hnumcast]; exact hnum
    exact_mod_cast h
  have hvq : (0 : ℚ) < v := by exact_mod_cast x.den_pos
  have hnumQ : (u : ℚ) = (x.num : ℚ) := by exact_mod_cast hnumcast
  have hfrac : (u : ℚ) / v = x := by rw [hnumQ]; exact Rat.num_div_den x
  have huvQ : (u : ℚ) < v := (div_lt_one₀ hvq).mp (hfrac ▸ hx1)
  have huv : u < v := by exact_mod_cast huvQ
  obtain ⟨m, ks, hm, hks, heval⟩ := nat_fraction_in_orbit u v hu huv
  exact ⟨m, ks, hm, hks, heval.trans hfrac⟩

/-- Every rational in `(0,1)` has an orbit with exactly its reduced
numerator/denominator counts, not merely a proportional pair. -/
theorem rational_exact_counts (x : ℚ) (hx : 0 < x) (hx1 : x < 1) :
    ∃ m : ℕ, ∃ ks : List ℕ, 2 ≤ m ∧ (∀ k ∈ ks, 1 ≤ k) ∧
      counts m ks = (x.den - x.num.natAbs, x.den) ∧ eval m ks = x := by
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  let u : ℕ := x.num.natAbs
  let v : ℕ := x.den
  have hnumcast : (u : ℤ) = x.num := Int.natAbs_of_nonneg hnum.le
  have hu : 0 < u := by
    have h : (0 : ℤ) < u := by rw [hnumcast]; exact hnum
    exact_mod_cast h
  have hvq : (0 : ℚ) < v := by exact_mod_cast x.den_pos
  have hnumQ : (u : ℚ) = (x.num : ℚ) := by exact_mod_cast hnumcast
  have hfrac : (u : ℚ) / v = x := by rw [hnumQ]; exact Rat.num_div_den x
  have huvQ : (u : ℚ) < v := (div_lt_one₀ hvq).mp (hfrac ▸ hx1)
  have huv : u < v := by exact_mod_cast huvQ
  have hcop : u.Coprime v := x.reduced
  obtain ⟨m, ks, hm, hks, hcounts⟩ := reduced_fraction_exact_counts u v hu huv hcop
  have heval := counts_eval m hm ks hks
  rw [hcounts] at heval
  have hsub : ((v-u : ℕ) : ℚ) = (v : ℚ) - u := Nat.cast_sub (le_of_lt huv)
  have hvne : (v : ℚ) ≠ 0 := ne_of_gt hvq
  have hid : (1 : ℚ) - ((v-u : ℕ) : ℚ)/(v : ℚ) = (u : ℚ)/v := by
    rw [hsub]
    field_simp
    ring
  refine ⟨m, ks, hm, hks, ?_, ?_⟩
  · simpa only [u, v] using hcounts
  · exact heval.trans (hid.trans hfrac)

/-- The explicit manuscript example, with the outermost operation first. -/
example : eval 3 [2, 3] = (11 : ℚ)/30 := by norm_num [eval, step]

example : counts 3 [2, 3] = (19, 30) := by decide

/-- A digit outside the cutoff-five orbit. -/
example : eval 8 [6] = (8 : ℚ)/55 := by norm_num [eval, step]

example : counts 8 [6] = (47, 55) := by decide

end E571UniversalOrbitArithmetic

#print axioms E571UniversalOrbitArithmetic.step_bounds
#print axioms E571UniversalOrbitArithmetic.eval_bounds
#print axioms E571UniversalOrbitArithmetic.after_count_gap
#print axioms E571UniversalOrbitArithmetic.surplus_step
#print axioms E571UniversalOrbitArithmetic.counts_bounds
#print axioms E571UniversalOrbitArithmetic.counts_eval
#print axioms E571UniversalOrbitArithmetic.reduced_fraction_exact_counts
#print axioms E571UniversalOrbitArithmetic.nat_fraction_in_orbit
#print axioms E571UniversalOrbitArithmetic.rational_in_orbit
#print axioms E571UniversalOrbitArithmetic.rational_exact_counts
