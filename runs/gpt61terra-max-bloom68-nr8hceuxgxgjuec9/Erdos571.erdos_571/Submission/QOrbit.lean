import Submission.UniversalOrbitArithmetic
import Submission.Orbit

/-!
# Arithmetic universality of the `Q` orbit

For positive natural `k`, `Q k x = 1 / (k + 1 - x)`.  We start from
any reciprocal `1/m` with `m ≥ 2`.  The list convention is the same as in
`UniversalOrbitArithmetic`: the first element is the outermost operation.

The proof below is purely arithmetic.  It constructs no graph and does not
assert a graph-theoretic transfer property or the Erdős 571 conjecture.  In
particular the closure principle at the end is conditional on the supplied
seed and transfer hypotheses.
-/

namespace E571QOrbit

/-- The rational map `Q_k(x) = 1/(k+1-x)`.  The theorems below use `k ≥ 1`. -/
abbrev Q (k : ℕ) (x : ℚ) : ℚ := E571UniversalOrbitArithmetic.step k x

/-- Evaluate an outermost-first list of `Q`-steps, starting at `1/m`. -/
abbrev eval (m : ℕ) (ks : List ℕ) : ℚ := E571UniversalOrbitArithmetic.eval m ks

/-- Membership in the finite orbit of the path seeds. -/
def Reachable (x : ℚ) : Prop :=
  ∃ m : ℕ, ∃ ks : List ℕ,
    2 ≤ m ∧ (∀ k ∈ ks, 1 ≤ k) ∧ eval m ks = x

/-- Algebraic inverse of `Q k`, away from `x = 0`. -/
def inverse (k : ℕ) (x : ℚ) : ℚ := ((k + 1 : ℕ) : ℚ) - 1 / x

/-- Applying `Q k` after the algebraic inverse recovers the input.  The
identity also holds at zero because division is totalized in `ℚ`. -/
theorem Q_inverse (k : ℕ) (x : ℚ) : Q k (inverse k x) = x := by
  simp [Q, E571UniversalOrbitArithmetic.step, inverse, Nat.cast_add, one_div]

/-- The inverse has reduced denominator equal to the absolute numerator of
`x`.  This identity does not depend on a choice of representation of `x`. -/
theorem inverse_den (k : ℕ) {x : ℚ} (hx : x ≠ 0) :
    (inverse k x).den = x.num.natAbs := by
  unfold inverse
  rw [one_div, Rat.natCast_sub_den, Rat.den_inv_of_ne_zero hx]

/-- Thus every inverse step on `(0,1)` strictly decreases the *reduced*
denominator.  This is the well-founded measure used below. -/
theorem inverse_den_lt (k : ℕ) {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    (inverse k x).den < x.den := by
  rw [inverse_den k (ne_of_gt hx0)]
  have h := E571Orbit.den_inv_lt_den hx0 hx1
  rwa [Rat.den_inv_of_ne_zero (ne_of_gt hx0)] at h

/-- In Euclidean coordinates `v = k*u+r`, the inverse of `u/v` is exactly
`(u-r)/u`.  The numerator subtraction is subtraction in `ℕ`. -/
theorem inverse_fraction {u v k r : ℕ}
    (hu : 0 < u) (hk : 1 ≤ k) (hru : r < u) (hv : v = k*u + r) :
    inverse k ((u : ℚ) / (v : ℚ)) = ((u-r : ℕ) : ℚ) / (u : ℚ) := by
  have hv0 : 0 < v := by nlinarith
  have huQ : (u : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hu)
  have hvQ : (v : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hv0)
  have hsubQ : ((u-r : ℕ) : ℚ) = (u : ℚ) - (r : ℚ) := Nat.cast_sub (le_of_lt hru)
  have hvQ' : (v : ℚ) = (k : ℚ) * (u : ℚ) + (r : ℚ) := by exact_mod_cast hv
  simp only [inverse, Nat.cast_add, Nat.cast_one, hsubQ, one_div, inv_div]
  field_simp
  nlinarith [hvQ']

/-- One nonterminal Euclidean step: the predecessor is in `(0,1)`, the
positive digit reconstructs `u/v`, and its reduced denominator is strictly
smaller.  No coprimality assumption on the displayed fraction is needed. -/
theorem euclidean_step {u v k r : ℕ}
    (hu : 0 < u) (hk : 1 ≤ k) (hr : 0 < r) (hru : r < u)
    (hv : v = k*u + r) :
    let y : ℚ := ((u-r : ℕ) : ℚ) / (u : ℚ)
    0 < y ∧ y < 1 ∧ Q k y = (u : ℚ) / (v : ℚ) ∧
      y.den < ((u : ℚ) / (v : ℚ)).den := by
  have huv : u < v := by nlinarith
  have huQ : (0 : ℚ) < u := by exact_mod_cast hu
  have hvQ : (0 : ℚ) < v := by exact_mod_cast (show 0 < v by omega)
  have hsubpos : (0 : ℚ) < ((u-r : ℕ) : ℚ) := by
    exact_mod_cast (show 0 < u-r by omega)
  have hsublt : (((u-r : ℕ) : ℚ)) < (u : ℚ) := by
    exact_mod_cast (show u-r < u by omega)
  have hx0 : (0 : ℚ) < (u : ℚ) / (v : ℚ) := div_pos huQ hvQ
  have hx1 : (u : ℚ) / (v : ℚ) < 1 := by
    apply (div_lt_one₀ hvQ).2
    exact_mod_cast huv
  have heq := inverse_fraction hu hk hru hv
  dsimp only
  refine ⟨div_pos hsubpos huQ, (div_lt_one₀ huQ).2 hsublt, ?_, ?_⟩
  · rw [← heq]
    exact Q_inverse k ((u : ℚ) / (v : ℚ))
  · rw [← heq]
    exact inverse_den_lt k hx0 hx1

/-- If `u/v` is reduced, the preceding inverse has denominator *exactly*
`u`, not just a smaller denominator. -/
theorem euclidean_predecessor_den {u v k r : ℕ}
    (hu : 0 < u) (hk : 1 ≤ k) (hru : r < u) (hv : v = k*u + r)
    (hcop : Nat.Coprime u v) :
    (((u-r : ℕ) : ℚ) / (u : ℚ)).den = u := by
  have hv0 : 0 < v := by nlinarith
  have hvz : (0 : ℤ) < (v : ℤ) := by exact_mod_cast hv0
  have hc : Nat.Coprime (u : ℤ).natAbs (v : ℤ).natAbs := by simpa using hcop
  have hnum : (((u : ℚ) / (v : ℚ)).num).natAbs = u := by
    have hn : ((u : ℚ) / (v : ℚ)).num = (u : ℤ) := by
      simpa using (Rat.num_div_eq_of_coprime hvz hc)
    simpa using congrArg Int.natAbs hn
  have hx0 : (0 : ℚ) < (u : ℚ) / (v : ℚ) := by positivity
  rw [← inverse_fraction hu hk hru hv, inverse_den k (ne_of_gt hx0)]
  exact hnum

/-- Every rational in the open unit interval is reached by finitely many
positive `Q`-steps from some reciprocal seed `1/m`, `m ≥ 2`.  The proof is
strong induction on `x.den`, the reduced denominator. -/
theorem all_rationals_in_unit_interval :
    ∀ x : ℚ, 0 < x → x < 1 → Reachable x := by
  have main (n : ℕ) : ∀ x : ℚ, x.den = n → 0 < x → x < 1 → Reachable x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hden hx0 hx1
      let u : ℕ := x.num.natAbs
      let v : ℕ := x.den
      have hnum : 0 < x.num := Rat.num_pos.mpr hx0
      have hnumcast : (u : ℤ) = x.num := Int.natAbs_of_nonneg hnum.le
      have hu : 0 < u := Int.natAbs_pos.mpr (ne_of_gt hnum)
      have huv : u < v := by
        have h := E571Orbit.den_inv_lt_den hx0 hx1
        rw [Rat.den_inv_of_ne_zero (ne_of_gt hx0)] at h
        exact h
      have hfrac : (u : ℚ) / (v : ℚ) = x := by
        have hnumQ : (u : ℚ) = (x.num : ℚ) := by exact_mod_cast hnumcast
        rw [hnumQ]
        exact Rat.num_div_den x
      have hcop : Nat.Coprime u v := x.reduced
      have hrem : v % u < u := Nat.mod_lt v hu
      have hquot : 1 ≤ v / u := Nat.div_pos (by omega) hu
      have hdiv : v = (v / u) * u + v % u := by
        have h := Nat.mod_add_div v u
        nlinarith
      by_cases hz : v % u = 0
      · have huone : u = 1 := hcop.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero hz)
        have hm : 2 ≤ v := by omega
        refine ⟨v, [], hm, by simp, ?_⟩
        simpa [eval, E571UniversalOrbitArithmetic.eval, huone] using hfrac
      · have hr : 0 < v % u := Nat.pos_of_ne_zero hz
        let y : ℚ := ((u - v % u : ℕ) : ℚ) / (u : ℚ)
        have hy := euclidean_step hu hquot hr hrem hdiv
        change 0 < y ∧ y < 1 ∧ Q (v/u) y = (u : ℚ) / (v : ℚ) ∧
          y.den < ((u : ℚ) / (v : ℚ)).den at hy
        have hsmall : y.den < n := by simpa only [hfrac, hden] using hy.2.2.2
        obtain ⟨m, ks, hm, hks, heval⟩ := ih y.den hsmall y rfl hy.1 hy.2.1
        refine ⟨m, (v/u) :: ks, hm, ?_, ?_⟩
        · intro k hk
          simp only [List.mem_cons] at hk
          rcases hk with rfl | hk
          · exact hquot
          · exact hks k hk
        · change Q (v/u) (eval m ks) = x
          rw [heval, hy.2.2.1, hfrac]
  intro x hx0 hx1
  exact main x.den x rfl hx0 hx1

/-- Positive `Q`-steps preserve the open unit interval. -/
theorem Q_bounds (k : ℕ) (hk : 1 ≤ k) {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < Q k x ∧ Q k x < 1 :=
  E571UniversalOrbitArithmetic.step_bounds k hk hx0 hx1

/-- The list representation stays in the open unit interval. -/
theorem eval_bounds (m : ℕ) (hm : 2 ≤ m) (ks : List ℕ)
    (hks : ∀ k ∈ ks, 1 ≤ k) : 0 < eval m ks ∧ eval m ks < 1 :=
  E571UniversalOrbitArithmetic.eval_bounds m hm ks hks

/-- The finite reciprocal-seed orbit is exactly the rationals in `(0,1)`. -/
theorem reachable_iff (x : ℚ) : Reachable x ↔ 0 < x ∧ x < 1 := by
  constructor
  · rintro ⟨m, ks, hm, hks, heval⟩
    simpa only [heval] using eval_bounds m hm ks hks
  · rintro ⟨hx0, hx1⟩
    exact all_rationals_in_unit_interval x hx0 hx1

/-- Conditional-use form: any property holding at all reciprocal seeds and
preserved by every positive `Q`-step holds for all rationals in `(0,1)`.
The seed and preservation hypotheses are not asserted by this module. -/
theorem universal_of_seed_and_transfers (P : ℚ → Prop)
    (seed : ∀ m : ℕ, 2 ≤ m → P (1 / (m : ℚ)))
    (transfer : ∀ (k : ℕ) (x : ℚ), 1 ≤ k → 0 < x → x < 1 →
      P x → P (Q k x)) :
    ∀ x : ℚ, 0 < x → x < 1 → P x := by
  have hseq (m : ℕ) (hm : 2 ≤ m) :
      ∀ ks : List ℕ, (∀ k ∈ ks, 1 ≤ k) → P (eval m ks) := by
    intro ks
    induction ks with
    | nil =>
      intro _
      simpa [eval, E571UniversalOrbitArithmetic.eval] using seed m hm
    | cons k ks ih =>
      intro hks
      have hk : 1 ≤ k := hks k (by simp)
      have htail : ∀ i ∈ ks, 1 ≤ i := by
        intro i hi
        exact hks i (by simp [hi])
      obtain ⟨h0, h1⟩ := eval_bounds m hm ks htail
      change P (Q k (eval m ks))
      exact transfer k (eval m ks) hk h0 h1 (ih htail)
  intro x hx0 hx1
  obtain ⟨m, ks, hm, hks, heval⟩ := all_rationals_in_unit_interval x hx0 hx1
  rw [← heval]
  exact hseq m hm ks hks

/-- A seed and two strictly positive steps, evaluated outermost first. -/
example : eval 2 [2, 1] = (3 : ℚ) / 7 := by
  norm_num [eval, E571UniversalOrbitArithmetic.eval, Q, E571UniversalOrbitArithmetic.step]

end E571QOrbit

#print axioms E571QOrbit.Q_inverse
#print axioms E571QOrbit.inverse_den
#print axioms E571QOrbit.inverse_den_lt
#print axioms E571QOrbit.inverse_fraction
#print axioms E571QOrbit.euclidean_step
#print axioms E571QOrbit.euclidean_predecessor_den
#print axioms E571QOrbit.all_rationals_in_unit_interval
#print axioms E571QOrbit.reachable_iff
#print axioms E571QOrbit.universal_of_seed_and_transfers
