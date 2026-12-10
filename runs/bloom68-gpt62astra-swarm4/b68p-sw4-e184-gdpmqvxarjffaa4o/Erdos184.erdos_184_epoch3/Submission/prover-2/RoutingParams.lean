import Mathlib

/-!
# Integer budgets for the six-color reservoir construction

Here `n` is the order of the original graph, `p` the number of monochromatic paths,
and `k` the number of active clusters.  In particular, `2 * p`, not `2 * n`,
is the number of path-end incidences that need spokes.
-/

namespace Erdos184.Dense

/-- Absorb a fixed coefficient into any positive power of our scale. -/
private theorem coeff {q a r : ℕ} (hq : 10 ^ 8 ≤ q) (ha : a ≤ 10 ^ 8) (hr : 0 < r) :
    a ≤ q ^ r := (ha.trans hq).trans (Nat.le_pow hr)

/-- Budget for the `allocate_spokes` neighbor hypothesis, with end load six and
proxy cap `q^40`. The strict inequality covers even equality at either upper bound. -/
theorem routing_spoke_budget {q n p : ℕ} (hq : 10 ^ 8 ≤ q) (hn : n ≤ 2 * q ^ 100)
    (hp : p ≤ 2 * n) : 6 + (2 * p) / q ^ 40 < q ^ 88 := by
  have hdiv : 2 * p / q ^ 40 ≤ 8 * q ^ 60 := by
    apply Nat.div_le_of_le_mul
    calc
      2 * p ≤ 2 * (2 * (2 * q ^ 100)) := by gcongr; exact hp.trans (Nat.mul_le_mul_left _ hn)
      _ = q ^ 40 * (8 * q ^ 60) := by ring
  have h₆ : 6 ≤ q ^ 60 := coeff hq (by decide) (by decide)
  have h₁₀ : 10 ≤ q ^ 28 := coeff hq (by decide) (by decide)
  calc
    6 + 2 * p / q ^ 40 ≤ 9 * q ^ 60 := by omega
    _ < q ^ 28 * q ^ 60 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    _ = q ^ 88 := by ring

/-- Numeric common conclusion of the rich-pair and poor-pair cases: rich supplies
cover *all* `p ≤ 2n` path requests; in a poor pair the actual `r` requested edges
are bounded by the available different-index edges. `m=0` is allowed. -/
theorem routing_bridge_budget {n p m r a : ℕ} (hp : p ≤ 2 * n) (ha : m ≤ 8 * a)
    (h : 200 * n ≤ m ∨ 10 * r ≤ m) : min p r ≤ a := by
  rcases h with h | h
  · exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans (by omega)

/-- Endpoint load `q^40 + k q^30` fits the common router cap. The factor `c` allows
up to four copies of the oriented link-degree estimate when convenient. -/
theorem routing_terminal_budget {q k c : ℕ} (hq : 10 ^ 8 ≤ q) (hk : k ≤ 2 * q ^ 4)
    (hc : c ≤ 4) : q ^ 40 + c * k * q ^ 30 ≤ q ^ 42 := by
  have hpos : 0 < q := by omega
  have h₉ : 9 ≤ q ^ 2 := coeff hq (by decide) (by decide)
  have h₃₄ : q ^ 34 ≤ q ^ 40 := Nat.pow_le_pow_right hpos (by decide)
  calc
    q ^ 40 + c * k * q ^ 30 ≤ q ^ 40 + 4 * (2 * q ^ 4) * q ^ 30 := by gcongr
    _ = q ^ 40 + 8 * q ^ 34 := by ring
    _ ≤ 9 * q ^ 40 := by omega
    _ ≤ q ^ 2 * q ^ 40 := Nat.mul_le_mul_right _ h₉
    _ = q ^ 42 := by ring

/-- Even summing the incident-link estimates over *all* ordered cluster pairs is cheap.
This avoids a regrouping by `cl v` when converting ordered supplies to `Sym2` edges. -/
theorem routing_link_degree_budget {q k c : ℕ} (hq : 10 ^ 8 ≤ q) (hk : k ≤ 2 * q ^ 4)
    (hc : c ≤ 100) : c * k ^ 2 * q ^ 30 ≤ q ^ 40 := by
  have h₄₀₀ : 400 ≤ q ^ 2 := coeff hq (by decide) (by decide)
  calc
    c * k ^ 2 * q ^ 30 ≤ 100 * (2 * q ^ 4) ^ 2 * q ^ 30 := by gcongr
    _ = 400 * q ^ 38 := by ring
    _ ≤ q ^ 2 * q ^ 38 := Nat.mul_le_mul_right _ h₄₀₀
    _ = q ^ 40 := by ring

/-- The proxy cap plus the all-pairs link estimate fits `route_all` as well. -/
theorem routing_terminal_square_budget {q k c : ℕ} (hq : 10 ^ 8 ≤ q) (hk : k ≤ 2 * q ^ 4)
    (hc : c ≤ 100) : q ^ 40 + c * k ^ 2 * q ^ 30 ≤ q ^ 42 := by
  calc
    q ^ 40 + c * k ^ 2 * q ^ 30 ≤ q ^ 40 + q ^ 40 :=
      Nat.add_le_add_left (routing_link_degree_budget hq hk hc) _
    _ = 2 * q ^ 40 := by omega
    _ ≤ q ^ 2 * q ^ 40 := Nat.mul_le_mul_right _ (coeff hq (by decide) (by decide))
    _ = q ^ 42 := by ring

end Erdos184.Dense
