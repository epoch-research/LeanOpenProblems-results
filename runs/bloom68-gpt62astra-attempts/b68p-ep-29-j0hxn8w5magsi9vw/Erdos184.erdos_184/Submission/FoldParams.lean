import Submission.Select

/-!
# Integer budgets for the dense fold

The numerical hypotheses are `EG184.FoldParams.Inputs`; `DenseSelection.foldParams`
supplies them from a selector. All parameters below are computed in `ℕ`.
In particular `t` and `m` agree definitionally with the thresholds in `FoldBuild`.
-/

namespace EG184
namespace FoldParams

/-- Threshold for the cycles stripped from the boundary. -/
def t (n R : ℕ) := n / R^16 + 1

/-- Number of global slots. -/
def m (n R : ℕ) := n / R^8 + 1

/-- Maximum number of shared vertices in the piece split. -/
def zmax (n R : ℕ) := 8 * n * t n R / m n R

/-- Inner cut scale before deletions, and common scale for the two oracles. -/
def u (n R : ℕ) := n / (16 * R^2)
def v (n R : ℕ) := u n R / 2

/-- Length, interior cap, ban budget and deleted-degree budget for **each** job. -/
def h (R : ℕ) := 1000 * R^2
def b (n R : ℕ) := u n R / 1024
def F (n R : ℕ) := v n R / 4
def Δ (n R : ℕ) := v n R / 4

/-- Uniform endpoint allowance; in particular we do not assume `zmax ≤ m`. -/
def load (n R : ℕ) := max (4 * zmax n R + 100) (4 * m n R + 100)

/-- Degree spent by one job, not by the union of the two used graphs. -/
def d (n R : ℕ) := 2 * b n R + load n R

/-- Exact denominators: successive floor divisions do not require an extra rounding term. -/
theorem v_eq_div (n R : ℕ) : v n R = n / (32 * R^2) := by
  rw [v, u, Nat.div_div_eq_div_mul]; congr 1; ring

theorem b_eq_div (n R : ℕ) : b n R = n / (16384 * R^2) := by
  rw [b, u, Nat.div_div_eq_div_mul]; congr 1; ring

theorem cap_le_F (n R : ℕ) : b n R ≤ F n R := by dsimp [b, F, v]; omega

theorem shared_load (n R : ℕ) : 4 * zmax n R + 100 ≤ load n R := le_max_left ..

theorem slot_load (n R : ℕ) : 4 * m n R + 100 ≤ load n R := le_max_right ..

/-- The load hypothesis of the exceptional job, for its actual shore size. -/
theorem exceptional_load {n R x : ℕ} (hx : x ≤ zmax n R) : x ≤ load n R := by
  have := shared_load n R
  omega

/-- Compare the degree returned by `lift_packs` with the common per-job charge. -/
theorem ordinary_degree_le_d (n R : ℕ) : 2 * b n R + m n R ≤ d n R := by
  have := slot_load n R
  dsimp [d]; omega

/-- Exactly the numerical selector hypotheses. Containment `a ≤ P` is only
needed to transfer a *lower* cutoff to `P`, not for the leftover estimate. -/
structure Inputs (n R a P : ℕ) : Prop where
  large : 2^64 ≤ selectorEll n
  scale_min : (selectorEll n)^64 ≤ R
  scale_budget : R^10000 ≤ n
  size : n ≤ a * (selectorEll n)^32
  growth : P ≤ selectorK * a
  le_order : a ≤ n

namespace Inputs
variable {n R a P : ℕ} (s : Inputs n R a P)
include s

theorem ell_le_R : selectorEll n ≤ R := (Nat.le_pow (by decide)).trans s.scale_min

theorem large_R : 2^64 ≤ R := s.large.trans s.ell_le_R

private theorem R_pos : 0 < R := (by decide : 0 < 2^64).trans_le s.large_R

set_option exponentiation.threshold 10000 in
private theorem pow_le_n {i : ℕ} (hi : i ≤ 10000) : R^i ≤ n :=
  (Nat.pow_le_pow_right s.R_pos hi).trans s.scale_budget

private theorem n_pos : 0 < n := s.R_pos.trans_le ((Nat.le_pow (by decide)).trans s.scale_budget)

private theorem order_le_a_mul : n ≤ a * R := s.size.trans (Nat.mul_le_mul_left _
  ((Nat.pow_le_pow_right (Nat.succ_pos n.log2) (by decide : 32 ≤ 64)).trans s.scale_min))

/-- A polynomial lower bound on the inner order (no logarithm inversion). -/
theorem pow_le_a : R^1000 ≤ a := Nat.le_of_mul_le_mul_right (c := R) (calc
  R^1000 * R = R^1001 := (pow_succ ..).symm
  _ ≤ n := s.pow_le_n (by decide)
  _ ≤ a * R := s.order_le_a_mul) s.R_pos

theorem R_le_a : R ≤ a := (Nat.le_pow (by decide)).trans s.pow_le_a

private theorem two_le_div16 : 2 ≤ n / R^16 := (Nat.le_div_iff_mul_le (Nat.pow_pos s.R_pos)).mpr (calc
  2 * R^16 ≤ R * R^16 := Nat.mul_le_mul_right _ ((by decide : 2 ≤ 2^64).trans s.large_R)
  _ = R^17 := (pow_succ' ..).symm
  _ ≤ n := s.pow_le_n (by decide))

private theorem one_le_div8 : 1 ≤ n / R^8 := Nat.div_pos (s.pow_le_n (by decide)) (Nat.pow_pos s.R_pos)

private theorem div16_mul_le_div8 : n / R^16 * R^8 ≤ n / R^8 := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos s.R_pos)).mpr
  rw [Nat.mul_assoc, ← pow_add]
  exact Nat.div_mul_le_self ..

/-- Three scale tests needed by the boundary piece split. -/
theorem scales : 3 ≤ t n R ∧ 8 * t n R ≤ m n R ∧ m n R ≤ n := by
  have ht := s.two_le_div16
  have hR : 16 ≤ R^8 := ((by decide : 16 ≤ 2^64).trans s.large_R).trans (Nat.le_pow (by decide))
  refine ⟨by dsimp [t]; omega, ?_, Nat.div_lt_self s.n_pos (by omega)⟩
  calc
    8 * t n R ≤ n / R^16 * 16 := by dsimp [t]; omega
    _ ≤ n / R^16 * R^8 := Nat.mul_le_mul_left _ hR
    _ ≤ m n R := s.div16_mul_le_div8.trans (Nat.le_succ _)

theorem slots_le : m n R ≤ 2 * (n / R^8) := by
  have := s.one_le_div8
  dsimp [m]; omega

/-- The `+1` in `m` gives `n ≤ R^8*m`, including for nonmultiples of `R^8`. -/
theorem shared_le : zmax n R ≤ 16 * (n / R^8) := by
  have hm : n ≤ R^8 * m n R := (Nat.lt_mul_div_succ n (Nat.pow_pos s.R_pos)).le
  have ht : t n R ≤ 2 * (n / R^16) := by have := s.two_le_div16; dsimp [t]; omega
  calc
    zmax n R ≤ 8 * t n R * R^8 := Nat.div_le_of_le_mul (calc
      8 * n * t n R ≤ 8 * (R^8 * m n R) * t n R := by gcongr
      _ = m n R * (8 * t n R * R^8) := by ac_rfl)
    _ ≤ 8 * (2 * (n / R^16)) * R^8 := by gcongr
    _ = 16 * (n / R^16 * R^8) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ s.div16_mul_le_div8

/-- Twice the duplicated/slot allowance fits in the removed host. -/
theorem room : 2 * (zmax n R + m n R) ≤ a := by
  have hR : 36 ≤ R^7 := ((by decide : 36 ≤ 2^64).trans s.large_R).trans (Nat.le_pow (by decide))
  have hq : 36 * (n / R^8) ≤ a := Nat.le_of_mul_le_mul_right (c := R) (calc
    36 * (n / R^8) * R = n / R^8 * (36 * R) := by ring
    _ ≤ n / R^8 * (R^7 * R) := by gcongr
    _ = n / R^8 * R^8 := by rw [← pow_succ]
    _ ≤ n := Nat.div_mul_le_self ..
    _ ≤ a * R := s.order_le_a_mul) s.R_pos
  have := s.slots_le
  have := s.shared_le
  omega

/-- Cleared version of the child-order bound, retaining the half vertex at odd `a`. -/
theorem child_room {z D : ℕ} (hz : z ≤ zmax n R) (hD : a - z ≤ D) :
    2 * (n - D + m n R) + a ≤ 2 * n := by
  have := s.room
  have := s.le_order
  omega

theorem child_order {z D : ℕ} (hz : z ≤ zmax n R) (hD : a - z ≤ D) :
    n - D + m n R ≤ n - a / 2 := by
  have := s.child_room hz hD
  omega

theorem child_lt {z D : ℕ} (hz : z ≤ zmax n R) (hD : a - z ≤ D) : n - D + m n R < n := by
  have := s.child_room hz hD
  have := s.R_pos.trans_le s.R_le_a
  omega

/-- Cancel one factor of the ambient order in the charge, *after* clearing the
boundary divisor. This direction uses `n ≤ R^16*t`, not its reverse. -/
theorem cycles_le_div {c : ℕ} (hc : c * t n R ≤ n^2 / R^32) : c ≤ n / R^16 := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos s.R_pos)).mpr
  apply Nat.le_of_mul_le_mul_right (c := n) _ s.n_pos
  calc
    c * R^16 * n ≤ c * R^16 * (R^16 * t n R) :=
      Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ n (Nat.pow_pos s.R_pos)).le
    _ = c * t n R * R^32 := by ring
    _ ≤ n^2 := Nat.mul_le_of_le_div _ _ _ hc
    _ = n * n := pow_two _

theorem cycles_le {c : ℕ} (hc : c * t n R ≤ n^2 / R^32) : c ≤ a :=
  (s.cycles_le_div hc).trans (Nat.div_le_of_le_mul (s.order_le_a_mul.trans (calc
    a * R ≤ a * R^16 := Nat.mul_le_mul_left _ (Nat.le_pow (by decide))
    _ = R^16 * a := Nat.mul_comm ..)))

/-! ### Common routing scale and two sequential jobs -/

private theorem cap_denom_le : 16384 * R^2 ≤ n := calc
  _ ≤ R * R^2 := Nat.mul_le_mul_right _ ((by decide : 16384 ≤ 2^64).trans s.large_R)
  _ = R^3 := (pow_succ' ..).symm
  _ ≤ n := s.pow_le_n (by decide)

private theorem scale_denom_le : 32 * R^2 ≤ n :=
  (Nat.mul_le_mul_right _ (by decide : 32 ≤ 16384)).trans s.cap_denom_le

theorem b_pos : 0 < b n R := by
  rw [b_eq_div]; exact Nat.div_pos s.cap_denom_le (Nat.mul_pos (by decide) (Nat.pow_pos s.R_pos))

theorem v_pos : 0 < v n R := by
  rw [v_eq_div]; exact Nat.div_pos s.scale_denom_le (Nat.mul_pos (by decide) (Nat.pow_pos s.R_pos))

/-- Uniform shortest-path length, with the exact floor used by the oracle. -/
theorem length : 6 * n / v n R ≤ h R := by
  have hb := le_twice_div_mul (Nat.mul_pos (by decide) (Nat.pow_pos s.R_pos)) s.scale_denom_le
  rw [← v_eq_div] at hb
  exact Nat.div_le_of_le_mul (calc
    6 * n ≤ 6 * (2 * v n R * (32 * R^2)) := Nat.mul_le_mul_left _ hb
    _ = v n R * (384 * R^2) := by ring
    _ ≤ v n R * h R := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 384 ≤ 1000)))

theorem length_of_le {D : ℕ} (hD : D ≤ n) : 6 * D / v n R ≤ h R :=
  (Nat.div_le_div_right (Nat.mul_le_mul_left 6 hD)).trans s.length

private theorem order_le_cap_mul : n ≤ (32768 * R^2) * b n R := by
  have hb := le_twice_div_mul (Nat.mul_pos (by decide) (Nat.pow_pos s.R_pos)) s.cap_denom_le
  rw [← b_eq_div] at hb
  exact hb.trans_eq (by ring)

private theorem load_le_200 : load n R ≤ 200 * (n / R^8) := by
  have := s.one_le_div8
  have := s.shared_le
  have := s.slots_le
  exact max_le (by omega) (by omega)

private theorem div8_mul_le_cap : n / R^8 * R^5 ≤ b n R := by
  rw [b_eq_div]
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.pow_pos s.R_pos))).mpr
  calc
    n / R^8 * R^5 * (16384 * R^2) = n / R^8 * (16384 * R^7) := by ring
    _ ≤ n / R^8 * (R * R^7) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ ((by decide : 16384 ≤ 2^64).trans s.large_R))
    _ = n / R^8 * R^8 := by rw [← pow_succ']
    _ ≤ n := Nat.div_mul_le_self ..

/-- The entire ban envelope even fits in the interior cap. The potentially
largest term is the number of saturated vertices: use `n ≤ 32768*R²*b`
*before* dividing by `b`. The remaining factors cost at most `6.6·10⁹ R⁴`
per unit of `⌊n/R⁸⌋`, less than `R⁵` at the selector scale. -/
theorem common_bans_le_cap : load n R + load n R * (h R + 2) +
    (n * load n R) * h R / b n R ≤ b n R := by
  have hs : (n * load n R) * h R / b n R ≤ 32768 * R^2 * load n R * h R :=
    Nat.div_le_of_le_mul (calc
      n * load n R * h R ≤ ((32768 * R^2) * b n R) * load n R * h R :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ s.order_le_cap_mul)
      _ = b n R * (32768 * R^2 * load n R * h R) := by ac_rfl)
  have coeff : 1 + (h R + 2) + 32768000 * R^4 ≤ 33000000 * R^4 := by
    have := Nat.one_le_pow 4 R s.R_pos
    have := Nat.pow_le_pow_right (i := 2) (j := 4) s.R_pos (by decide)
    dsimp [h]; omega
  calc
    _ ≤ load n R + load n R * (h R + 2) + 32768 * R^2 * load n R * h R := Nat.add_le_add_left hs _
    _ = load n R * (1 + (h R + 2) + 32768000 * R^4) := by unfold h; ring
    _ ≤ (200 * (n / R^8)) * (33000000 * R^4) := Nat.mul_le_mul s.load_le_200 coeff
    _ = 6600000000 * (n / R^8 * R^4) := by ring
    _ ≤ R * (n / R^8 * R^4) := Nat.mul_le_mul_right _ ((by decide : 6600000000 ≤ 2^64).trans s.large_R)
    _ = n / R^8 * R^5 := by ring
    _ ≤ _ := s.div8_mul_le_cap

/-- Monotone envelope for the initial ban `x`, the peer count `y`, and the
request count `j`. This also works with `load` in *all three* estimates. -/
theorem bans_of_le {x y j : ℕ} (hx : x ≤ load n R) (hy : y ≤ load n R) (hj : j ≤ n * load n R) :
    x + y * (h R + 2) + j * h R / b n R ≤ F n R := by
  apply le_trans _ (s.common_bans_le_cap.trans (cap_le_F n R))
  exact Nat.add_le_add (Nat.add_le_add hx (Nat.mul_le_mul_right _ hy))
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ hj))

theorem generic_bans : 4 * zmax n R + 100 + (4 * m n R + 100) * (h R + 2) +
    (n * (4 * m n R + 100)) * h R / b n R ≤ F n R :=
  s.bans_of_le (shared_load ..) (slot_load ..) (Nat.mul_le_mul_left _ (slot_load ..))

/-- For `Exceptional.exists_packs`, use `load` as the supplied endpoint allowance. -/
theorem exceptional_bans {x : ℕ} (hx : x ≤ zmax n R) : x + 2 + 4 * n * h R / b n R ≤ F n R := by
  have hl := shared_load n R
  have hj : 4 * n ≤ n * load n R := (Nat.mul_comm 4 n).le.trans (Nat.mul_le_mul_left _ (by omega))
  simpa only [Nat.zero_mul, Nat.add_zero] using
    s.bans_of_le (x := x + 2) (by omega) (Nat.zero_le _) hj

/-- For `FoldModel.lift_packs`, the actual endpoint allowance is just `m`. -/
theorem ordinary_bans : m n R * (h R + 2) + (n * m n R) * h R / b n R ≤ F n R := by
  have hm : m n R ≤ load n R := by have := slot_load n R; omega
  simpa only [Nat.zero_add] using s.bans_of_le (Nat.zero_le _) hm (Nat.mul_le_mul_left n hm)

theorem load_le_b : load n R ≤ b n R :=
  (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans s.common_bans_le_cap)

theorem degree_le_three_caps : d n R ≤ 3 * b n R := by
  have := s.load_le_b
  dsimp [d]; omega

/-- Each job fits the oracle's used-degree budget; `Δ` is exactly `v/4`. -/
theorem degree : d n R ≤ Δ n R := by
  have := s.degree_le_three_caps
  have hb : b n R * 1024 ≤ u n R := Nat.div_mul_le_self ..
  dsimp [Δ, v]; omega

theorem ordinary_degree : 2 * b n R + m n R ≤ Δ n R := (ordinary_degree_le_d n R).trans s.degree

/-- After removing shared vertices and **one** used graph, there is still
expansion at scale `v`; the other job can start with a fresh local ledger. -/
theorem depletion : zmax n R + d n R ≤ u n R - v n R := by
  have := shared_load n R
  have := s.load_le_b
  have := s.degree_le_three_caps
  have hb : b n R * 1024 ≤ u n R := Nat.div_mul_le_self ..
  dsimp [v]; omega

theorem after_deletions {z δ : ℕ} (hz : z ≤ zmax n R) (hδ : δ ≤ d n R) :
    v n R ≤ u n R - (z + δ) := by
  have := s.depletion
  have hv : v n R ≤ u n R := Nat.div_le_self ..
  omega

/-- Retention is charged to the *sum* of the two degree losses. -/
theorem retention : 8 * (d n R + d n R) ≤ u n R := by
  have := s.degree_le_three_caps
  have hb : b n R * 1024 ≤ u n R := Nat.div_mul_le_self ..
  omega

/-! ### Terminal leftover -/

set_option exponentiation.threshold 1000 in
private theorem terminal_constant : 200^5 * selectorK^4 ≤ a := calc
  _ ≤ R^5 * (R^128)^4 := Nat.mul_le_mul
    (Nat.pow_le_pow_left ((by decide : 200 ≤ 2^64).trans s.large_R) 5)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left ((by decide : 32 ≤ 2^64).trans s.large_R) 128) 4)
  _ = R^(5 + 128*4) := by rw [← pow_mul, ← pow_add]
  _ ≤ R^1000 := Nat.pow_le_pow_right s.R_pos (by decide)
  _ ≤ _ := s.pow_le_a

/-- Integer form of `P^(4/5) ≤ a/100`, even with the **right** side floored. -/
theorem terminal_power : P^4 ≤ (a / 100)^5 := by
  have ha : 100 ≤ a := ((by decide : 100 ≤ 2^64).trans s.large_R).trans s.R_le_a
  have hf : a ≤ (a / 100) * 200 := (le_twice_div_mul (by decide) ha).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_right (c := 200^5) _ (by decide)
  calc
    P^4 * 200^5 ≤ (selectorK * a)^4 * 200^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left s.growth 4)
    _ = (200^5 * selectorK^4) * a^4 := by rw [mul_pow]; ring
    _ ≤ a * a^4 := Nat.mul_le_mul_right _ s.terminal_constant
    _ = a^5 := (pow_succ' ..).symm
    _ ≤ ((a / 100) * 200)^5 := Nat.pow_le_pow_left hf 5
    _ = (a / 100)^5 * 200^5 := mul_pow ..

theorem leftover {w : ℕ} (hw : w^5 ≤ P^4) : w ≤ a / 100 :=
  (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp (hw.trans s.terminal_power)

theorem leftover_mul {w : ℕ} (hw : w^5 ≤ P^4) : 100 * w ≤ a := by have := s.leftover hw; omega

set_option exponentiation.threshold 1000 in
/-- In the selector application `haP` follows from `A ⊆ P`. Without it the
numerical inputs allow `P = 0` and one must allow the terminal small-order case. -/
theorem terminal_cutoff (haP : a ≤ P) : 10000^100 ≤ P := calc
  _ ≤ R^100 := Nat.pow_le_pow_left ((by decide : 10000 ≤ 2^64).trans s.large_R) 100
  _ ≤ R^1000 := Nat.pow_le_pow_right s.R_pos (by decide)
  _ ≤ _ := s.pow_le_a.trans haP

/-- For any other fixed terminal cutoff `k`, parent order `2^k` suffices
(in addition to the selector hypotheses). -/
theorem cutoff_of_order {k : ℕ} (hk : 2^k ≤ n) (haP : a ≤ P) : k ≤ P :=
  (selector_large_of_le hk).trans (s.ell_le_R.trans (s.R_le_a.trans haP))

end Inputs
end FoldParams

/-- Extract the arithmetic inputs without importing the graph-side fold or routers. -/
theorem DenseSelection.foldParams {V : Type*} [Fintype V] {G : SimpleGraph V}
    {A P : Finset V} {R : ℕ} (sel : DenseSelection G A P R) (large : 2^64 ≤ selectorEll (Fintype.card V)) :
    FoldParams.Inputs (Fintype.card V) R A.card P.card :=
  ⟨large, sel.scale_min, sel.scale_budget, sel.size, sel.growth, Finset.card_le_univ _⟩

end EG184
