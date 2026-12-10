import Mathlib.Tactic.Ring

/-! Integer budgets for sparse port compression. The smallest scale `U = N / q⁸`
already dominates both `q` and the square root of the active edge count. -/

namespace E184.Porter

/-- At these scales a batch (and hence the degree threshold) is nonempty. -/
theorem unit_large {N q : ℕ} (hq : 1000 ≤ q) (hN : q^100 ≤ N) : q ≤ N / q^8 := by
  have hp : 0 < q := by omega
  apply (Nat.le_div_iff_mul_le (pow_pos hp 8)).mpr
  calc q * q^8 = q^9 := by ring
       _ ≤ q^100 := Nat.pow_le_pow_right hp (by decide)
       _ ≤ N := hN

/-- Moving from a finer floor scale to a coarser one needs no rounding correction. -/
private theorem scale_mul (N q i j : ℕ) (hp : 0 < q) :
    (N / q^(i+j)) * q^j ≤ N / q^i := by
  apply (Nat.le_div_iff_mul_le (pow_pos hp i)).mpr
  rw [Nat.mul_assoc, Nat.mul_comm (q^j), ← pow_add]
  exact Nat.div_mul_le_self ..

/-- Number of forbidden vertices from a frame's body and its earlier routed paths. -/
def blocked (U H k d : ℕ) : ℕ := 4*U + H + 3 + (2*U+k)*(d+1)

/-- The order, frame count, and routing inequalities needed from the same choice of scales. -/
structure Budgets (S M k H U cap t d h : ℕ) : Prop where
  extra : H+k ≤ t
  saved : 2*(H+k) ≤ S
  fee : 8*S + 20*(k*k+k)*(U+1) + 6*(M/U) ≤ 100*S
  cap_pos : 1 ≤ cap
  ban : blocked U H k d ≤ t/2
  incidence : 2*(3*M)*d ≤ cap*(t - blocked U H k d)
  degree : cap+1+(k*k+k+1)*U ≤ t
  final_degree : cap+1+(k*k+k+1)*U ≤ h/2

/-- `H` counts retained heavy vertices. The nonempty family has vertex mass `S ≥ N/q`. -/
theorem budgets {N q M k H S : ℕ} (hq : 1000 ≤ q) (hN : q^100 ≤ N)
    (hM : M*q^20 ≤ N^2) (hk : k ≤ q) (hH : H*(N/q^8) ≤ 2*M) (hS : N/q ≤ S) :
    Budgets S M k H (N/q^8) (N/q^4) (N/q^3) (q^3) (N/q) := by
  let U := N/q^8
  let cap := N/q^4
  let t := N/q^3
  let d := q^3
  let h := N/q
  change Budgets S M k H U cap t d h
  change H*U ≤ 2*M at hH
  change h ≤ S at hS
  have hp : 0 < q := by omega
  have hqu : q ≤ U := unit_large hq hN
  have hU : 0 < U := hp.trans_le hqu
  have hd : 0 < d := pow_pos hp 3
  have hq4 : 4 ≤ q^4 := (by omega : 4 ≤ q).trans (Nat.le_self_pow (by decide) _)

  -- Rounding down loses at most a factor of two, absorbed by q⁴ in the density bound.
  have cover : N ≤ U*(2*q^8) := calc
    N ≤ q^8*(U+1) := (Nat.lt_mul_div_succ N (pow_pos hp 8)).le
    _ ≤ q^8*(2*U) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have mass : M ≤ U^2 := Nat.le_of_mul_le_mul_right (c := q^20) (calc
    M*q^20 ≤ N^2 := hM
    _ ≤ (U*(2*q^8))^2 := Nat.pow_le_pow_left cover 2
    _ = (U^2*q^16)*4 := by ring
    _ ≤ (U^2*q^16)*q^4 := Nat.mul_le_mul_left _ hq4
    _ = U^2*q^20 := by ring) (pow_pos hp 20)
  have heavy : H ≤ 2*U := Nat.le_of_mul_le_mul_right (c := U) (calc
    H*U ≤ 2*M := hH
    _ ≤ 2*U^2 := Nat.mul_le_mul_left _ mass
    _ = (2*U)*U := by ring) hU
  have quotient : M/U ≤ U := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self M U).trans (by simpa only [pow_two] using mass)) hU

  -- The cap can pay fifteen entire batches of vertex paths, with slack in both t and h.
  have uc : U*q^4 ≤ cap := scale_mul N q 4 4 hp
  have ct : cap*q ≤ t := by simpa only [pow_one] using scale_mul N q 3 1 hp
  have th : t*q^2 ≤ h := by simpa only [pow_one] using scale_mul N q 1 2 hp
  have slack : 15*(U*d) ≤ cap := calc
    15*(U*d) ≤ q*(U*d) := Nat.mul_le_mul_right _ (by omega)
    _ = U*q^4 := by dsimp only [d]; ring
    _ ≤ cap := uc
  have ule : U ≤ U*d := Nat.le_mul_of_pos_right _ hd
  have cap_t : 3*cap ≤ t := calc
    3*cap ≤ q*cap := Nat.mul_le_mul_right _ (by omega)
    _ = cap*q := Nat.mul_comm ..
    _ ≤ t := ct
  have t_h : 2*t ≤ h := calc
    2*t ≤ q^2*t := Nat.mul_le_mul_right _ ((by omega : 2 ≤ q).trans (Nat.le_self_pow (by decide) _))
    _ = t*q^2 := Nat.mul_comm ..
    _ ≤ h := th
  have extra : H+k ≤ t := by omega
  have ban : blocked U H k d ≤ cap := calc
    _ ≤ 9*U + (3*U)*(2*d) := Nat.add_le_add (by omega)
      (Nat.mul_le_mul (by omega) (by omega))
    _ = 9*U + 6*(U*d) := by ring
    _ ≤ 15*(U*d) := by omega
    _ ≤ cap := slack
  have inc : 2*(3*M)*d ≤ cap*(t - blocked U H k d) := calc
    2*(3*M)*d ≤ 2*(3*U^2)*d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 3 mass))
    _ = U*(6*(U*d)) := by ring
    _ ≤ cap*cap := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

  have ksq : k*k ≤ d := (Nat.mul_le_mul hk hk).trans (by
    rw [← pow_two]; exact Nat.pow_le_pow_right hp (by decide : 2 ≤ 3))
  have qd : q ≤ d := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have load : (k*k+k+1)*U ≤ cap := calc
    _ ≤ (3*d)*U := Nat.mul_le_mul_right _ (by omega)
    _ = 3*(U*d) := by ring
    _ ≤ cap := by omega
  have paid : (k*k+k)*(U+1) ≤ 2*cap := calc
    _ ≤ (k*k+k+1)*(U+U) := Nat.mul_le_mul (by omega) (by omega)
    _ = 2*((k*k+k+1)*U) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ load
  refine ⟨extra, by omega, ?_, by omega, by omega, inc, by omega, by omega⟩
  rw [Nat.mul_assoc 20]
  omega

end E184.Porter
