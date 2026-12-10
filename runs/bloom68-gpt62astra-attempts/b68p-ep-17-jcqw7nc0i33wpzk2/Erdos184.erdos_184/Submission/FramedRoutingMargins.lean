import Submission.Region

/-! # Space for the joint router at the Region scales

The end budget here is `4*D+6`. We count saturated vertices using the actual number
of requests and the integral cap `m/p^6 + 1`. The exception set `T` is charged only
against the common-neighbor supply, not against the smaller class relay supply.
-/

namespace EG184.FramedRouting

/-- Move a constant across one power of `p`, with both quotients rounded down. -/
private theorem one_power {m p c k : ℕ} (e : ℕ) (hp : 0 < p) (hk : 0 < k) (h : c*k ≤ p) :
    c * (m/p^(e+1)) ≤ m/(k*p^e) := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos hk (pow_pos hp _))).mpr
  calc
    _ = (m/p^(e+1))*((c*k)*p^e) := by ring
    _ ≤ (m/p^(e+1))*(p*p^e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ ≤ m := by rw [← pow_succ']; exact Nat.div_mul_le_self ..

set_option exponentiation.threshold 10000 in
/-- Both strict margins for `joint_routing`, for the per-label budgets in `LocalFrame`.
The sole request-count inequality is obtained by summing the ends on `W`. -/
theorem margins (g : Region) {n L : ℕ} (hn : 2*n ≤ g.m*L) (hL : L ≤ 4*g.D+6) :
    let B := g.m/g.p^6 + 1
    3*n/B + 8*g.K + 3*g.K < g.m/(4*g.p^8) ∧
    3*n/B + (g.T.card + 8*g.K) + 3*g.K + 4 + 2*(g.D+L+2*B) < g.m/(2*g.p^4) := by
  let Q := fun e : ℕ => g.m/g.p^e
  let B := Q 6 + 1
  change 3*n/B + 8*g.K + 3*g.K < _ ∧ 3*n/B + (g.T.card + 8*g.K) + 3*g.K + 4 + 2*(g.D+L+2*B) < _
  have hp := g.hp
  have hp0 : 0 < g.p := by omega
  have hpow (i : ℕ) (hi : i ≤ 10000) : g.p^i ≤ g.m :=
    (Nat.pow_le_pow_right hp0 hi).trans g.core.p_upper
  have hD : 0 < g.D := Nat.div_pos (hpow 16 (by decide)) (pow_pos hp0 16)
  have hh : g.us.card ≤ g.D := g.cls.class_count.trans <| (Nat.le_div_iff_mul_le (pow_pos hp0 16)).mpr
    (by rw [← pow_add]; exact hpow 23 (by decide))
  have hK : g.K ≤ 3*g.D := by unfold Region.K; omega
  have hL' : L ≤ 10*g.D := by omega
  have hmono (e f : ℕ) (h : e ≤ f) : Q f ≤ Q e :=
    Nat.div_le_div_left (Nat.pow_le_pow_right hp0 h) (pow_pos hp0 e)
  have h9 : g.D ≤ Q 9 := hmono 9 16 (by decide)
  have h5 := hmono 5 9 (by decide)
  have hB : B ≤ 2*Q 5 := by have := hmono 5 6 (by decide); dsimp only [B]; omega
  have hcap : g.m ≤ B*g.p^6 := by
    simpa only [Nat.mul_comm (g.p^6)] using (Nat.lt_mul_div_succ g.m (pow_pos hp0 6)).le
  have hH : 3*n/B ≤ Q 9 := by
    have hc : 3*n/B ≤ 3*g.p^6*L := Nat.div_le_of_le_mul (by calc
      3*n ≤ 3*(g.m*L) := by omega
      _ ≤ 3*((B*g.p^6)*L) := by gcongr
      _ = B*(3*g.p^6*L) := by ring)
    apply (Nat.le_div_iff_mul_le (pow_pos hp0 9)).mpr
    calc
      _ ≤ (3*g.p^6*(10*g.D))*g.p^9 := Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_left _ hL'))
      _ = g.D*(30*g.p^15) := by ring
      _ ≤ g.D*(g.p*g.p^15) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ ≤ g.m := by rw [← pow_succ']; exact Nat.div_mul_le_self ..
  have hT : g.T.card ≤ 4*Q 5 := g.cls.T_card.trans <| Nat.div_le_of_le_mul (by calc
    2*g.m ≤ 2*(2*g.p^5*Q 5) := Nat.mul_le_mul_left _ (Classes.floor_cover (pow_pos hp0 5) (hpow 5 (by decide)))
    _ = g.p^5*(4*Q 5) := by ring)
  have hZ : 35*Q 9 ≤ g.m/(4*g.p^8) := one_power 8 hp0 (by decide) (by omega)
  have hM : 80*Q 5 ≤ g.m/(2*g.p^4) := one_power 4 hp0 (by decide) (by omega)
  omega

end EG184.FramedRouting
