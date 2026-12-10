import Submission.GapCut
import Submission.GapScales

/-! Apply the finite one-branch power-gap locator to the full dense graph and
pass its child, parent and cut density to the contraction interface. -/
namespace EG
open Finset

/-- A uniform parent-to-child order ratio suffices for order loss. The order
cutoff absorbs the requested minimum child size without changing `H` or `K`. -/
theorem loss_of_contract : ∃ K : ℕ, ∀ H N : ℕ, Contract H K N → ∃ N', OrderLoss H N' := by
  classical
  refine ⟨16^16, fun H N hc => ?_⟩
  obtain ⟨N',scales⟩ := Gap.scales N
  refine ⟨N', fun X hn hd => ?_⟩
  let n := (X.n : ℝ)
  let l := Real.log (2*n)
  let x := 1/l^8
  let a := n/(2*l^6)
  obtain ⟨J,h⟩ := scales X.n hn
  change Gap.Scales N X.n l J at h
  have np : 0 < n := h.order_pos
  have lp : 0 < l := h.log_pos
  have xp : 0 < x := by dsimp [x]; positivity
  have x1 : x ≤ 1 := (div_le_iff₀ (by positivity : 0 < l^8)).2 (by linarith only [h.large])
  have card : ((univ : Finset (Fin X.n)).card : ℝ) = n := by simp [n]
  have ne : (univ : Finset (Fin X.n)).Nonempty := card_pos.mp (by
    simpa using (show 0 < X.n by exact_mod_cast h.order_pos))
  have score : a*(univ : Finset (Fin X.n)).card + x*((univ : Finset (Fin X.n)).card : ℝ)^2 ≤ PacketCut.links X.graph univ univ := by
    rw [card, Gap.links_univ]
    calc
      a*n+x*n^2 ≤ a*n+(1/(2*l^6))*n^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) h.room) (sq_nonneg n))
      _ = n^2/l^6 := by dsimp [a]; field_simp; ring
      _ ≤ 2*(X.m : ℝ) := (div_le_iff₀ (by positivity)).2 hd
  obtain ⟨u,B,D,hmin,hmax,hBD,_,_,ha,hK,hu,bill⟩ :=
    PacketCut.locate_power X.graph univ ne J x a ((16:ℝ)^16) xp.le x1 (by norm_num) score
      (by rw [card]; exact h.stop)
  rw [card] at bill
  let R := 1/u
  have up : 0 < u := (pow_pos xp _).trans_le hmin
  have rmin : l^8 ≤ R := by
    simpa only [x, one_div_one_div] using one_div_le_one_div_of_le up hmax
  have rmax : R ≤ (l^8)^((16:ℕ)^J) := by
    simpa only [x, one_div_pow, one_div_one_div] using one_div_le_one_div_of_le (pow_pos xp _) hmin
  have bigR := h.large.trans rmin
  have rp : 0 < R := by dsimp [R]; positivity
  have bigB : (4*R)^100 ≤ (B.card : ℝ) := calc
    _ ≤ (4*(l^8)^((16:ℕ)^J))^100 := by gcongr
    _ ≤ a := h.power
    _ ≤ B.card := ha
  have nB : n ≤ B.card*R := ((div_le_iff₀ (by positivity : 0 < 2*l^6)).1 ha).trans
    (mul_le_mul_of_nonneg_left (h.room.trans rmin) (by positivity))
  have den : 1/R = u := one_div_one_div u
  have bud := Gap.cut_budget bigR np.le (M := PacketCut.links X.graph B (univ \ D))
    (by unfold PacketCut.links; positivity) nB bigB (by rw [den]; exact bill)
  rw [den] at bud
  obtain ⟨hs,hsb,hpay,hstrong⟩ := bud
  exact hc X B D u hBD (by exact_mod_cast h.size.trans ha) (by exact_mod_cast hK) hu hs hsb hpay hstrong

end EG
