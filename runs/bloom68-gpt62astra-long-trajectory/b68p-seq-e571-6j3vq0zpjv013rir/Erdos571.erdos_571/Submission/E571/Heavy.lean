import Submission.E571.Interfaces
import Submission.E571.HeavyRectangle
import Submission.E571.HeavyLayout

/-! The quantitative heavy-path forcing step for the two-apex substitution. -/

namespace E571
open Heavy Finset SimpleGraph

/-- Enough heavy paths from any family with the proper-piece bound force a layout. -/
theorem heavyStep (P : Pattern) (k : ℕ) : HeavyStep P k := by
  intro i hi hik B m _ _
  cases i with
  | zero => omega
  | succ n =>
    let i := n+1
    let h := k/i
    let r := k%i
    let L := capacity P k i h r
    let M := L+1
    let C := den B m M
    -- The density loss `C` in common-tuple selection does not depend on `F`.
    let F := max B (max (i*L*C) (n*L*(B*B)))
    refine ⟨F,le_max_left _ _,1 + 4*(m*B)*M + C*L,?_⟩
    intro V _ _ G _ D hD hd S hb hh
    have hD' : 0 < D := by omega
    obtain ⟨v,X,Y,hx,hm,hy,hrich⟩ := rectangle (by omega : 0 < n) hD'
      (by omega : 4*(m*B)*M ≤ D) hd S hb hh
    have mx : L < X.card := by simp [hm,M]
    have my : L < Y.card := by
      have hpow : D ≤ D^n := by simpa only [pow_one] using Nat.pow_le_pow_right hD' (by omega : 1 ≤ n)
      by_contra! hsmall
      have he := ((hpow.trans hy).trans (Nat.mul_le_mul_left C hsmall))
      omega
    have hip : 0 < i := Nat.succ_pos _
    have hhpos : 0 < h := Nat.div_pos hik hip
    have hr : r < i := Nat.mod_lt _ hip
    have hlen : r+h*i = k := by simpa only [h,r,mul_comm] using Nat.mod_add_div k i
    refine realize P hhpos hr hlen le_rfl mx my hx ?_ ?_
    · intro x hxx
      exact bush_of_rich hd S Y x (by omega) (by simpa [i,C] using hy)
        (le_trans (le_max_left _ _) (le_max_right _ _) : i*L*C ≤ F) (hrich x hxx)
    · intro x hxx y hyy Z hz
      have hf : n*L*(B*B) ≤ F := (le_max_right _ _).trans (le_max_right _ _)
      obtain ⟨p,he,ha⟩ := rich_link hb (hrich x hxx y hyy) Z
        (by simpa only [Nat.add_sub_cancel] using (Nat.mul_le_mul_right (B*B) (Nat.mul_le_mul_left n hz)).trans hf)
      exact ⟨p,he,(inside_iff _ _).mpr ha⟩

end E571
