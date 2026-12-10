import Submission.ArScore

/-! Arithmetic API for the normalized sum bound. -/
namespace E126Aux

theorem ht_le_plus {P : Finset ℕ} {a b : ℕ} (ha : 0<a) (hb : 0<b) (_hne : a≠b)
    (_hP : ∀ p ∈ P, Nat.Prime p) (hsupp : (a+b).primeFactors ⊆ P) :
    ht a b ≤ Real.log 2 + ∑ p ∈ P, (plusDepth p a b : ℝ) * Real.log p := by
  rw [add_comm]; exact ht_le ha hb hsupp

alias plus_cap := cap_bound
alias arOpp_inv := arOpp_involutive

theorem high_share_depth {q a x y d k : ℕ} (hq : q.Prime) (ha : 0<a) (hx : 0<x) (hy : 0<y)
    (hdx : d ≤ plusDepth q a x) (hdy : d ≤ plusDepth q a y) (hk : k<d) :
    levScore (arCode q k) (arOpp q k) x y = 1 := high_share hq ha hx hy (hk.trans_le hdx) (hk.trans_le hdy)

end E126Aux
