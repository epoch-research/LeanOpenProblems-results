import FormalConjecturesUtil

/-! Euclidean algorithm behind the anchored subdivision closure for rational Turán exponents. -/
namespace Erdos571.CK

/-- Suppose `P a b` is closed under `a,b ↦ a+(k−1)b,a+kb` for all `k≥1`, and
holds for some pair `a₀=b₀>0`. Then the realised values of `(b−a)/b` contain
all rationals in `[0,1)`. -/
theorem euclid {P : ℕ → ℕ → Prop} (base : ∃ b > 0, P b b)
    (step : ∀ a b, P a b → 0 < a → a ≤ b → ∀ k > 0, P (a + (k-1)*b) (a+k*b)) :
    ∀ p q : ℕ, p < q → ∃ a b : ℕ, P a b ∧ 0 < a ∧ a ≤ b ∧ (q-p)*b=q*a := by
  intro p q hpq
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    rcases p with _ | p
    · obtain ⟨b,hb,h⟩ := base
      exact ⟨b,b,h,hb,le_rfl,by simp⟩
    · let k := (q-1)/(p+1)
      let u := (q-1)%(p+1)+1
      have hk : 0 < k := (Nat.div_pos (by omega : p+1 ≤ q-1) (Nat.succ_pos _))
      have hu : 0 < u := Nat.succ_pos _
      have hup : u ≤ p+1 := by
        exact Nat.succ_le_of_lt (Nat.mod_lt (q-1) (Nat.succ_pos p))
      have he : (p+1)*k + u = q := by
        have := Nat.mod_add_div (q-1) (p+1); dsimp [k,u]; omega
      obtain ⟨a,b,hP,ha,hab,hfrac⟩ := ih (p+1) hpq (p+1-u) (by omega)
      rw [show p+1-(p+1-u)=u by omega] at hfrac
      obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      have hqadd : q - (p+1) + (p+1) = q := Nat.sub_add_cancel hpq.le
      have hqb : q * b = (p+1)*(a+k*b) := by
        calc q*b = ((p+1)*k+u)*b := by rw [he]
          _ = (p+1)*k*b + u*b := add_mul ..
          _ = (p+1)*(a+k*b) := by rw [hfrac]; ring
      refine ⟨_,_,step _ _ hP ha hab k hk,by omega,?_,?_⟩
      · apply Nat.add_le_add_left; exact Nat.mul_le_mul_right _ (Nat.sub_le k 1)
      · have hk' : (a+(k-1)*b)+b = a+k*b := by rw [ht]; simp; ring
        apply Nat.add_right_cancel (m := q*b)
        rw [← Nat.mul_add, hk', hqb, ← Nat.add_mul, hqadd]

end Erdos571.CK
