import FormalConjecturesUtil

/-! Protection by balanced flow in a binary stopping tree: scalar induction steps. -/

namespace ErdosOne

/-- Bounds for the returned flow and the total error of an open splitting gadget.
Here `d` is the target charge, `k` is incoming flow, `r` is returned flow,
`s` is the sum of the integer error coordinates, and `Z` says all variables vanish. -/
structure FlowSafe (d k r s : ℤ) (Z : Prop) : Prop where
  dir : min 0 k ≤ r ∧ r ≤ max 0 k
  vanish : k = 0 → Z
  full : r = k → s = (d + 1) * k

private theorem split_dir {k b : ℤ} (h : |2*b-k| ≤ 1) :
    min 0 k ≤ b ∧ b ≤ max 0 k := by
  rcases abs_le.mp h with ⟨h₁,h₂⟩
  by_cases h' : 0 ≤ k
  · rw [min_eq_left h', max_eq_right h']; omega
  · rw [min_eq_right (by omega), max_eq_left (by omega)]; omega

theorem FlowSafe.good {d k r : ℤ} (hd : d = 0) (h : |2*r-k| ≤ 1) :
    FlowSafe d k r (2*r-k) (r = 0) := by
  constructor
  · exact split_dir h
  · intro hk
    subst k
    have hd := split_dir h
    simpa using le_antisymm hd.2 hd.1
  · intro hr
    subst d; subst r; ring

theorem FlowSafe.bad (d k : ℤ) : FlowSafe d k 0 0 True := by
  exact ⟨⟨min_le_left _ _, le_max_left _ _⟩, fun _ => trivial, fun h => by simp [← h]⟩

private theorem flow_add {k b l r : ℤ} (hb : min 0 k ≤ b ∧ b ≤ max 0 k)
    (hl : min 0 b ≤ l ∧ l ≤ max 0 b)
    (hr : min 0 (k-b) ≤ r ∧ r ≤ max 0 (k-b)) :
    (min 0 k ≤ l+r ∧ l+r ≤ max 0 k) ∧ (l+r = k → l = b ∧ r = k-b) := by
  by_cases hk : 0 ≤ k
  · simp [min_eq_left hk, max_eq_right hk] at hb ⊢
    rw [min_eq_left hb.1, max_eq_right hb.1] at hl
    rw [min_eq_left (by omega), max_eq_right (by omega)] at hr
    omega
  · have h' : k ≤ 0 := by omega
    simp [min_eq_right h', max_eq_left h'] at hb ⊢
    rw [min_eq_right hb.2, max_eq_left hb.2] at hl
    rw [min_eq_right (by omega), max_eq_left (by omega)] at hr
    omega

/-- The node error is `2*b-k`; the child errors have incoming flows
`b` and `k-b` at targets respectively one below and one above this target. -/
theorem FlowSafe.fork {d k b l r s t : ℤ} {Zl Zr : Prop} (hb : |2*b-k| ≤ 1)
    (hl : FlowSafe (d-1) b l s Zl) (hr : FlowSafe (d+1) (k-b) r t Zr) :
    FlowSafe d k (l+r) (2*b-k+s+t) (b = 0 ∧ Zl ∧ Zr) := by
  have hdir := split_dir hb
  have hadd := flow_add hdir hl.dir hr.dir
  refine ⟨hadd.1, ?_, ?_⟩
  · intro hk; subst k
    have hb' : b = 0 := by simpa using le_antisymm hdir.2 hdir.1
    exact ⟨hb', hl.vanish hb', hr.vanish (by omega)⟩
  · intro h
    rcases hadd.2 h with ⟨h₁, h₂⟩
    rw [hl.full h₁, hr.full h₂]; ring

end ErdosOne
