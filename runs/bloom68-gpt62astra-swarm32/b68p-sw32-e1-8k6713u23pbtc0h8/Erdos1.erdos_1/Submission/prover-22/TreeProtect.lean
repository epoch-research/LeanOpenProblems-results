import Submission.TreeEval
import Submission.TraceProtect

/-! Ternary outputs of closed protected tree gadgets have a large integral charge. -/

namespace ErdosOne

open Matrix

private theorem FlowSafe.imp_zero {d k r s : ℤ} {Z W : Prop} (h : FlowSafe d k r s Z)
    (hw : Z → W) : FlowSafe d k r s W :=
  ⟨h.dir, fun hk => hw (h.vanish hk), h.full⟩

private theorem safeVec (t : HitTree) (d k : ℤ) (z : treeIdx t → ℤ)
    (hv : t.valid d) (he : ∀ i, |openVec t k z i| ≤ 1) :
    FlowSafe d k (retVal t z) (∑ i, openVec t k z i) (z = 0) := by
  induction t generalizing d k with
  | good =>
    rw [retVal_good, sum_openVec_good]
    apply (FlowSafe.good (d:=d) (k:=k) (r:=z ()) hv (by rw [← openVec_good k z ()]; exact he ())).imp_zero
    intro h
    funext i; cases i; exact h
  | bad =>
    rw [retVal_bad, sum_openVec_bad]
    exact (FlowSafe.bad d k).imp_zero fun _ => funext fun i => Empty.elim i
  | fork l r ihl ihr =>
    rw [retVal_fork, sum_openVec_fork]
    have h₁ := ihl (d-1) (rootVal z) (leftVec z) hv.1 (fun i => by
      simpa only [openVec_fork_left] using he (.inr (.inl i)))
    have h₂ := ihr (d+1) (k-rootVal z) (rightVec z) hv.2 (fun i => by
      simpa only [openVec_fork_right] using he (.inr (.inr i)))
    have hn : |2*rootVal z - k| ≤ 1 := by simpa only [openVec_fork_root] using he (.inl ())
    apply (FlowSafe.fork hn h₁ h₂).imp_zero
    rintro ⟨h₀, hl, hr⟩
    funext i
    rcases i with u | i; cases u; exact h₀
    rcases i with i | i
    · exact congrFun hl i
    · exact congrFun hr i

/-- If a closed stopping-tree block has a ternary output at a nonzero input,
then its coordinate sum has absolute value at least the target charge plus one. -/
theorem tree_protect (t : HitTree) (d : ℕ) (hv : t.valid (d : ℤ))
    (z : treeIdx t → ℤ) (hz : ∀ i, |((closeMat t).mulVec z) i| ≤ 1) :
    z = 0 ∨ (d + 1 : ℤ) ≤ |∑ i, ((closeMat t).mulVec z) i| := by
  rw [closeMat_mulVec_eq] at hz ⊢
  let k := retVal t z
  have h := safeVec t d k z hv hz
  by_cases hk : k = 0
  · exact Or.inl (h.vanish hk)
  · right
    rw [h.full rfl, abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ d+1 by omega)]
    have hk' : 1 ≤ |k| := by
      have := abs_pos.mpr hk
      omega
    nlinarith

end ErdosOne
