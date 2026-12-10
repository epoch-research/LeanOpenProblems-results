import Submission.E713.PRFGroup

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Reading off the two alternatives from the three-point line. -/
namespace Erdos713Partial.Prism.PRF

lemma allowed_of_mem {K : Type*} [AddCommGroup K] {g x y : K}
    (h : 2 • x - y ∈ ({x,y,g-x-y} : Set K)) : Allowed g (x,y) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h|h|h
  · left
    have h' : x-y = 0 := by linear_combination (norm := abel) h
    rw [h', nsmul_zero]
  · left
    change 2 • (x-y) = 0
    linear_combination (norm := abel) h
  · right
    change 3 • x = g
    linear_combination (norm := abel) h

end Erdos713Partial.Prism.PRF
