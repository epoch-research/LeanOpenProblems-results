import FormalConjecturesUtil
/-! Uniform scalar coordinates on the two sides of a graph of a function. -/
namespace Erdos571.Lower
abbrev BHost (K B Z W : Type*) := (B → K) ⊕ ((Z → K) × (W → K))
def hostCoord {K B Z W : Type*} (e : (Z ⊕ W) ≃ B) : BHost K B Z W → B → K
  | .inl x, i => x i
  | .inr (z,w), i => Sum.elim z w (e.symm i)
@[simp] lemma hostCoord_inl {K B Z W : Type*} (e : (Z ⊕ W) ≃ B) (x : B → K) (i : B) :
    hostCoord e (.inl x) i = x i := rfl
@[simp] lemma hostCoord_inr_z {K B Z W : Type*} (e : (Z ⊕ W) ≃ B) (z : Z → K) (w : W → K) (i : Z) :
    hostCoord e (.inr (z,w)) (e (.inl i)) = z i := by simp [hostCoord]
@[simp] lemma hostCoord_inr_w {K B Z W : Type*} (e : (Z ⊕ W) ≃ B) (z : Z → K) (w : W → K) (i : W) :
    hostCoord e (.inr (z,w)) (e (.inr i)) = w i := by simp [hostCoord]
def hostAug {K B Z W : Type*} [Zero K] [One K] (e : (Z ⊕ W) ≃ B) (v : BHost K B Z W) : Option B → K
  | none => v.elim (fun _ => 0) (fun _ => 1)
  | some i => hostCoord e v i
theorem hostAug_injective {K B Z W : Type*} [MulZeroOneClass K] [Nontrivial K]
    (e : (Z ⊕ W) ≃ B) : Function.Injective (hostAug (K := K) e) := by
  intro u v huv
  rcases u with x|⟨z,w⟩ <;> rcases v with x'|⟨z',w'⟩
  · congr 1
    funext i
    exact congrFun huv (some i)
  · have h := congrFun huv none; simp [hostAug] at h
  · have h := congrFun huv none; simp [hostAug] at h
  · suffices hz : z = z' by
      suffices hw : w = w' by simp [hz, hw]
      funext i
      simpa [hostAug] using congrFun huv (some (e (.inr i)))
    funext i
    simpa [hostAug] using congrFun huv (some (e (.inl i)))
theorem hostAug_mem {k K B Z W : Type*} [Field k] [Field K] [Algebra k K]
    (e : (Z ⊕ W) ≃ B) (M : IntermediateField k K) {v : BHost K B Z W}
    (h : ∀ i, hostCoord e v i ∈ M) (j : Option B) : hostAug e v j ∈ M := by
  cases j with
  | some i => exact h i
  | none => cases v <;> simp [hostAug]
end Erdos571.Lower
