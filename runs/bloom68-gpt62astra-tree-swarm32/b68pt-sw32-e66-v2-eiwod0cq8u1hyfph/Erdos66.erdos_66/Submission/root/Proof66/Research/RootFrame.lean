import Submission.Proof66.Research.Multiquad
import Submission.Proof66.Research.HashFactory
/-! # Physical and auxiliary residue maps of the radical order -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Hash
open Finset Erdos66Research.RootOrder Erdos66.HashLattice
open scoped BigOperators
noncomputable section

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def rootEval (r : ι → K) : (Finset ι → ℤ) →+ K :=
  AddMonoidHom.mk' (mulEval (Int.castRingHom K) r) (fun x y => by simp [mulEval,add_mul,sum_add_distrib])

@[simp] theorem rootEval_apply (r : ι → K) (a : Finset ι → ℤ) :
    rootEval r a = mulEval (Int.castRingHom K) r a := rfl

/-- Use *all* independent choices of square-root sign in the auxiliary field. -/
def signedEval (r : ι → K) (b : ι → Bool) : (Finset ι → ℤ) →+ K :=
  rootEval (fun i => sgn (b i)*r i)

lemma signedEval_eq (r : ι → K) (b : ι → Bool) (a : Finset ι → ℤ) :
    signedEval r b a = evalSigned r b (fun i => (a i : K)) := by
  simp only [signedEval,rootEval_apply,mulEval,walsh,evalSigned,prod_mul_distrib,Int.coe_castRingHom]
  apply sum_congr rfl; intro i _; simp [mul_assoc,mul_comm,mul_left_comm,walsh]

lemma signedEval_sq (r : ι → K) (b : ι → Bool) (i : ι) : (sgn (b i)*r i)^2 = (r i)^2 := by
  cases h : b i <;> simp [sgn]

lemma rootEval_surj (p:ℕ) [Fact p.Prime] (r : ι → ZMod p) : Function.Surjective (rootEval r) := by
  intro t; use Pi.single ∅ (t.val:ℤ)
  rw [rootEval_apply,mulEval,sum_eq_single ∅]
  · simp
  · simp +contextual
  · simp

lemma has_frames_root (c : ι → ℕ) (hind : ∀ s : Finset ι, s.Nonempty → ¬IsSquare (∏ i ∈ s, (c i:ℚ)))
    (r : ι → K) (hr : ∀ i, r i ^ 2 = c i) :
    HasFrames (rootEval r) (∏ i, (1+c i)) := by
  refine ⟨fun {u} a ha hk hb => ⟨mulTab (fun i => (c i:ℤ)) a, ?_, ?_, ?_⟩⟩
  · apply mulTab_det_ne_zero_int _ (fun _ => by positivity) _ _ ha
    simpa using hind
  · intro w
    rw [rootEval_apply,mulEval_mulVec (hr := fun i => by simpa using hr i)]
    rw [rootEval_apply] at hk; rw [hk,zero_mul]
  · intro i j
    have h := abs_mulTab_le (fun i => (c i:ℤ)) a u hb i j
    simpa [mul_comm (u:ℤ)] using h

/-- Any nonzero vector of sufficiently small integer entries survives modulo at least
one sign evaluation. -/
theorem signedEval_separates (p : ℕ) [Fact p.Prime] [NeZero (2:K)] [CharP K p]
    (r : ι → K) (hr : ∀ i, r i ≠ 0) {a : Finset ι → ℤ} (ha : a ≠ 0)
    (hs : ∀ i, |a i| < (p:ℤ)) : ∃ b, signedEval r b a ≠ 0 := by
  have han : (fun i => (a i : K)) ≠ 0 := by
    intro h
    apply ha; ext i
    have hi := congrFun h i
    have hp : (p:ℤ) ∣ a i := (CharP.intCast_eq_zero_iff K p (a i)).mp hi
    exact Int.eq_zero_of_abs_lt_dvd hp (hs i)
  obtain ⟨b,hb⟩ := exists_eval_ne_zero hr han
  exact ⟨b, by rwa [signedEval_eq]⟩

end
end Erdos66Hash
