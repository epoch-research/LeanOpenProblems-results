import Submission.TransferSetup

/-!
# The signed kernel of a sliding window

Reversing an edge preserves both the joint density and the centered divisibility
mark. Testing the kernel from the left copy to the right copy counts just one
orientation of each edge.
-/
noncomputable section
namespace ET.WF
open Finset Pad Transfer

variable {Q S : Finset ℕ} {j p : ℕ} {i t : Vertex j}

lemma route_rev {d : ℕ} (h : route i t d) : route t i d := by
  rcases h with ⟨hi, ht, e⟩ | ⟨hi, ht, e⟩
  · exact .inr ⟨ht, hi, e⟩
  · exact .inl ⟨ht, hi, e⟩

lemma route_joint (h : Safe Q) (hs : S ∈ Q.powerset) (x : ℕ) (hr : route i t (step p S)) :
    den Q (x+pos i) * post Q (x+pos i) S * mark p (x+pos i) =
      den Q (x+pos t) * post Q (x+pos t) S * mark p (x+pos t) := by
  rcases hr with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;>
    rw [e, ← Nat.add_assoc, joint_step h hs, mark_step]

/-- For shift `d` the available starting positions are exactly `range (M-d)`. -/
lemma sum_shift (M d : ℕ) (F : ℕ → ℝ) :
    (∑ i : Fin M, ∑ t : Fin M, if t.val = i.val + d then F i.val else 0) =
      ∑ i ∈ range (M-d), F i := by
  have h : (range M).filter (fun i ↦ i + d ∈ range M) = range (M-d) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← h, sum_filter, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ if t = i.val + d then F i.val else 0),
    sum_ite_eq']

/-- Contribution of one left/right pair, indexed by the labels realizing the shift. -/
lemma forward (P Q : Finset ℕ) (u : Cutoff) (j l : ℕ) (f g : ℕ → ℝ) (x : ℕ)
    (i t : Fin (width j)) :
    den Q (x+i.val) * f (x+i.val) *
      Walk.kernel P pos (weight Q u j l x) x (false, i) (true, t) * g (x+t.val) =
    ∑ p ∈ P, ∑ S ∈ active Q j l p, if t.val = i.val + step p S then
      coefficient j (step p S) * term Q u f g p S (x+i.val) else 0 := by
  simp only [Walk.kernel, Matrix.of_apply, weight, sum_mul, mul_sum]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun S _ ↦ ?_
  simp [route, pos]
  split
  · rename_i h
    rw [h, ← Nat.add_assoc, term, atom]
    ac_rfl
  · simp

end ET.WF

namespace ET.Transfer
open Finset Pad

variable {P Q : Finset ℕ} {u : Cutoff} {J k : ℕ} {B δ : ℝ}

theorem window_balance (h : Ready P Q u J k B δ) (j l x : ℕ) :
    Walk.Balanced (vertexMass Q j x) (Walk.kernel P pos (weight Q u j l x) x) := by
  intro i t
  simp only [Walk.kernel, Matrix.of_apply, weight, vertexMass, sum_mul, mul_sum]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun S hs ↦ ?_
  by_cases hr : route i t (step p S)
  · rw [if_pos hr, if_pos (WF.route_rev hr)]
    have he := WF.route_joint h.safe (mem_active hs) x hr
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      congrArg (· * (coefficient j (step p S) * u (x+pos i) S * u (x+pos t) S)) he
  · simp only [if_neg hr, if_neg (mt WF.route_rev hr), zero_mul, mul_zero]

theorem window_form (P Q : Finset ℕ) (u : Cutoff) (j l : ℕ) (f g : ℕ → ℝ) (x : ℕ) :
    Walk.bil (vertexMass Q j x) (Walk.kernel P pos (weight Q u j l x) x)
      (testL j f x) (testR j g x) = sliding P Q u j l f g x := by
  simp [Walk.bil, Fintype.sum_prod_type, testL, testR, pos, vertexMass,
    WF.forward, sliding]
  simp_rw [sum_comm (t := P)]
  refine sum_congr rfl fun p _ ↦ ?_
  simp_rw [sum_comm (t := active Q j l p)]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [mul_sum]
  exact WF.sum_shift (width j) (step p S) fun i ↦ coefficient j (step p S) * term Q u f g p S (x+i)

end ET.Transfer
