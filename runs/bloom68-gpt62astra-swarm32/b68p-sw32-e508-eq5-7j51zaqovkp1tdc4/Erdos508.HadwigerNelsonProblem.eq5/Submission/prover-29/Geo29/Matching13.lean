import Submission.Geo29.RayGate32
import Submission.Geo29.Band19
import Submission.Geo29.SquareTrans13

open Set

namespace Square13

/-- The matching shell is impossible. Only transverse sums need to lie in `K`. -/
theorem not_matching {Ka Kb Kc Kd K : Set ℂ} {A B : Set ℝ} {p : ℂ}
    (ra : Ka = closure (interior Ka)) (rb : Kb = closure (interior Kb))
    (cc : IsClosed Kc) (cd : IsClosed Kd) (na : Rays32.NoEdge Ka) (nb : Rays32.NoEdge Kb)
    (sa : Sweep Ka) (sb : Sweep Kb) (sc : Sweep Kc) (sd : Sweep Kd)
    (oa : IsOpen A) (nea : A.Nonempty) (ob : IsOpen B) (neb : B.Nonempty)
    (hLA : ∀ a ∈ A, p + wheel a ∈ (Ka ∩ Kb) ∩ interior (Ka ∪ Kb))
    (hLB : ∀ b ∈ B, p + wheel b ∈ Kc ∩ Kd)
    (h0 : p ∈ interior ((Ka ∪ Kb) ∪ (Kc ∪ Kd))) (kc : IsClosed K) (ks : Sweep K)
    (hsum : ∀ a ∈ A, ∀ b ∈ B, wheel a ≠ wheel b → wheel a ≠ -wheel b →
      p + wheel a + wheel b ∈ K)
    (hhit : Dense {x : ℝ | x ∈ A ∨ x ∈ B ∨ x+1 ∈ A ∨ x+1 ∈ B}) : False := by
  obtain ⟨s, hs, hco⟩ := Rays32.sign_coherence_regular ra rb cc cd na nb sa sb sc sd
    oa nea ob hLA hLB h0
  have hn (v : ℝ) (hv : v ∈ B) : s v ≠ 0 := by
    rcases hs v hv with h | h <;> simp [h]
  obtain ⟨l, r, _, _, hA, hB⟩ := Band19.strips_of_oriented oa nea neb s hn hco
  exact no_matching_strips (l := l) (r := r) oa ob nea neb hA hB kc ks
    (sums_of_transverse ob kc hsum) hhit

end Square13

#print axioms Square13.not_matching
