import Submission.LowerPackets
import Submission.LowerScale

namespace T571

open SimpleGraph

/-- Algebraic hosts excluding the scalar lists force the packet lower bound.
The chosen diagram is independent of both the finite field and the host order. -/
theorem lower_of_hosts (D : ℕ → Diagram) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ t, (D t).Simple) (hp : Packets D a b) (hh : ∀ r, Alg.AlgebraicHosts a b r) :
    ∃ t : ℕ, Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ)/b))
      (fun n : ℕ => (SimpleGraph.extremalNumber n (D t).graph : ℝ)) := by
  classical
  obtain ⟨r, hp⟩ := hp
  obtain ⟨B, Q, _, hh⟩ := hh r
  let t := B + 2*B^b + 1
  obtain ⟨R, S, L, hR, hS, hL, _, hdS, hdL, hend⟩ := hp t
  have hb : 0 < b := ha.trans_le hab
  let M := max Q (Fintype.card (D t).V)
  refine ⟨t, Lower.bigO_of_dyadic hb hab M (fun n ↦ extremalNumber n (D t).graph) ?_⟩
  intro i hi hM n hn
  let K := GaloisField 2 i
  let : Fintype K := Fintype.ofFinite K
  have hq : Fintype.card K = 2^i := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 i hi.ne'
  obtain ⟨f, hf⟩ := hh K (hq ▸ (Nat.le_max_left _ _).trans hM)
  have hfree := Lower.free_host_of_packets hf ha hab (Nat.lt_succ_self _) (hs t)
    R S L hR hS hL hdS hdL hend
  have hw : Fintype.card (D t).V ≤ Fintype.card (Lower.Vertex a b K) := by
    rw [Lower.card_vertex hab, hq]
    have h₁ := (show Fintype.card (D t).V ≤ M from Nat.le_max_right _ _).trans hM
    have h₂ := Nat.le_self_pow hb.ne' (2^i)
    omega
  calc (2^i)^(2*b-a) = (Lower.host f).edgeFinset.card := by rw [Lower.card_host_edges hab, hq]
       _ ≤ extremalNumber n (D t).graph :=
         Lower.edges_le_extremal_padded hfree hw (by rwa [Lower.card_vertex hab, hq])

end T571
