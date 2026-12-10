import Submission.Lower.RootedPower.PrimeHosts
import Submission.Lower.RootedPower.Asymptotics

/-!
# The lower theorem for ordinary powers of balanced rooted bipartite graphs

This is the unconditional lower-bound assembly for Erdős problem 571. The algebraic
input is the proved integer constructible-family UF/GL/PC API. No Lang–Weil lower
point estimate, additional axiom, or hypothesis about an unproved algebraic bridge
is used. The theorem concerns ordinary injective copies of `rootedPower`, not a
family of quotients or homomorphic images.

The proof chooses the degree before the uniform finite-fiber bound, counts the
exceptional coefficient locus, averages over the remaining coefficient choices,
and then uses Bertrand primes and isolated padding.
-/
noncomputable section
namespace Erdos571Proof
open Classical SimpleGraph
open RootedPowerLower

/-- A balanced rooted connected bipartite graph has an ordinary rooted power with the
Bukh–Conlon lower exponent. The vertex type is in universe zero, as required by the
arithmetic point-counting bridge. -/
theorem exists_rootedPower_lowerBound {V : Type} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring (Fin 2)) (R : Finset V)
    (hconn : G.Connected) (hR : R.Nonempty) (hI : G.IsIndepSet (R : Set V))
    (hbal : RootBalanced G R)
    (ha : 0 < Fintype.card V-R.card)
    (hba : Fintype.card V-R.card ≤ G.edgeSet.ncard) :
    ∃ p : ℕ, 0 < p ∧ LowerBound (rootedPower G R p)
      (2-((Fintype.card V-R.card : ℕ) : ℝ)/(G.edgeSet.ncard : ℝ)) := by
  clear hI
  obtain ⟨p,hp,P0,hhost⟩ := prime_hosts G c R hconn hR hbal ha hba
  have hb : 0 < G.edgeSet.ncard := lt_of_lt_of_le ha hba
  have hN : Nonempty {v : V // v ∉ R} := by
    apply Fintype.card_pos_iff.mp
    simpa [Fintype.card_subtype_compl] using ha
  obtain ⟨r,hr⟩ := hR
  let v : {v : V // v ∉ R} := Classical.choice hN
  letI : Nontrivial (PowerVertex R p) := ⟨⟨Sum.inl ⟨r,hr⟩,
    Sum.inr (⟨0,hp⟩,v),Sum.inl_ne_inr⟩⟩
  have hconn' : (rootedPower G R p).Connected := rootedPower_connected hconn ⟨r,hr⟩ hp
  refine ⟨p,hp,lowerBound_of_prime_hosts (rootedPower G R p)
    (fun x => hconn'.preconnected.exists_adj_of_nontrivial x) hb hba P0 hhost⟩

/-- Public short name for the complete lower theorem. -/
alias rootedPower_lowerBound := exists_rootedPower_lowerBound

end Erdos571Proof
