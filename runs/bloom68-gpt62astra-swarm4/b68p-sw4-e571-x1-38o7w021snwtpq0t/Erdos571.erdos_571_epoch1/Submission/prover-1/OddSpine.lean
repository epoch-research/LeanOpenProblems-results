import Submission.OddSpineTarget
import Submission.OddSpineClose

/-! # Top-down assembly of the odd caterpillar spine

Main entry points (in `Erdos571.OddSpine`):
* `Needs.of_stages`: supply one bottom degree bound and the individual
  `NakedOracle`/`PairOracle` offers in the nested stage graphs.
* `Needs.uniform`: all `2*B+1` anchored rows, with `q` naked leaves at each.
* `Needs.caterpillar`: restrict to the actual named target and obtain the
  separated `r`-prefixes, their stars and all promised L-ends.
* `Needs.powerPaths`: close the promises in the final host with a single
  amplitude and obtain all actual `(m+1)`-links. There is no host-size or
  parity restriction in this combinatorial assembly theorem.

For the canonical pattern bridge import `Submission.OddSpinePattern`. It
exports `Needs.contains` and `Needs.contains_rat`, with conclusions about
the actual graph `(J.anchored m).power t`, and `Completed.toLinkSystem`.
No competing `Pattern`, `SP.Path`, or `SP.LinkSystem` is defined here.
-/
namespace Erdos571.OddSpine
open Finset SimpleGraph
noncomputable section

/-- Number of final originals plus `(k+1)` times the number of final links.
In particular this can be fixed before *any* of the backwards layer requests. -/
def amplitude (n leaves t k : ℕ) :=
  leaves + (n+1) + t*(n+1) + t*(n+leaves)*(k+1)

/-- Full one-power/multi-power bridge on exactly the desired terminal, tooth,
layer and edge labels. `j`-hops are chosen only after all sessions and global
thinnings have finished. Use `t=1` for the forbidden one-power. -/
theorem Needs.powerPaths {V X E : Type*} [Fintype X] {G : SimpleGraph V} {S : Finset V}
    {B q t n m j A : ℕ}
    (need : Needs S (SP.Rich G j A) q ((m+1)-j) B q t G)
    (hj : j ≤ m+1) (hrows : n ≤ 2*B) (hleaves : Fintype.card X ≤ q)
    (hamp : amplitude n (Fintype.card X) t (m+1) ≤ A)
    (lab : Fin n ⊕ X ≃ E) (parent : X → Fin (n+1)) :
    ∃ g : Cat.Node X n t ↪ V, (∀ l u, G.Adj (g (.inl (.inr u))) (g (.inr (l,u)))) ∧
      Nonempty (Completed G g (Cat.fromEnd lab parent) (Cat.toEnd lab parent) (m+1)) := by
  classical
  let _ : Fintype E := Fintype.ofEquiv (Fin n ⊕ X) lab
  obtain ⟨D,star⟩ := need.caterpillar hrows hleaves lab parent
  have size : Fintype.card E = n + Fintype.card X := by simpa using Fintype.card_congr lab.symm
  have eq := Nat.sub_add_cancel hj
  have cap : Fintype.card (Cat.Node X n t) + Fintype.card (Fin t × E) * ((m+1-j)+j+1) ≤ A := by
    simpa [Cat.Node,amplitude,eq,size] using hamp
  have links := D.complete (Cat.ne lab parent) cap
  rw [eq] at links
  exact ⟨D.orig,star,links⟩
end
end Erdos571.OddSpine
