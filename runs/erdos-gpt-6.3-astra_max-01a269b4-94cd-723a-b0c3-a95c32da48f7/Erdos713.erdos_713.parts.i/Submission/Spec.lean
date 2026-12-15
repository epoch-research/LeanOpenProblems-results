import FormalConjecturesUtil
import Submission.Model
import Submission.Finale

/-!
# Erdős Problem 713

*References:*
- [erdosproblems.com/713](https://www.erdosproblems.com/713)
- [Er67d] Erdős, P., *Some recent results on extremal problems in graph theory. {R}esults*. (1967),
  117--123 (English); pp. 124--130 (French).
- [ErSi70] Erdős, P. and Simonovits, M., *Some extremal problems in graph theory*. Combinatorial
  theory and its applications, I-III (Proc. Colloq., Balatonfüred, 1969) (1970), 377-390.
- [FrFu87] Frankl, P. and Füredi, Z., *Exact solution of some Turán-type problems*. J. Combin.
  Theory Ser. A (1987), 226--262.
- [FuGe21] Füredi, Zoltán and Gerbner, Dániel, *Hypergraphs without exponents*. J. Combin. Theory
  Ser. A (2021), Paper No. 105517, 9.
-/

open Filter SimpleGraph

namespace Erdos713

open scoped Classical in
/--
Is it true that, for every bipartite graph $G$, there exists some $\alpha\in [1,2)$ and $c>0$ such that $$\mathrm{ex}(n;G)\sim cn^\alpha?$$

The condition that $G$ have at least two edges excludes degenerate forbidden graphs whose
extremal number is eventually zero, for which the displayed asymptotic with $c>0$ is impossible.
-/
theorem erdos_713.parts.i : 
    ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop
          (fun n : ℕ => (extremalNumber n G : ℝ))
          (fun n : ℕ => c * (n : ℝ) ^ α) := by
  sorry

end Erdos713

/-
## Disproof: guide to the proof in `Submission`

All the auxiliary declarations are in `EP713`. The argument is by contradiction
using a family of finite graphs. It does not require an exponent or asymptotic
formula for any counterexample. The interface between the two halves of the
proof is `World` (`World.lean`): `world_of_powerLaw` constructs one and
`world_false` rules one out.

### From the conjecture to a dimension model (`Model.lean`)

* `Pattern.lean`, `Graph.lean`: the forbidden graphs are `PatternGraph.graph k`,
  relabelled on finite ordinals. Two vertices represent lines L and M. An
  elementary projection from one line to the other uses a transversal vertex
  adjacent to both points and to a center. A letter consists of k successive
  projections; it is used four times with the same k centers. A block reads
  P Q⁻¹ R P⁻¹ Q R⁻¹, with inverse denoting reverse traversal. Using separate
  triples of letters for five blocks A through E, draw A B C D A and E B C D E
  from the same point, with all subsequent positions distinct.
* `Polar.lean`: for even positive k and q = 2ʳ with r > 0, the graph on pairs
  over the field of order q with distinct pairs (a,b),(c,d) joined if ac=b+d
  avoids this pattern and has at least q²(q−1)/2 edges. In appropriate
  coordinates the letters are affine, so the blocks are translations. In
  characteristic two the two terminal positions would have to coincide.
* `Cap.lean`, `Host.lean`: the claimed equivalents would allow us, for q=3·2ʳ,
  to get avoiding graphs on q² vertices with at least (1−ε)q³/2 edges and
  maximum degree O(q). By `plane_barrier` in `Barrier.lean`, for sufficiently
  small ε and large r, a positive proportion on the q⁴ scale of their wedges
  must have another common neighbor of the two outer vertices. Otherwise
  projections on suitable carriers give permutations on q points which approximately
  mix pairs. Avoidance makes the two evaluations agree with high probability.
  `Comm.lean` and `Round.lean` turn this into a finite group of order a power
  of two between 0.9q and 1.1q, impossible at these orders.
* `Select.lean` uses k=80·t·t! at stage t, taking the graph order sufficiently
  large **after** fixing t. This ordering matters: the conjecture gives no
  uniformity in the forbidden graph. `Rainbow.lean`, `Cover.lean`, `Detour.lean`
  and `Guards.lean` let us test short paths instead of paths of length k. In a
  graph of simultaneous paths a rainbow cycle gives a longer detour. Where
  detours fail, short lists at the ends predict a vertex of the path. The
  bounds in `Budget.lean` make list sizes subpolynomial along the tower.
  The weighted rainbow-cycle argument is inspired by O. Janzer’s method in
  *Rainbow Turán number of even cycles, repeated patterns and blow-ups of
  cycles* (arXiv:2006.01062).
* `TestDef.lean` through `Model.lean`: take points along a nonprincipal
  ultrafilter. Measure dimensions by exponents of q using a countable family
  of tests closed under fiber-size thresholds. This gives a chain rule, a
  submodular rank, and independent copies over prescribed parameters. A
  predicted vertex has relative rank zero, giving `Locked`. There is a
  repeated wedge of rank four.

### Excluding the dimension model (`Finale.lean`)

* `World.sharp` (`Sharp.lean`): the outer vertices of any rank-four wedge
  already have rank four. The key is `noGrid`: an alternating path with
  independent endpoints over its labels and sufficient freedom at each vertex
  would yield a whole grid by independent copies, violating `Locked`. Thus
  generic paths built from positive-width joins have predictable internal
  vertices. Splitting at these vertices gives `step_density` and, after
  conditioning, `box_loss`. In the resulting balanced case the induction in
  `Marked.lean` and `Unmarked.lean` forces full boundary rank for long paths,
  and `Long.lean` gives the forbidden grid.
* `World.canvas` (`Extract.lean`): condition on two carriers. The repeated
  wedge now supplies a projection with a replaceable end. A label together
  with either endpoint determines the other in rank, and two simultaneous
  projections with independent inputs over the label recover that label.
  Rank determination need not mean uniqueness.
* `Hinge.lean`, `Cross.lean`, `Wire.lean`: crossing pairs of length-two paths
  gives a block with thirteen independent positions. `Pentagon.lean` and
  `Echo.lean` join copies into the two wings, changing the last point if
  necessary. `Reshoot.lean` rules out a collision inside the final blocks:
  resample the middle three blocks, then recover a label occurring just once
  in a proper prefix, which would bound rank 97 by 96. Finally `Paired.lean`
  and `Stage.lean` give thirty groups of four simultaneous projections
  with the rank needed to contradict the short-path obstruction.
-/

theorem Erdos713.erdos_713.parts.i.disproof : ¬ (type_of% @Erdos713.erdos_713.parts.i) := by
  intro h
  obtain ⟨V, ⟨W⟩⟩ := EP713.world_of_powerLaw h
  exact EP713.world_false W
