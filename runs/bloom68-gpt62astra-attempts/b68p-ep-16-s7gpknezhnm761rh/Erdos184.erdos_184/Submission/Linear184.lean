import Submission.Global184
import Submission.Smooth184
import Submission.Paint184
import Submission.Rough184
import Submission.Hubs184
import Submission.Ready184
import Submission.Sketch184
import Submission.Links184
import Submission.Returns184
import Submission.Close184

/-!
# Linear cycle-or-edge partitions

`peel` is a one-sided packing lemma. In a patch of order `N` it covers all
edges at a positive fraction of a specified set of high-degree vertices. It
does not need to partition the whole patch.

* Split at sparse cuts to obtain expanding clusters containing many specified
  vertices. Smooth the distribution of two-edge links between clusters,
  isolating exceptional vertices and treating some ports as singleton nodes.
* Color a small fraction of core vertices active. The other colors supply two
  palettes for return paths. Partition non-reserved edges at active vertices
  into single edges and simple paths, organized as two-edge excursions.
* Choose a conceptual neighbor at each excursion to obtain a walk in the
  network of nodes. Cut over-demanded excursions and trim overloaded ends;
  the bipartite repair in `Ready184` keeps all edges covered at many active
  vertices. Shorten the network walks to simple paths before allocating ports.
* Realize network hops by edge-disjoint physical links using a fractional
  independent transversal. Route the gaps within clusters, using reserved
  arms at the active ends and a palette avoided by the original path. This
  closes each retained path into a single simple cycle.

All scale thresholds are uniform in the graph. The global reduction either
removes a cycle paid for by a summable degree potential, or finds by endpoint
rotation a patch to which `peel` (or the bounded-order singleton construction)
applies. The latter step charges its pieces to vertices that can now be
retired permanently. Both budgets are linear in the original vertex count.
-/
namespace EG184
universe u

theorem peel : Peel.{u} := by
  classical
  obtain ⟨t₀, split⟩ := cut_splitting.{u}
  obtain ⟨t₁, smooth⟩ := smooth_exists.{u}
  obtain ⟨t₂, paint⟩ := painted_exists.{u}
  obtain ⟨t₃, fans⟩ := fans_exists.{u}
  obtain ⟨t₄, rough⟩ := rough_exists.{u}
  obtain ⟨t₅, hubs⟩ := hubs_exists.{u}
  obtain ⟨t₆, ready⟩ := ready_exists.{u}
  obtain ⟨t₇, sketch⟩ := sketch_exists.{u}
  obtain ⟨t₈, links⟩ := links_exists.{u}
  obtain ⟨t₉, returns⟩ := returns_exists.{u}
  refine ⟨10^22, t₀+t₁+t₂+t₃+t₄+t₅+t₆+t₇+t₈+t₉, by decide, ?_⟩
  intro V _ t U S E ht lo hi onE ssub many hd
  obtain ⟨cl,sub,disj,few,hex,cover⟩ := split t U S E (by omega) lo hi onE ssub many hd
  let J : Scene V t := {
    U, S, E, cl, lo, hi, onE, ssub, sub, disj, few, cover
    large := fun c hc => (hex c hc).2.1
    expand := fun c hc => (Router.expands_iff ..).mpr (hex c hc).2.2 }
  obtain ⟨B⟩ := smooth (by omega) J
  obtain ⟨P⟩ := paint (by omega) J B
  obtain ⟨F⟩ := fans (by omega) J B P
  obtain ⟨D⟩ := rough (by omega) F
  obtain ⟨H⟩ := hubs (by omega) D
  obtain ⟨D'⟩ := ready (by omega) D H
  obtain ⟨R⟩ := sketch (by omega) D'
  obtain ⟨L⟩ := links (by omega) R
  obtain ⟨Q⟩ := returns (by omega) R L
  exact close_patch Q

/-- The mixed linear partition in the unordered-edge representation. -/
theorem linear : ∃ K : ℕ, ∀ {V : Type u} [Fintype V] (U : Finset V) (E : Finset (Sym2 V)),
    On E U → ∃ D, Packing D E ∧ used D = E ∧ D.length ≤ K * U.card := linear_of_peel peel
end EG184
