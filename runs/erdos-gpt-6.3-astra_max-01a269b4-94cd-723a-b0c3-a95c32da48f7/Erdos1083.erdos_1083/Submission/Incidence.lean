import Submission.Promote
import Submission.Restore
import Submission.Terminal
import Submission.NoBox
import Submission.Peaks

/-! # The incidence bound on a split quadric

## Guide to the proof of `incidence`

In a split space of dimension `2*d+2` we count orthogonal pairs of subspaces
spanned by null vectors. A `Label` at level `a` cuts out a section of projective
dimension `d-a` (see `Label` for the allowed ranks). A regular family has at
most `L^a` members, with at most `L^(a-k)` inside any label at level `k`,
`1 ≤ k < a`. For families of levels `a,b` we prove a bound of order
`L^(a+b-1+ε)`, omitting pairs inside a common maximal null space rich on
both sides. See `Reg`, `Guard` and `Bound` in `Finite`.

### Induction and reduction to an extremal sequence

* `Terminal` treats level one and edges involving containment. We induct on
  `a+b`. The point of allowing labels other than points is to **restore the
  concentration bounds** when passing to a smaller scale `L/D`.
* `Greedy` removes disjoint groups violating a new cap. Promote each group to
  its containing label at level `k < a`. Against a right label `Y`, if the
  carrier is not orthogonal to `Y`, the incident group members lie in a proper
  section, saving one power by the old caps. Otherwise use induction at `k,b`
  and multiply by the maximal group size (`Promote`). `Parity` and `Overlap`
  control newly exceptional maximal null spaces; `Restore` combines the costs.
* If the estimate fails, `Peaks` selects examples nearly maximizing the ratio
  to `L^(a+b-1+ε)` among all smaller scales. Restoration implies that shrinking
  the two endpoint counts to `(L/D)^a` and `(L/D)^b` must reduce the edge count
  by a factor at least `D^(a+b-1+ε)/4` for each fixed `D > 1`, eventually.
  `NoBox` rules out positive edge mass in a pair of fixed orthogonal spaces.

### From cell selection to rank inequalities

`defeat` shows this extremality is impossible. `Generic` and `ChooseGeneric`
select an ultrafilter on (example, edge) which only sees events of positive
relative edge mass, minimizing the transcendence degree of the two endpoints
in the ultrapower. The base field consists of parameters varying with the
example but not the edge. Below, rank means transcendence degree over this base.

Consider a tuple algebraic over the endpoints, of rank `w`, and of ranks at
most `i,j` given the left and right endpoints respectively. `GenericEdge.move`
partitions a transcendence basis of the tuple. Minimality controls mass on
zeros (`Band`), and the number of cells met by each endpoint fiber is bounded
using algebraic sheets (`Sheets`, `MovePartition`). Up to arbitrarily small
exponent losses one can keep a fraction `D^(-w)` of the edges while shrinking
the endpoint counts by factors `D^(w-i)` and `D^(w-j)`.

For `h = w-i-j > 0`, if `w-i ≤ a*h` and `w-j ≤ b*h`, thin the endpoints
further to scale `L/D^h`. This costs at most a total factor
`D^(w + a*h-(w-i) + b*h-(w-j)) = D^((a+b-1)*h)` apart from the small losses,
contradicting extremality. One can also compose moves and mix one-sided ones
(`MoveRules`). `Pressure` records the resulting forbidden rank patterns.

### The remaining geometric cases

`Trial.classify` uses generic projections and independent copies of subspaces
to force, up to swapping, `a ≤ b` and a totally null right label which extends
a fixed core by one dimension. The left label contains this core.

* If both labels are totally null, project along a transverse maximal null
  space. `ArrowRank` gives a tuple of chord data of conditional ranks `< b`
  and `< a`. `Mixed` proves its rank exceeds their sum by replacing one
  endpoint with an independent copy over the data. This is forbidden by
  `Pressure.gain` (`Null`).
* Otherwise both labels extend fixed cores by one dimension (`MakeRidge`).
  A low-rank null extension called a `Bridge` contradicts pressure (`NoBridge`).
  The remaining problem is incidence between a null point and a hyperplane in
  projective dimension `n = a+b`. Orient the form so the normal is negative.
  A cutting by sampled hyperplanes, using the zone of the null quadric, gives
  a move `(w,i,j) = (n-1,0,n-2)` (`Covering`, `Pull`, `ZoneScene`). The key
  exception to control is a cone wholly on the nonpositive side. `ClosedCone`
  rules it out: a bounded Gram decomposition yields a fixed frame in which
  one can construct a bridge. Finally the ordinary partition of the right
  label gives `(n-1,n-2,0)`, and mixing the two moves contradicts extremality
  (`Defeat`).
-/
noncomputable section
namespace Erdos1083.Inc
open Finset Filter
variable {I : Type} [Fintype I] {Q : Form I} {d a b : ℕ} {ε : ℝ}

/-- Collect the costs of promotion at each higher carrier dimension. -/
private lemma prune (sp : Split Q d) (he : 0 < ε)
    (ih : ∀ k, 1 ≤ k → k < a → Bound Q d k b ε) (D : ℝ) (hd : 1 < D) :
    Prune Q d a b ε D := by
  choose! K hK using fun k hk hka => batch_cost sp he hd hk hka (ih k hk hka)
  have hc : 0 ≤ ∑ k ∈ Ico 1 a, K k := sum_nonneg fun k hk =>
    (hK k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2).1.le
  refine ⟨(∑ k ∈ Ico 1 a, K k) + 1,by positivity,?_⟩
  intro L hL A B hA hB T ht hts
  obtain ⟨U,f,g,hU,hr,hb,hcov⟩ := greedy hA ht hts hd hL
  refine ⟨U,hU,hr,?_⟩
  let s := clean Q d a b L A B
  let cuts := fun k => s.filter fun e => e.1 ∈ pack (f k) (g k)
  have sub : (s.filter fun e => e.1 ∈ T \ U) ⊆ (Ico 1 a).biUnion cuts := by
    intro e he
    obtain ⟨he,he'⟩ := mem_filter.mp he
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp (hcov he')
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨he,hx⟩⟩
  have paid : ∑ k ∈ Ico 1 a, count (cuts k) ≤ ∑ k ∈ Ico 1 a, K k * fee L a b ε := by
    apply sum_le_sum
    intro k hk
    obtain ⟨hk,hka⟩ := mem_Ico.mp hk
    exact (hK k hk hka).2 L hL A B (f k) (g k) hA hB (hb k hk hka)
  rw [← sum_mul] at paid
  exact ((cnt_mono sub).trans (cnt_biUnion _ _)).trans (paid.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (fee_pos hA.Lpos ..).le))

private theorem from_restore (sp : Split Q d) (he : 0 < ε) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr : Restore Q d a b ε) : Bound Q d a b ε := by
  apply with_containment sp he
  by_contra hc
  obtain ⟨U,L,A,B,hA,hB,ex,big⟩ := peaks he hr hc
  refine defeat sp ha hb (hA 0).low (hB 0).low ex (Eventually.of_forall ?_)
    (no_box sp U L A B hA hB big)
  intro n e he
  obtain ⟨he,hx,hy⟩ := mem_main.mp he
  obtain ⟨hX,hY,hp,_⟩ := mem_clean.mp he
  exact ⟨(hA n).labels _ hX,(hB n).labels _ hY,hp,hx,hy⟩

/-- Incidences between regular lists of linear sections. The only exclusions
are pairs contained in a maximal null plane rich on both sides. -/
theorem incidence (sp : Split Q d) (he : 0 < ε) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Bound Q d a b ε := by
  suffices ∀ n : ℕ, ∀ i j, i+j=n → 1 ≤ i → 1 ≤ j → Bound Q d i j ε from
    this _ a b rfl ha hb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j e hi hj
    by_cases h : i=1
    · subst i; exact terminal sp he j
    by_cases h' : j=1
    · subst j; exact Bound.swap sp (terminal sp he i)
    apply from_restore sp he (by omega) (by omega)
    exact restore sp he (prune sp he (fun k hk hki => ih (k+j) (by omega) k j rfl hk hj))
      (prune sp he (fun k hk hkj => ih (k+i) (by omega) k i rfl hk hi))

end Erdos1083.Inc
