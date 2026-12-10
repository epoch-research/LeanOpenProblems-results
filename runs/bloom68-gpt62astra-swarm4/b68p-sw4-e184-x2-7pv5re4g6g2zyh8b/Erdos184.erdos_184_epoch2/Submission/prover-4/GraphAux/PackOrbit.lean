import Submission.GraphAux.OrbitSplit
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Packing the orbits of a tour as subgraphs

The permutation acts on the actual unordered edges of a simple graph. A piece uses just the
edges of one orbit and just the labels occurring on that orbit (no isolated vertices are added).
`exists_cycle_decomposition_card_eq` identifies the number of pieces with the number of orbits.

The descent lemmas also show that an even orbit contributes at least two skip-one descents. In a
bipartite graph the two parity classes are separated by the vertex coloring, so this bound applies
to every orbit. `exists_cycle_decomposition_of_bipartite_tour` combines it with orbit splitting.
-/

namespace Erdos184.PackOrbit

open Equiv SimpleGraph OrbitSplit
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
variable (tail : G.edgeSet → V) (σ : Perm G.edgeSet)
variable (hend : ∀ e, s(tail e, tail (σ e)) = e.val)

section Pieces

/-- The unordered edges in one orbit, with their tail labels as the vertex set. -/
def piece (q : Orbit σ) : G.Subgraph where
  verts := {v | ∃ e, orbit σ e = q ∧ tail e = v}
  Adj v w := ∃ e, orbit σ e = q ∧ s(v, w) = e.val
  adj_sub := by
    rintro v w ⟨e, _, he⟩
    exact G.mem_edgeSet.mp (he ▸ e.property)
  edge_vert := by
    rintro v w ⟨e, he, h⟩
    rcases Sym2.eq_iff.mp (h.trans (hend e).symm) with h' | h'
    · exact ⟨e, he, h'.1.symm⟩
    · exact ⟨σ e, (orbit_apply σ e).trans he, h'.1.symm⟩
  symm.symm := by
    rintro v w ⟨e, he, h⟩
    exact ⟨e, he, Sym2.eq_swap.trans h⟩

/-- Each edge belongs to exactly the piece named by its orbit. -/
theorem mem_piece_edgeSet (q : Orbit σ) (e : G.edgeSet) :
    e.val ∈ (piece tail σ hend q).edgeSet ↔ orbit σ e = q := by
  rw [← hend e, Subgraph.mem_edgeSet]
  constructor
  · rintro ⟨f, hf, he⟩
    have h : e = f := Subtype.ext ((hend e).symm.trans he)
    exact h ▸ hf
  · exact fun he ↦ ⟨e, he, hend e⟩

include hend in
/-- Consecutive labels cannot coincide, since their unordered pair is a graph edge. -/
theorem tail_ne_succ (e : G.edgeSet) : tail e ≠ tail (σ e) := by
  have h : s(tail e, tail (σ e)) ∈ G.edgeSet := by rw [hend]; exact e.property
  exact (G.mem_edgeSet.mp h).ne

include hend in
/-- Neither can labels two steps apart coincide: that would traverse one edge twice in
opposite directions. This uses only the endpoint condition, not simplicity of the orbit. -/
theorem tail_ne_succ_succ (e : G.edgeSet) : tail e ≠ tail (σ (σ e)) := by
  intro h
  have he : e = σ e := Subtype.ext <| calc
    e.val = s(tail e, tail (σ e)) := (hend e).symm
    _ = s(tail (σ e), tail (σ (σ e))) := Sym2.eq_iff.mpr (Or.inr ⟨h, rfl⟩)
    _ = _ := hend (σ e)
  exact tail_ne_succ tail σ hend e (congrArg tail he)

private abbrev vertex {q : Orbit σ} (e : G.edgeSet) (he : orbit σ e = q) :
    (piece tail σ hend q).verts := ⟨tail e, e, he, rfl⟩

private theorem orbit_pow (e : G.edgeSet) (n : ℕ) : orbit σ ((σ ^ n) e) = orbit σ e :=
  orbit_eq_iff.mpr (Perm.SameCycle.refl σ e).pow_left

/-- The tail labels appearing in an orbit are connected by the successive tour edges. -/
theorem piece_connected [Finite V] (q : Orbit σ) : (piece tail σ hend q).coe.Connected := by
  obtain ⟨e, he : orbit σ e = q⟩ := Quotient.mk_surjective q
  have reach (n : ℕ) : (piece tail σ hend q).coe.Reachable (vertex tail σ hend e he)
      (vertex tail σ hend ((σ ^ n) e) ((orbit_pow σ e n).trans he)) := by
    induction n with
    | zero => exact Reachable.rfl
    | succ n ih =>
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      exact ⟨(σ ^ n) e, (orbit_pow σ e n).trans he,
        by simpa only [pow_succ', Perm.mul_apply] using hend ((σ ^ n) e)⟩
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨vertex tail σ hend e he, ?_⟩
  rintro ⟨_, f, hf, rfl⟩
  obtain ⟨n, rfl⟩ := (orbit_eq_iff.mp (he.trans hf.symm)).exists_nat_pow_eq
  exact reach n

private theorem orbit_pred (e : G.edgeSet) : orbit σ (σ.symm e) = orbit σ e := by
  simpa only [apply_symm_apply] using (orbit_apply σ (σ.symm e)).symm

private theorem piece_adj_iff (hinj : OrbitInjective tail σ) {q : Orbit σ}
    (e : G.edgeSet) (he : orbit σ e = q) (v : V) :
    (piece tail σ hend q).Adj (tail e) v ↔ v = tail (σ e) ∨ v = tail (σ.symm e) := by
  constructor
  · rintro ⟨f, hf, hv⟩
    rcases Sym2.eq_iff.mp (hv.trans (hend f).symm) with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · have h : e = f := hinj (orbit_eq_iff.mp (he.trans hf.symm)) hl
      exact Or.inl (h ▸ hr)
    · have h : e = σ f := hinj (orbit_eq_iff.mp (he.trans ((orbit_apply σ f).trans hf).symm)) hl
      exact Or.inr (by rwa [h, σ.symm_apply_apply])
  · rintro (rfl | rfl)
    · exact ⟨e, he, hend e⟩
    · exact ⟨σ.symm e, (orbit_pred σ e).trans he,
        Sym2.eq_swap.trans (by simpa only [apply_symm_apply] using hend (σ.symm e))⟩

/-- With no repeated label on the orbit, the only two neighbors of a label are its
successor and its predecessor. They are distinct because this is a permutation of edges. -/
theorem piece_regular (hinj : OrbitInjective tail σ) (q : Orbit σ)
    [(piece tail σ hend q).coe.LocallyFinite] :
    (piece tail σ hend q).coe.IsRegularOfDegree 2 := by
  rintro ⟨_, e, he, rfl⟩
  let v := vertex tail σ hend e he
  let next := vertex tail σ hend (σ e) ((orbit_apply σ e).trans he)
  let prev := vertex tail σ hend (σ.symm e) ((orbit_pred σ e).trans he)
  have ne : next ≠ prev := by
    intro h
    have h' : tail (σ.symm e) = tail (σ e) := congrArg Subtype.val h.symm
    exact tail_ne_succ_succ tail σ hend (σ.symm e) (by simpa only [apply_symm_apply] using h')
  have neighbors : (piece tail σ hend q).coe.neighborFinset v = {next, prev} := by
    ext w
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    simp only [Subtype.ext_iff, v, next, prev, vertex, Subgraph.coe_adj]
    exact piece_adj_iff tail σ hend hinj e he w.val
  rw [degree]
  exact (congrArg Finset.card neighbors).trans (Finset.card_pair ne)

/-- Distinct orbits yield distinct subgraphs: an edge representing an orbit distinguishes it. -/
theorem piece_injective : Function.Injective (piece tail σ hend) := by
  intro q r h
  obtain ⟨e, he : orbit σ e = q⟩ := Quotient.mk_surjective q
  have hq := (mem_piece_edgeSet tail σ hend q e).mpr he
  rw [h, mem_piece_edgeSet] at hq
  exact he.symm.trans hq

include hend

/-- A tour whose tail labels are injective on each orbit yields a decomposition into cycles,
with exactly one cycle subgraph per orbit. The empty edge set is allowed. The local `Fintype`
instances for degrees may be supplied by the caller or obtained from finiteness of `V`. -/
theorem exists_cycle_decomposition_card_eq [Finite V]
    [∀ H : G.Subgraph, H.coe.LocallyFinite]
    (hinj : OrbitInjective tail σ) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card = cycleCount σ := by
  let := Fintype.ofFinite (Orbit σ)
  let D := Finset.univ.image (piece tail σ hend)
  have mem_D (H : G.Subgraph) : H ∈ D ↔ ∃ q, piece tail σ hend q = H := by simp [D]
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨q, rfl⟩ := (mem_D H).mp hH
    exact ⟨piece_connected tail σ hend q, piece_regular tail σ hend hinj q⟩
  · intro H hH K hK hne
    obtain ⟨q, rfl⟩ := (mem_D H).mp hH
    obtain ⟨r, rfl⟩ := (mem_D K).mp hK
    apply Set.disjoint_left.mpr
    intro a haq har
    let e : G.edgeSet := ⟨a, (piece tail σ hend q).edgeSet_subset haq⟩
    have hq := (mem_piece_edgeSet tail σ hend q e).mp haq
    have hr := (mem_piece_edgeSet tail σ hend r e).mp har
    exact hne (congrArg (piece tail σ hend) (hq.symm.trans hr))
  · apply Set.Subset.antisymm (Set.iUnion₂_subset fun H _ ↦ H.edgeSet_subset)
    intro a ha
    let e : G.edgeSet := ⟨a, ha⟩
    exact Set.mem_iUnion₂_of_mem ((mem_D _).mpr ⟨orbit σ e, rfl⟩)
      ((mem_piece_edgeSet tail σ hend (orbit σ e) e).mpr rfl)
  · exact (Finset.card_image_of_injective _ (piece_injective tail σ hend)).trans
      (Finset.card_univ.trans Nat.card_eq_fintype_card.symm)

/-- The orbit packing with the cardinality bound in inequality form. -/
theorem exists_cycle_decomposition [Fintype V] (hinj : OrbitInjective tail σ) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card ≤ cycleCount σ := by
  obtain ⟨D, hcyc, hdec, hcard⟩ := exists_cycle_decomposition_card_eq tail σ hend hinj
  exact ⟨D, hcyc, hdec, hcard.le⟩

end Pieces

section Descents

variable {α β : Type*} [Fintype α] [LinearOrder β]

/-- A dart with maximal label on a two-step orbit is a descent, provided two steps always
change the label. -/
private theorem exists_descent_sameCycle_sq (label : α → β) (π : Perm α)
    (hne : ∀ x, label x ≠ label (π (π x))) (x : α) :
    ∃ a, (π ^ 2).SameCycle x a ∧ a ∈ descentSet label π := by
  let S := Finset.univ.filter ((π ^ 2).SameCycle x)
  have mem (a : α) : a ∈ S ↔ (π ^ 2).SameCycle x a := by simp [S]
  obtain ⟨a, ha, hmax⟩ := S.exists_max_image label ⟨x, (mem x).mpr (Perm.SameCycle.refl _ x)⟩
  have hc := (mem a).mp ha
  have hs : π (π a) ∈ S :=
    (mem _).mpr (by simpa only [pow_two, Perm.mul_apply] using hc.apply_right)
  exact ⟨a, hc, mem_descentSet.mpr (lt_of_le_of_ne (hmax _ hs) (hne a).symm)⟩

private theorem two_le_card_orbit_descents_of_sep (label : α → β) (π : Perm α)
    (hne : ∀ x, label x ≠ label (π (π x))) (x : α) (hsep : ¬ (π ^ 2).SameCycle x (π x)) :
    2 ≤ ((descentSet label π).filter fun a ↦ orbit π a = orbit π x).card := by
  obtain ⟨a, ha, hda⟩ := exists_descent_sameCycle_sq label π hne x
  obtain ⟨b, hb, hdb⟩ := exists_descent_sameCycle_sq label π hne (π x)
  apply Finset.one_lt_card.mpr
  refine ⟨a, Finset.mem_filter.mpr ⟨hda, orbit_eq_iff.mpr ha.of_pow.symm⟩, b,
    Finset.mem_filter.mpr ⟨hdb, (orbit_eq_iff.mpr hb.of_pow.symm).trans (orbit_apply π x)⟩, ?_⟩
  rintro rfl
  exact hsep (ha.trans hb.symm)

private theorem not_sameCycle_sq_of_even (π : Perm α) (x : α)
    (heven : Even (Function.minimalPeriod π x)) : ¬ (π ^ 2).SameCycle x (π x) := by
  intro hc
  obtain ⟨k, hk⟩ := hc.symm.exists_nat_pow_eq
  have hp : Function.IsPeriodicPt π (2 * k + 1) x := by
    change (⇑π)^[2 * k + 1] x = x
    rw [π.iterate_eq_pow, pow_succ, Perm.mul_apply, pow_mul]
    exact hk
  have := (even_iff_two_dvd.mp heven).trans hp.minimalPeriod_dvd
  omega

/-- Each even-length orbit contains at least two skip-one descents, one from each of its
parity classes. The length of the orbit of `x` is its least positive return time. -/
theorem two_le_card_orbit_descents_of_even (label : α → β) (π : Perm α)
    (hne : ∀ x, label x ≠ label (π (π x))) (x : α) (heven : Even (Function.minimalPeriod π x)) :
    2 ≤ ((descentSet label π).filter fun a ↦ orbit π a = orbit π x).card :=
  two_le_card_orbit_descents_of_sep label π hne x (not_sameCycle_sq_of_even π x heven)

private theorem two_mul_cycleCount_le_descents_of_sep (label : α → β) (π : Perm α)
    (hne : ∀ x, label x ≠ label (π (π x))) (hsep : ∀ x, ¬ (π ^ 2).SameCycle x (π x)) :
    2 * cycleCount π ≤ descents label π := by
  let := Fintype.ofFinite (Orbit π)
  calc
    2 * cycleCount π = ∑ _ : Orbit π, 2 := by
      simp [cycleCount, Nat.card_eq_fintype_card, Nat.mul_comm]
    _ ≤ ∑ q : Orbit π, ((descentSet label π).filter fun a ↦ orbit π a = q).card := by
      apply Finset.sum_le_sum
      intro q _
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
      exact two_le_card_orbit_descents_of_sep label π hne x (hsep x)
    _ = descents label π :=
      (Finset.card_eq_sum_card_fiberwise (f := orbit π) fun _ _ ↦ Finset.mem_univ _).symm

/-- In a permutation with only even-length orbits, the skip-one descent count is at least
twice the orbit count, provided skip-one labels are distinct. -/
theorem two_mul_cycleCount_le_descents_of_even (label : α → β) (π : Perm α)
    (hne : ∀ x, label x ≠ label (π (π x))) (heven : ∀ x, Even (Function.minimalPeriod π x)) :
    2 * cycleCount π ≤ descents label π :=
  two_mul_cycleCount_le_descents_of_sep label π hne fun x ↦ not_sameCycle_sq_of_even π x (heven x)

end Descents

include hend in
/-- In a bipartite graph the two parity classes on a tour have different colors. Thus a tour
has at least two skip-one descents per orbit, even before refining it to simple orbits. -/
theorem two_mul_cycleCount_le_descents_of_bipartite [LinearOrder V] [Fintype G.edgeSet]
    (hbip : G.IsBipartite) : 2 * cycleCount σ ≤ descents tail σ := by
  obtain ⟨c⟩ := hbip
  let color (e : G.edgeSet) := c (tail e)
  have diff (e : G.edgeSet) : color e ≠ color (σ e) := by
    apply c.valid
    rw [← G.mem_edgeSet, hend]
    exact e.property
  have step (e : G.edgeSet) : color ((σ ^ 2) e) = color e := by
    rw [pow_two, Perm.mul_apply]
    have := diff e
    have := diff (σ e)
    omega
  apply two_mul_cycleCount_le_descents_of_sep tail σ (tail_ne_succ_succ tail σ hend)
  intro e hc
  obtain ⟨n, hn⟩ := hc.exists_nat_pow_eq
  have eq (k : ℕ) : color (((σ ^ 2) ^ k) e) = color e := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Perm.mul_apply, step, ih]
  exact diff e (hn ▸ (eq n).symm)

include hend in
/-- Split any bipartite tour into vertex-simple orbits and pack them. The number of pieces
plus the *original* number of orbits is at most the original skip-one descent count. -/
theorem exists_cycle_decomposition_of_bipartite_tour [LinearOrder V] [Finite V] [Fintype G.edgeSet]
    [∀ H : G.Subgraph, H.coe.LocallyFinite]
    (hbip : G.IsBipartite) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card + cycleCount σ ≤ descents tail σ := by
  obtain ⟨τ, hhead, _, hinj, _, hpot⟩ := exists_orbitwise_injective tail σ
  have hτ (e) : s(tail e, tail (τ e)) = e.val := by rw [hhead, hend]
  obtain ⟨D, hcyc, hdec, hcard⟩ := exists_cycle_decomposition_card_eq tail τ hτ hinj
  have hlow := two_mul_cycleCount_le_descents_of_bipartite tail τ hτ hbip
  exact ⟨D, hcyc, hdec, by omega⟩

end Erdos184.PackOrbit
