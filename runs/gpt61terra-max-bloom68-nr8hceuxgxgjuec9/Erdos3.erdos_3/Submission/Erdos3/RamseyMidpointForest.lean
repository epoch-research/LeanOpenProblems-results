import Submission.Erdos3.HighDegreeReduction
import Mathlib

/-!
# Finite midpoint-star packing and an explicit 4-AP-free forest

The generic greedy-coloring and maximal-packing arguments are proved below,
followed by their specialization to 3-term arithmetic progressions. In
particular `Erdos3ForestStar.one_step_star_packing` gives the nontrivial
finite q-star packing and its explicit bound on the remainder.

This file does not import `Submission.Spec` and assumes neither of the
conjecture's declarations. It does not prove Bloom--Sisask's estimate or the
infinite growing-forest theorem. The iterated finite packing and conditional
extremal equivalence are separately checked in `RamseyMidpointIteration`;
the infinite growing-parameter argument is discussed as ordinary mathematics
in `/workspace/erdos3_ramsey_midpoint_forest_research.md`.
-/
namespace Erdos3ForestColoring

/-- Edges present in V and incident with v. -/
def incident {α : Type*} [DecidableEq α] (E : Finset (Finset α))
    (V : Finset α) (v : α) : Finset (Finset α) :=
  E.filter (fun e => e ⊆ V ∧ v ∈ e)

/-- A hereditary incidence bound admits a greedy proper hypergraph coloring. -/
theorem greedy_hypergraph_coloring {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (D : ℕ)
    (hedge : ∀ e ∈ E, 2 ≤ e.card) (V : Finset α)
    (hlow : ∀ W : Finset α, W ⊆ V → W.Nonempty →
      ∃ v ∈ W, (incident E W v).card ≤ D) :
    ∃ c : α → Fin (D+1), ∀ e ∈ E, e ⊆ V →
      ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b := by
  classical
  have main : ∀ V : Finset α,
      (∀ W : Finset α, W ⊆ V → W.Nonempty →
        ∃ v ∈ W, (incident E W v).card ≤ D) →
      ∃ c : α → Fin (D+1), ∀ e ∈ E, e ⊆ V →
        ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b := by
    intro V
    induction V using Finset.strongInduction with
    | H V ih =>
      intro hlowV
      by_cases hne : V.Nonempty
      · obtain ⟨v, hv, hdeg⟩ := hlowV V (by rfl) hne
        have hlowErase : ∀ W : Finset α, W ⊆ V.erase v → W.Nonempty →
            ∃ z ∈ W, (incident E W z).card ≤ D := by
          intro W hWV hW
          exact hlowV W (hWV.trans (Finset.erase_subset v V)) hW
        obtain ⟨c, hc⟩ := ih (V.erase v) (Finset.erase_ssubset hv) hlowErase
        have hex : ∀ e ∈ incident E V v, ∃ y ∈ e, y ≠ v := by
          intro e he
          have heE : e ∈ E := (Finset.mem_filter.mp he).1
          have hcard : 1 < e.card := by have := hedge e heE; omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
          by_cases hav : a = v
          · refine ⟨b, hb, ?_⟩
            intro hbv
            apply hab
            rw [hav, hbv]
          · exact ⟨a, ha, hav⟩
        let w : Finset α → α := fun e =>
          if h : ∃ y ∈ e, y ≠ v then Classical.choose h else v
        have hw : ∀ e ∈ incident E V v, w e ∈ e ∧ w e ≠ v := by
          intro e he
          dsimp [w]
          rw [dif_pos (hex e he)]
          exact Classical.choose_spec (hex e he)
        let bad : Finset (Fin (D+1)) := (incident E V v).image (fun e => c (w e))
        have hbad : bad.card ≤ D := (Finset.card_image_le).trans hdeg
        have hlt : bad.card < (Finset.univ : Finset (Fin (D+1))).card := by
          simpa using Nat.lt_succ_of_le hbad
        obtain ⟨new, _, hnew⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        let c' : α → Fin (D+1) := fun x => if x = v then new else c x
        refine ⟨c', ?_⟩
        intro e he hsub
        by_cases hve : v ∈ e
        · have heinc : e ∈ incident E V v := by
            exact Finset.mem_filter.mpr ⟨he, hsub, hve⟩
          refine ⟨v, hve, w e, (hw e heinc).1, ?_⟩
          have hneq : new ≠ c (w e) := by
            intro hn
            apply hnew
            apply Finset.mem_image.mpr
            exact ⟨e, heinc, hn.symm⟩
          simpa [c', (hw e heinc).2] using hneq
        · have hsub' : e ⊆ V.erase v := by
            intro x hx
            apply Finset.mem_erase.mpr
            refine ⟨?_, hsub hx⟩
            intro hxv
            apply hve
            simpa [hxv] using hx
          obtain ⟨a, ha, b, hb, hab⟩ := hc e he hsub'
          have hav : a ≠ v := (Finset.mem_erase.mp (hsub' ha)).1
          have hbv : b ≠ v := (Finset.mem_erase.mp (hsub' hb)).1
          exact ⟨a, ha, b, hb, by simpa [c', hav, hbv] using hab⟩
      · have hv0 : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
        intro e he hsub
        have he0 : e = ∅ := Finset.subset_empty.mp (by simpa [hv0] using hsub)
        have hcard := hedge e he
        simp [he0] at hcard
  exact main V hlow



open scoped BigOperators

/-- Edges induced by a set of vertices. -/
def induced {α : Type*} [DecidableEq α] (E : Finset (Finset α))
    (V : Finset α) : Finset (Finset α) := E.filter (fun e => e ⊆ V)

/-- The incidence handshaking formula for finite hypergraphs. -/
theorem incidence_sum {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (V : Finset α) :
    (∑ v ∈ V, (incident E V v).card) = ∑ e ∈ induced E V, e.card := by
  classical
  have hrow (v : α) : (incident E V v).card =
      ∑ e ∈ E, if e ⊆ V ∧ v ∈ e then (1:ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp [incident]
  calc
    _ = ∑ v ∈ V, ∑ e ∈ E, if e ⊆ V ∧ v ∈ e then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      exact hrow v
    _ = ∑ e ∈ E, ∑ v ∈ V, if e ⊆ V ∧ v ∈ e then (1:ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ e ∈ E, if e ⊆ V then e.card else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases hsub : e ⊆ V
      · simp only [hsub, true_and, if_true]
        rw [← Finset.sum_filter]
        have hfilter : V.filter (fun v => v ∈ e) = e := by
          ext v
          simp only [Finset.mem_filter]
          constructor
          · exact And.right
          · intro hv
            exact ⟨hsub hv, hv⟩
        simp [hfilter]
      · simp [hsub]
    _ = ∑ e ∈ induced E V, e.card := by
      rw [induced, Finset.sum_filter]

/-- In a 3-uniform induced hypergraph, average degree is three times edge count. -/
theorem incidence_sum_three {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (V : Finset α)
    (hthree : ∀ e ∈ E, e.card = 3) :
    (∑ v ∈ V, (incident E V v).card) = 3 * (induced E V).card := by
  rw [incidence_sum]
  calc
    _ = ∑ _e ∈ induced E V, 3 := by
      apply Finset.sum_congr rfl
      intro e he
      exact hthree e (Finset.mem_filter.mp he).1
    _ = 3 * (induced E V).card := by simp [Nat.mul_comm]

/-- Assign each edge a vertex in the edge. Bounded center fibers bound its
induced edge count, uniformly in all vertex subsets. -/
theorem induced_card_of_center_fibers {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (V W : Finset α) (center : Finset α → α)
    (s : ℕ) (hWV : W ⊆ V)
    (hc : ∀ e ∈ E, center e ∈ e)
    (hdeg : ∀ v ∈ V, (E.filter (fun e => center e = v)).card ≤ s) :
    (induced E W).card ≤ s * W.card := by
  classical
  have hmap : ∀ e ∈ induced E W, center e ∈ W := by
    intro e he
    obtain ⟨heE, heW⟩ := Finset.mem_filter.mp he
    exact heW (hc e heE)
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := induced E W) (t := W) (g := center) hmap (fun _ => (1:ℕ))
  have heq : (induced E W).card =
      ∑ v ∈ W, ((induced E W).filter (fun e => center e = v)).card := by
    simpa using hfiber.symm
  calc
    _ = _ := heq
    _ ≤ ∑ _v ∈ W, s := by
      apply Finset.sum_le_sum
      intro v hv
      have hsubset : ((induced E W).filter (fun e => center e = v)) ⊆
          (E.filter (fun e => center e = v)) := by
        intro e he
        obtain ⟨hE, hv⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE).1, hv⟩
      exact (Finset.card_le_card hsubset).trans (hdeg v (hWV hv))
    _ = s * W.card := by simp [Nat.mul_comm]

/-- A 3-uniform hypergraph with at most s edges per center is (3s+1)-colorable. -/
theorem bounded_centers_coloring {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (V : Finset α) (center : Finset α → α)
    (s : ℕ) (hthree : ∀ e ∈ E, e.card = 3)
    (hc : ∀ e ∈ E, center e ∈ e)
    (hdeg : ∀ v ∈ V, (E.filter (fun e => center e = v)).card ≤ s) :
    ∃ c : α → Fin (3*s+1), ∀ e ∈ E, e ⊆ V →
      ∃ a ∈ e, ∃ b ∈ e, c a ≠ c b := by
  apply greedy_hypergraph_coloring E (3*s) (V := V)
  · intro e he
    rw [hthree e he]
    decide
  · intro W hWV hW
    have hcount := induced_card_of_center_fibers E V W center s hWV hc hdeg
    have hsum : (∑ v ∈ W, (incident E W v).card) ≤ ∑ _v ∈ W, 3*s := by
      rw [incidence_sum_three E W hthree]
      simp only [Finset.sum_const, nsmul_eq_mul]
      have h := Nat.mul_le_mul_left 3 hcount
      nlinarith
    exact Finset.exists_le_of_sum_le hW hsum



/-- Bounded-center 3-uniform hypergraphs have at most `(3s+1) r` vertices
when every induced independent set has size at most r. -/
theorem bounded_centers_card {α : Type*} [DecidableEq α]
    (E : Finset (Finset α)) (V : Finset α) (center : Finset α → α)
    (s r : ℕ) (hthree : ∀ e ∈ E, e.card = 3)
    (hc : ∀ e ∈ E, center e ∈ e)
    (hdeg : ∀ v ∈ V, (E.filter (fun e => center e = v)).card ≤ s)
    (hind : ∀ W : Finset α, W ⊆ V →
      (∀ e ∈ E, ¬ e ⊆ W) → W.card ≤ r) :
    V.card ≤ (3*s+1)*r := by
  classical
  obtain ⟨c, hcolor⟩ := bounded_centers_coloring E V center s hthree hc hdeg
  let fiber : Fin (3*s+1) → Finset α := fun i => V.filter (fun v => c v = i)
  have hfiber (i : Fin (3*s+1)) : (fiber i).card ≤ r := by
    apply hind (fiber i) (Finset.filter_subset _ _)
    intro e he heW
    have heV : e ⊆ V := heW.trans (Finset.filter_subset _ _)
    obtain ⟨a, ha, b, hb, hab⟩ := hcolor e he heV
    have hai : c a = i := (Finset.mem_filter.mp (heW ha)).2
    have hbi : c b = i := (Finset.mem_filter.mp (heW hb)).2
    exact hab (hai.trans hbi.symm)
  have hsum : (∑ i : Fin (3*s+1), (fiber i).card) = V.card := by
    simpa [fiber] using (Finset.sum_fiberwise V c (fun _ => (1:ℕ)))
  calc
    V.card = ∑ i : Fin (3*s+1), (fiber i).card := hsum.symm
    _ ≤ ∑ _i : Fin (3*s+1), r := by
      apply Finset.sum_le_sum
      intro i hi
      exact hfiber i
    _ = (3*s+1)*r := by simp

end Erdos3ForestColoring

open scoped BigOperators

namespace Erdos3ForestPacking

/-- Maximal matching, proved for arbitrary nonempty finite hyperedges. -/
theorem maximal_disjoint_packing {α : Type*} [DecidableEq α]
    (F : Finset α) (E : Finset (Finset α))
    (hne : ∀ e ∈ E, e.Nonempty) :
    ∃ M : Finset (Finset α), M ⊆ E ∧
      (M : Set (Finset α)).PairwiseDisjoint id ∧
      ∀ e ∈ E, ¬ e ⊆ F \ M.biUnion id := by
  classical
  let C : Finset (Finset (Finset α)) := E.powerset.filter
    (fun M => (M : Set (Finset α)).PairwiseDisjoint id)
  have hC : (∅ : Finset (Finset α)) ∈ C := by simp [C]
  obtain ⟨M, hMC, hmax⟩ := Finset.exists_max_image C (fun M => M.card) ⟨∅, hC⟩
  have hsub : M ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hMC).1
  have hpair : (M : Set (Finset α)).PairwiseDisjoint id := (Finset.mem_filter.mp hMC).2
  refine ⟨M, hsub, hpair, ?_⟩
  intro e he hremain
  have hdis : ∀ f ∈ M, Disjoint e f := by
    intro f hf
    apply Finset.disjoint_left.mpr
    intro x hxe hxf
    have hxnot : x ∉ M.biUnion id := (Finset.mem_sdiff.mp (hremain hxe)).2
    apply hxnot
    exact Finset.mem_biUnion.mpr ⟨f, hf, hxf⟩
  have henot : e ∉ M := by
    intro heM
    obtain ⟨x, hx⟩ := hne e he
    exact Finset.disjoint_left.mp (hdis e heM) hx hx
  have hp' : ((insert e M : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id := by
    rw [Finset.coe_insert]
    apply hpair.insert_of_notMem
    · simpa using henot
    · intro f hf
      exact hdis f hf
  have hsub' : insert e M ⊆ E := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact he
    · exact hsub hf
  have hins : insert e M ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hsub', hp'⟩
  have hbad := hmax (insert e M) hins
  rw [Finset.card_insert_of_notMem henot] at hbad
  omega

/-- Disjoint b-element hyperedges have total cardinality exactly b times their number. -/
theorem disjoint_uniform_union_card {α : Type*} [DecidableEq α]
    (M : Finset (Finset α)) (b : ℕ)
    (hpair : (M : Set (Finset α)).PairwiseDisjoint id)
    (hsize : ∀ e ∈ M, e.card = b) :
    (M.biUnion id).card = b * M.card := by
  calc
    _ = ∑ e ∈ M, e.card := Finset.card_biUnion hpair
    _ = ∑ _e ∈ M, b := by
      apply Finset.sum_congr rfl
      intro e he
      exact hsize e he
    _ = b * M.card := by simp [Nat.mul_comm]

end Erdos3ForestPacking

/-! A bounded-center sparse 3AP lemma. Does not import the specification. -/

namespace Erdos3ForestAP

open Erdos3Reduction
open Erdos3HighDegree
open Erdos3ForestColoring
open scoped BigOperators

/-- The 3AP with first two terms a < b. -/
def apTriple (a b : ℕ) : Finset ℕ := {a, b, b + (b-a)}

/-- All nontrivial 3APs in a finite set, represented by their three vertices. -/
def apEdges (F : Finset ℕ) : Finset (Finset ℕ) :=
  (threeAPPairs F).image (fun p => apTriple p.1 p.2)

/-- The true midpoint of an arithmetic-progression triple. -/
def edgeMidpoint (e : Finset ℕ) : ℕ := (∑ x ∈ e, x) / 3

lemma triple_properties {F : Finset ℕ} {a b : ℕ}
    (h : (a,b) ∈ threeAPPairs F) :
    (apTriple a b).card = 3 ∧ apTriple a b ⊆ F ∧ edgeMidpoint (apTriple a b) = b := by
  obtain ⟨hprod, hab, hc⟩ := Finset.mem_filter.mp h
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
  have hbc : b < b + (b-a) := by omega
  have hac : a < b + (b-a) := lt_trans hab hbc
  have hbcne : b ≠ b + (b-a) := ne_of_lt hbc
  have hcbe : b + (b-a) ≠ b := hbcne.symm
  have hnotA : a ∉ ({b, b+(b-a)} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne_of_lt hab, ne_of_lt hac⟩
  have hnotB : b ∉ ({b+(b-a)} : Finset ℕ) := by
    simpa using hbcne
  have hs : (∑ x ∈ apTriple a b, x) = a + b + (b+(b-a)) := by
    unfold apTriple
    rw [Finset.sum_insert hnotA, Finset.sum_insert hnotB, Finset.sum_singleton]
    omega
  have hthree : a + b + (b+(b-a)) = 3*b := by omega
  constructor
  · unfold apTriple
    rw [Finset.card_insert_of_notMem hnotA, Finset.card_insert_of_notMem hnotB,
      Finset.card_singleton]
  constructor
  · intro x hx
    simp only [apTriple, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · simp [edgeMidpoint, hs, hthree]

lemma edges_three (F : Finset ℕ) : ∀ e ∈ apEdges F, e.card = 3 := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  exact (triple_properties hp).1

lemma edges_midpoint_mem (F : Finset ℕ) : ∀ e ∈ apEdges F, edgeMidpoint e ∈ e := by
  intro e he
  obtain ⟨⟨a,b⟩, hp, rfl⟩ := Finset.mem_image.mp he
  rw [(triple_properties hp).2.2]
  simp [apTriple]

lemma edges_subset (F : Finset ℕ) : ∀ e ∈ apEdges F, e ⊆ F := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  exact (triple_properties hp).2.1

/-- Every progression in W is an edge of the ambient F. -/
lemma independent_implies_three_free {F W : Finset ℕ} (hsub : W ⊆ F)
    (hind : ∀ e ∈ apEdges F, ¬ e ⊆ W) : ¬ standardAP (W : Set ℕ) 3 := by
  rintro ⟨a, d, hd, hm⟩
  have h0 : a ∈ W := by simpa using hm 0 (by decide)
  have h1 : a+d ∈ W := by simpa using hm 1 (by decide)
  have h2 : a+2*d ∈ W := by simpa using hm 2 (by decide)
  have hp : (a,a+d) ∈ threeAPPairs F :=
    threeAPPairs_of_ap F a d hd (hsub h0) (hsub h1) (hsub h2)
  let e := apTriple a (a+d)
  have he : e ∈ apEdges F := Finset.mem_image.mpr ⟨(a,a+d), hp, rfl⟩
  have heW : e ⊆ W := by
    intro x hx
    have hnum : a+d+(a+d-a) = a+2*d := by omega
    simp only [e, apTriple, hnum, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  exact hind e he heW

/-- Number of distinct 3APs centered at x in the original finite set. -/
def centerDegree (F : Finset ℕ) (x : ℕ) : ℕ :=
  ((apEdges F).filter (fun e => edgeMidpoint e = x)).card

/-- If each center supports at most s distinct 3APs, finitely many 3AP-free
colors suffice, giving the uniform cardinality bound used for a q-star-free
remainder. -/
theorem center_sparse_card (F : Finset ℕ) (N s : ℕ)
    (hF : F ⊆ Finset.Icc 1 N)
    (hdeg : ∀ x ∈ F, centerDegree F x ≤ s) :
    F.card ≤ (3*s+1) * Harmonic.extremal 3 N := by
  apply bounded_centers_card (apEdges F) F edgeMidpoint s (Harmonic.extremal 3 N)
    (edges_three F) (edges_midpoint_mem F) hdeg
  intro W hWF hWfree
  exact Harmonic.card_le_extremal W 3 N (hWF.trans hF)
    (independent_implies_three_free hWF hWfree)



/-- The positive common differences of the 3APs centered at x. -/
def centerGaps (F : Finset ℕ) (x : ℕ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (fun d => x-d ∈ F ∧ x+d ∈ F)

/-- The triple in F determined by its center and common difference. -/
def gapEdge (x d : ℕ) : Finset ℕ := apTriple (x-d) x

lemma gap_in_center_fiber {F : Finset ℕ} {x d : ℕ} (hx : x ∈ F)
    (hd : d ∈ centerGaps F x) :
    gapEdge x d ∈ (apEdges F).filter (fun e => edgeMidpoint e = x) := by
  obtain ⟨hI, hleft, hright⟩ := Finset.mem_filter.mp hd
  have hdb := Finset.mem_Icc.mp hI
  have hdpos : 0 < d := by omega
  have heq1 : x-d+d = x := by omega
  have heq2 : x-d+2*d = x+d := by omega
  have hp := threeAPPairs_of_ap F (x-d) d hdpos hleft (by rwa [heq1]) (by rwa [heq2])
  have hp' : (x-d,x) ∈ threeAPPairs F := by simpa [heq1] using hp
  have hem : gapEdge x d ∈ apEdges F :=
    Finset.mem_image.mpr ⟨(x-d,x), hp', rfl⟩
  exact Finset.mem_filter.mpr ⟨hem, (triple_properties hp').2.2⟩

lemma gapEdge_inj_on {F : Finset ℕ} {x : ℕ} :
    Set.InjOn (gapEdge x) (centerGaps F x : Set ℕ) := by
  intro d hd e he heq
  have hdI := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
  have heI := Finset.mem_Icc.mp (Finset.mem_filter.mp he).1
  have hxmem : x-d ∈ gapEdge x d := by simp [gapEdge, apTriple]
  rw [heq] at hxmem
  simp only [gapEdge, apTriple, Finset.mem_insert, Finset.mem_singleton] at hxmem
  rcases hxmem with h | h | h <;> omega

lemma center_fiber_gap_image {F : Finset ℕ} {x : ℕ} (hx : x ∈ F) :
    (apEdges F).filter (fun e => edgeMidpoint e = x) =
      (centerGaps F x).image (gapEdge x) := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hmid⟩ := Finset.mem_filter.mp he
    obtain ⟨⟨a,b⟩, hp, rfl⟩ := Finset.mem_image.mp he
    have hbx : b = x := by simpa [(triple_properties hp).2.2] using hmid
    subst b
    obtain ⟨hprod, hax, hright⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha, _⟩ := Finset.mem_product.mp hprod
    let d := x-a
    have hdI : d ∈ Finset.Icc 1 x := by
      apply Finset.mem_Icc.mpr
      dsimp [d]
      omega
    have heq : x-d = a := by dsimp [d]; omega
    have hd : d ∈ centerGaps F x := by
      apply Finset.mem_filter.mpr
      refine ⟨hdI, ?_, ?_⟩
      · simpa [heq] using ha
      · simpa [d] using hright
    apply Finset.mem_image.mpr
    refine ⟨d, hd, ?_⟩
    simp [gapEdge, heq]
  · intro he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    exact gap_in_center_fiber hx hd

/-- The two natural definitions of 3AP-center degree agree. -/
theorem centerDegree_eq_card_gaps {F : Finset ℕ} {x : ℕ} (hx : x ∈ F) :
    centerDegree F x = (centerGaps F x).card := by
  rw [centerDegree, center_fiber_gap_image hx]
  exact Finset.card_image_iff.mpr gapEdge_inj_on

/-- A q-star is a center with at least q distinct positive 3AP gaps. -/
def hasQStar (F : Finset ℕ) (q : ℕ) : Prop :=
  ∃ x ∈ F, q ≤ (centerGaps F x).card

/-- A set with no q-star has a uniformly bounded 3AP-free coloring cost. -/
theorem no_q_star_card (F : Finset ℕ) (N q : ℕ)
    (hq : 1 ≤ q) (hF : F ⊆ Finset.Icc 1 N)
    (hno : ¬ hasQStar F q) :
    F.card ≤ (3*q-2) * Harmonic.extremal 3 N := by
  have hdeg : ∀ x ∈ F, centerDegree F x ≤ q-1 := by
    intro x hx
    rw [centerDegree_eq_card_gaps hx]
    have hlt : (centerGaps F x).card < q := by
      by_contra h
      apply hno
      exact ⟨x, hx, by omega⟩
    omega
  have h := center_sparse_card F N (q-1) hF hdeg
  have hfactor : 3*(q-1)+1 = 3*q-2 := by omega
  rwa [hfactor] at h

end Erdos3ForestAP

/-! Finite q-star packing. No specification or external asymptotic theorem. -/
namespace Erdos3ForestStar

open Erdos3Reduction
open Erdos3ForestAP
open Erdos3ForestPacking

/-- The center and the two endpoints of each selected gap. -/
def starSet (x : ℕ) (D : Finset ℕ) : Finset ℕ :=
  insert x (D.image (fun d => x-d) ∪ D.image (fun d => x+d))

lemma starSet_subset {F D : Finset ℕ} {x : ℕ} (hx : x ∈ F)
    (hD : D ⊆ centerGaps F x) : starSet x D ⊆ F := by
  intro n hn
  simp only [starSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hn
  rcases hn with rfl | ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · exact hx
  · exact (Finset.mem_filter.mp (hD hd)).2.1
  · exact (Finset.mem_filter.mp (hD hd)).2.2

lemma starSet_card {D : Finset ℕ} {x : ℕ}
    (hD : ∀ d ∈ D, 1 ≤ d ∧ d ≤ x) :
    (starSet x D).card = 2 * D.card + 1 := by
  have hminus : Set.InjOn (fun d : ℕ => x-d) (D : Set ℕ) := by
    intro a ha b hb hab
    change x-a = x-b at hab
    have ha' := hD a ha
    have hb' := hD b hb
    omega
  have hplus : Set.InjOn (fun d : ℕ => x+d) (D : Set ℕ) := by
    intro a ha b hb hab
    change x+a = x+b at hab
    omega
  have hleft : (D.image (fun d => x-d)).card = D.card := Finset.card_image_iff.mpr hminus
  have hright : (D.image (fun d => x+d)).card = D.card := Finset.card_image_iff.mpr hplus
  have hdis : Disjoint (D.image (fun d => x-d)) (D.image (fun d => x+d)) := by
    apply Finset.disjoint_left.mpr
    intro n hn hn'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hn'
    have ha' := hD a ha
    have hb' := hD b hb
    omega
  have hxnot : x ∉ (D.image (fun d => x-d) ∪ D.image (fun d => x+d)) := by
    intro hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
      have ha' := hD a ha
      omega
    · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp h
      have ha' := hD a ha
      omega
  unfold starSet
  rw [Finset.card_insert_of_notMem hxnot, Finset.card_union_of_disjoint hdis, hleft, hright]
  omega

lemma centerGaps_mono {F R : Finset ℕ} (h : R ⊆ F) (x : ℕ) :
    centerGaps R x ⊆ centerGaps F x := by
  intro d hd
  obtain ⟨hI, hl, hr⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨hI, h hl, h hr⟩

/-- All q-stars whose vertices are contained in the given finite set. -/
noncomputable def qStars (F : Finset ℕ) (q : ℕ) : Finset (Finset ℕ) := by
  classical
  exact F.powerset.filter (fun S =>
    ∃ x ∈ F, ∃ D : Finset ℕ, D ⊆ centerGaps F x ∧ D.card = q ∧ S = starSet x D)

lemma qStars_subset {F S : Finset ℕ} {q : ℕ} (hS : S ∈ qStars F q) : S ⊆ F := by
  exact Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1

lemma qStars_card {F S : Finset ℕ} {q : ℕ} (hS : S ∈ qStars F q) :
    S.card = 2*q+1 := by
  obtain ⟨_, x, hx, D, hD, hcard, rfl⟩ := Finset.mem_filter.mp hS
  have hDb : ∀ d ∈ D, 1 ≤ d ∧ d ≤ x := by
    intro d hd
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp (hD hd)).1
  rw [starSet_card hDb, hcard]

/-- A q-star inside a subset produces a member of the original star family. -/
lemma qStar_of_subset {F R : Finset ℕ} {q : ℕ} (hRF : R ⊆ F)
    (hstar : hasQStar R q) : ∃ S ∈ qStars F q, S ⊆ R := by
  obtain ⟨x, hx, hq⟩ := hstar
  obtain ⟨D, hD, hcard⟩ := Finset.exists_subset_card_eq hq
  let S := starSet x D
  have hSR : S ⊆ R := starSet_subset hx hD
  have hSF : S ⊆ F := hSR.trans hRF
  have hDF : D ⊆ centerGaps F x := hD.trans (centerGaps_mono hRF x)
  refine ⟨S, ?_, hSR⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_powerset.mpr hSF, x, hRF hx, D, hDF, hcard, rfl⟩

/-- One maximal q-star packing covers all but at most `(3q-2) r_3(N)`
vertices, with the exact disjoint cardinality partition. -/
theorem one_step_star_packing (F : Finset ℕ) (N q : ℕ)
    (hq : 1 ≤ q) (hF : F ⊆ Finset.Icc 1 N) :
    ∃ M : Finset (Finset ℕ), M ⊆ qStars F q ∧
      (M : Set (Finset ℕ)).PairwiseDisjoint id ∧
      (∀ S ∈ M, S.card = 2*q+1 ∧ S ⊆ F) ∧
      ¬ hasQStar (F \ M.biUnion id) q ∧
      (F \ M.biUnion id).card ≤ (3*q-2) * Harmonic.extremal 3 N ∧
      F.card = (2*q+1)*M.card + (F \ M.biUnion id).card := by
  have hne : ∀ S ∈ qStars F q, S.Nonempty := by
    intro S hS
    apply Finset.card_pos.mp
    rw [qStars_card hS]
    omega
  obtain ⟨M, hM, hpair, hmax⟩ := maximal_disjoint_packing F (qStars F q) hne
  have hstars : ∀ S ∈ M, S.card = 2*q+1 ∧ S ⊆ F := by
    intro S hS
    exact ⟨qStars_card (hM hS), qStars_subset (hM hS)⟩
  have hno : ¬ hasQStar (F \ M.biUnion id) q := by
    intro hstar
    obtain ⟨S, hS, hSR⟩ := qStar_of_subset (Finset.sdiff_subset) hstar
    exact hmax S hS hSR
  have hrbound : (F \ M.biUnion id).card ≤ (3*q-2) * Harmonic.extremal 3 N :=
    no_q_star_card _ N q hq (Finset.sdiff_subset.trans hF) hno
  have hUsub : M.biUnion id ⊆ F := by
    apply Finset.biUnion_subset.mpr
    intro S hS
    exact (hstars S hS).2
  have hUcard : (M.biUnion id).card = (2*q+1)*M.card :=
    disjoint_uniform_union_card M (2*q+1) hpair (fun S hS => (hstars S hS).1)
  have hpart := Finset.card_sdiff_add_card_eq_card hUsub
  refine ⟨M, hM, hpair, hstars, hno, hrbound, ?_⟩
  omega

end Erdos3ForestStar

/-!
# Finite checks for disjoint midpoint-forest research

This file does not import the specification, or assume either of its admitted
statements. It checks the iterative cardinal bookkeeping and a concrete
4AP-free, two-level proper 2-star tree. The general forest-packing theorem and
Bloom--Sisask estimate are not asserted here.
-/

open scoped BigOperators

namespace Erdos3ForestWitness

open Erdos3Reduction

/-- Iterating an exact or upper-bounded b-ary peeling recurrence. -/
theorem iterative_card_bound (b e : ℕ) (r : ℕ → ℕ)
    (hstep : ∀ i, r i ≤ b * r (i+1) + e) (t : ℕ) :
    r 0 ≤ b^t * r t + e * ∑ i ∈ Finset.range t, b^i := by
  induction t with
  | zero => simp
  | succ t ih =>
      calc
        r 0 ≤ b^t * r t + e * ∑ i ∈ Finset.range t, b^i := ih
        _ ≤ b^t * (b * r (t+1) + e) + e * ∑ i ∈ Finset.range t, b^i := by
          gcongr
          exact hstep t
        _ = b^(t+1) * r (t+1) + e * ∑ i ∈ Finset.range (t+1), b^i := by
          rw [Finset.sum_range_succ, pow_succ]
          ring

/-- A two-gap star with its middle vertex retained. -/
def star2 (x d e : ℕ) : Finset ℕ := {x-d, x+d, x-e, x+e, x}

/-- Five possible words in a pair of base-5 digits, centered at 11_5. -/
def digitStar : Finset ℕ := {1, 5, 6, 7, 11}

/-- Explicit leaves of a proper two-level 2-star tree. -/
def leaves : Finset ℕ :=
  (digitStar.product digitStar).image (fun z => 625 + z.1 + 25 * z.2)

/-- Its level-one centers. -/
def centers : Finset ℕ := digitStar.image (fun z => 625 + 6 + 25*z)

set_option maxRecDepth 8192 in
theorem leaves_card : leaves.card = 25 := by decide

set_option maxRecDepth 8192 in
theorem centers_eq : centers = {656, 756, 781, 806, 906} := by decide

theorem root_star : star2 781 25 125 = centers := by
  rw [centers_eq]
  decide

set_option maxRecDepth 8192 in
theorem leaves_in_one_dyadic_shell : leaves ⊆ Finset.Ico 512 1024 := by decide

theorem center_has_five_distinct_children {x : ℕ} (hx : x ∈ centers) :
    (star2 x 1 5).card = 5 ∧ star2 x 1 5 ⊆ leaves := by
  rw [centers_eq] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 8192 in
theorem leaves_are_exact_union : centers.biUnion (fun x => star2 x 1 5) = leaves := by
  decide

/-- No two level-one centers share a child. -/
def childOverlapPairs : Finset (ℕ × ℕ) :=
  (centers.product centers).filter (fun z =>
    z.1 ≠ z.2 ∧ ¬ Disjoint (star2 z.1 1 5) (star2 z.2 1 5))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem childOverlapPairs_empty : childOverlapPairs = ∅ := by decide

theorem children_pairwise_disjoint :
    (centers : Set ℕ).PairwiseDisjoint (fun x => star2 x 1 5) := by
  intro x hx y hy hxy
  by_contra hdis
  have hp : (x,y) ∈ childOverlapPairs := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hxy, hdis⟩
  rw [childOverlapPairs_empty] at hp
  exact Finset.notMem_empty _ hp

/-- Finite 4AP witnesses indexed by the first two terms. -/
def fourAPPairs (F : Finset ℕ) : Finset (ℕ × ℕ) :=
  (F.product F).filter (fun z =>
    z.1 < z.2 ∧ z.2 + (z.2-z.1) ∈ F ∧ z.2 + 2*(z.2-z.1) ∈ F)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem leaves_have_no_four_ap_pair : fourAPPairs leaves = ∅ := by decide

/-- The explicit 25-point, two-level 2-star forest is genuinely 4AP-free. -/
theorem leaves_four_free : ¬ standardAP (leaves : Set ℕ) 4 := by
  rintro ⟨a, d, hd, hm⟩
  have h0 : a ∈ leaves := by simpa using hm 0 (by decide)
  have h1 : a+d ∈ leaves := by simpa using hm 1 (by decide)
  have h2 : a+2*d ∈ leaves := by simpa using hm 2 (by decide)
  have h3 : a+3*d ∈ leaves := by simpa using hm 3 (by decide)
  have hp : (a,a+d) ∈ fourAPPairs leaves := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨h0,h1⟩, by omega, ?_, ?_⟩
    · have heq : a+d + (a+d-a) = a+2*d := by omega
      rwa [heq]
    · have heq : a+d + 2*(a+d-a) = a+3*d := by omega
      rwa [heq]
  rw [leaves_have_no_four_ap_pair] at hp
  exact Finset.notMem_empty _ hp


end Erdos3ForestWitness

#print axioms Erdos3ForestColoring.greedy_hypergraph_coloring
#print axioms Erdos3ForestColoring.incidence_sum_three
#print axioms Erdos3ForestColoring.bounded_centers_card
#print axioms Erdos3ForestPacking.maximal_disjoint_packing
#print axioms Erdos3ForestPacking.disjoint_uniform_union_card
#print axioms Erdos3ForestAP.triple_properties
#print axioms Erdos3ForestAP.centerDegree_eq_card_gaps
#print axioms Erdos3ForestAP.no_q_star_card
#print axioms Erdos3ForestStar.starSet_card
#print axioms Erdos3ForestStar.one_step_star_packing
#print axioms Erdos3ForestWitness.iterative_card_bound
#print axioms Erdos3ForestWitness.root_star
#print axioms Erdos3ForestWitness.leaves_card
#print axioms Erdos3ForestWitness.leaves_in_one_dyadic_shell
#print axioms Erdos3ForestWitness.center_has_five_distinct_children
#print axioms Erdos3ForestWitness.children_pairwise_disjoint
#print axioms Erdos3ForestWitness.leaves_are_exact_union
#print axioms Erdos3ForestWitness.leaves_four_free
