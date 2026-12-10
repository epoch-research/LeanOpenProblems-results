import Submission.StarWindowAtomPartition

/-!
# Exact selected incidences and whole-atom debt

The weight is one or two selected interiors, and the literal original edge
set has exactly twice that selected incidence. Finite edge disjointness then
proves the exact omission ledger. A later host assembly need only identify
its actual remaining selected rows with this original omitted-edge set.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowAtom
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {S : Finset V}

namespace Shape
lemma selected_incidence (a : Shape V) (ha : a.Valid G S) {v : V} (hv : v ∈ S) :
    StarWindow.incidence a.edges v = if v ∈ a.centers then 2 else 0 := by
  have hs (x : V) (hx : x ∉ S) : v ≠ x := fun he => hx (he ▸ hv)
  cases a with
  | one x z y =>
    obtain ⟨hxz, hzy, hx, hz, hy, hxy⟩ := ha
    have he : s(x, z) ≠ s(z, y) := by
      intro he
      rcases Sym2.eq_iff.mp he with he | he
      · exact hxz.ne he.1
      · exact hxy he.1
    by_cases hvz : v = z
    · subst v
      simp [StarWindow.incidence, edges, edgeList, centers, Finset.filter_insert, Finset.filter_singleton,
        he, hxz.ne, hzy.ne, Sym2.mem_iff]
    · simp [StarWindow.incidence, edges, edgeList, centers, Finset.filter_insert, Finset.filter_singleton,
        hvz, hs x hx, hs y hy, Sym2.mem_iff]
  | two x z w y =>
    obtain ⟨hxz, hzw, hwy, hx, hz, hw, hy, hxy⟩ := ha
    have hexz : s(x, z) = s(z, x) := Sym2.eq_swap
    have h1 : s(z, x) ≠ s(z, w) := Ne.symm (middle_ne_spoke hz hw hx)
    have h2 : s(z, x) ≠ s(w, y) := by
      exact fun h => hzw.ne ((spoke_eq_iff hz hw hx hy).mp h).1
    have h3 : s(z, w) ≠ s(w, y) := middle_ne_spoke hz hw hy
    by_cases hvz : v = z
    · subst v
      simp [StarWindow.incidence, edges, edgeList, centers, hexz, Finset.filter_insert, Finset.filter_singleton,
        h1, h2, h3, hzw.ne, hs x hx, hs y hy, Sym2.mem_iff]
    · by_cases hvw : v = w
      · subst v
        simp [StarWindow.incidence, edges, edgeList, centers, hexz, Finset.filter_insert, Finset.filter_singleton,
          h1, h2, h3, hzw.ne.symm, hs x hx, hs y hy, Sym2.mem_iff]
      · simp [StarWindow.incidence, edges, edgeList, centers, hexz, Finset.filter_insert, Finset.filter_singleton,
          hvz, hvw, hs x hx, hs y hy, Sym2.mem_iff]

/-- Exact `incidence = 2*tau`, including four incidences for a two-center atom. -/
theorem sum_selected_incidence (a : Shape V) (ha : a.Valid G S) :
    (∑ v ∈ S, StarWindow.incidence a.edges v) = 2 * a.tau := by
  calc
    _ = ∑ v ∈ S, if v ∈ a.centers then 2 else 0 :=
      Finset.sum_congr rfl fun v hv => a.selected_incidence ha hv
    _ = 2 * (S ∩ a.centers).card := by simp [Finset.sum_ite_mem, Nat.mul_comm]
    _ = 2 * a.tau := by rw [Finset.inter_eq_right.mpr (a.centers_selected ha), a.centers_card ha]
end Shape

lemma incidence_biUnion {I : Type*} [DecidableEq I] (D : Finset I)
    (E : I → Finset (Sym2 V)) (hd : (↑D : Set I).PairwiseDisjoint E) (v : V) :
    StarWindow.incidence (D.biUnion E) v = ∑ i ∈ D, StarWindow.incidence (E i) v := by
  simp only [StarWindow.incidence]
  have hf : (D.biUnion E).filter (fun e => v ∈ e) =
      D.biUnion (fun i => (E i).filter fun e => v ∈ e) := by ext e; simp; aesop
  rw [hf, Finset.card_biUnion]
  intro i hi j hj hne
  exact (hd hi hj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

namespace Partition
variable (P : Partition G S)

/-- The literal original edges of an omitted subfamily. -/
def omittedEdges (D : Finset P.atoms) : Finset (Sym2 V) := D.biUnion fun a => a.val.edges

lemma omitted_disjoint (D : Finset P.atoms) :
    (↑D : Set P.atoms).PairwiseDisjoint (fun a => a.val.edges) := by
  intro a _ b _ hab
  exact P.disjoint a.property b.property (fun he => hab (Subtype.ext he))

/-- Exact omission debt on the original graph, before any host routing. -/
theorem omission_incidence (D : Finset P.atoms) :
    (∑ v ∈ S, StarWindow.incidence (P.omittedEdges D) v) = 2 * P.debt D := by
  simp_rw [omittedEdges, incidence_biUnion D _ (P.omitted_disjoint D)]
  rw [Finset.sum_comm]
  simp_rw [Shape.sum_selected_incidence _ (P.valid _ (Subtype.property _))]
  exact (Finset.mul_sum D _ 2).symm

/-- Any completed first-stage physical system with these exact selected rows
has the same debt. This is an accounting lemma, not a host-assembly oracle. -/
theorem remaining_selected_incidence (D : Finset P.atoms) (G₁ : SimpleGraph V)
    (hrows : ∀ v ∈ S, ∀ w, G₁.Adj v w ↔ s(v, w) ∈ P.omittedEdges D) :
    (∑ v ∈ S, G₁.degree v) = 2 * P.debt D := by
  rw [← P.omission_incidence D]
  apply Finset.sum_congr rfl
  intro v hv
  let f : V → Sym2 V := fun w => s(v, w)
  have hinj : Function.Injective f := by
    intro x y h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1
  have heq : (G₁.neighborFinset v).image f = (P.omittedEdges D).filter fun e => v ∈ e := by
    ext e
    constructor
    · rintro he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨(hrows v hv w).mp ((G₁.mem_neighborFinset _ _).mp hw), by simp [f]⟩
    · intro he
      obtain ⟨heD, hev⟩ := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ x y =>
        have h : v = x ∨ v = y := by simpa only [Sym2.mem_iff] using hev
        rcases h with hx | hy
        · exact Finset.mem_image.mpr ⟨y, (G₁.mem_neighborFinset _ _).mpr
            ((hrows v hv y).mpr (by simpa only [hx] using heD)), by change s(v, y) = s(x, y); rw [hx]⟩
        · exact Finset.mem_image.mpr ⟨x, (G₁.mem_neighborFinset _ _).mpr
            ((hrows v hv x).mpr (by simpa only [hy, Sym2.eq_swap] using heD)),
            by change s(v, x) = s(x, y); rw [hy]; exact Sym2.eq_swap⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective (G₁.neighborFinset v) hinj, heq]
  rfl
end Partition
end StarWindowAtom
