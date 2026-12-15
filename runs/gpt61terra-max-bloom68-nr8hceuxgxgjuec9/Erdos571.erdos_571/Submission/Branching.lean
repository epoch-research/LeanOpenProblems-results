import Submission.NormThree

/-!
# Bounding rooted extensions by bounded branching

This file formalizes the reusable counting step: if every next choice has at most
`C` possibilities after a pre, then there are at most `C^a` length-`a`
traces. The graph specialization takes the next choice in the common
neighborhood of `t` distinct vertices determined by the pre.
-/

open Finset
open scoped Classical

namespace E571Branching

variable {V : Type*} [DecidableEq V]

/-- Prefix-closed trace generation, with one admissible choice per step. -/
def traces (candidates : List V → Finset V) : ℕ → Finset (List V)
  | 0 => {[]}
  | n + 1 => (traces candidates n).biUnion fun pre =>
      (candidates pre).image fun x => pre ++ [x]

/-- A uniformly C-branching process has at most C^n traces of length n. -/
theorem card_traces_le_pow (candidates : List V → Finset V) (C n : ℕ)
    (hc : ∀ pre, (candidates pre).card ≤ C) :
    (traces candidates n).card ≤ C^n := by
  induction n with
  | zero => simp [traces]
  | succ n ih =>
    rw [traces, pow_succ]
    calc
      _ ≤ (traces candidates n).card * C := by
        apply Finset.card_biUnion_le_card_mul
        intro pre hp
        exact Finset.card_image_le.trans (hc pre)
      _ ≤ C^n * C := Nat.mul_le_mul_right C ih

/-- Every list whose successive entries are admissible choices is generated. -/
theorem mem_traces_of_prefix_choices (candidates : List V → Finset V) (l : List V)
    (h : ∀ (i : ℕ) (hi : i < l.length), l[i] ∈ candidates (l.take i)) :
    l ∈ traces candidates l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [traces]
  | append_singleton l x ih =>
    have hprefix : ∀ (i : ℕ) (hi : i < l.length), l[i] ∈ candidates (l.take i) := by
      intro i hi
      have hh := h i (by simp; omega)
      rw [List.getElem_append_left hi, List.take_append_of_le_length (by omega)] at hh
      exact hh
    have hlast := h l.length (by simp)
    have hx : x ∈ candidates l := by
      simpa [List.getElem_append_right, List.take_append_of_le_length] using hlast
    simp only [List.length_append, List.length_singleton]
    rw [traces]
    exact Finset.mem_biUnion.mpr ⟨l, ih hprefix, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩

/-- Any finite family of admissible length-n lists has size at most C^n. -/
theorem card_sequences_le_pow (candidates : List V → Finset V) (C n : ℕ)
    (hc : ∀ pre, (candidates pre).card ≤ C) (S : Finset (List V))
    (hlen : ∀ l ∈ S, l.length = n)
    (hchoices : ∀ l ∈ S, ∀ (i : ℕ) (hi : i < l.length),
      l[i] ∈ candidates (l.take i)) : S.card ≤ C^n := by
  have hsub : S ⊆ traces candidates n := by
    intro l hl
    have hh := mem_traces_of_prefix_choices candidates l (hchoices l hl)
    rw [hlen l hl] at hh
    exact hh
  exact (Finset.card_le_card hsub).trans (card_traces_le_pow candidates C n hc)

section Graph
variable [Fintype V]

/-- The common neighborhood of a tuple, as a finite set. -/
noncomputable def commonNeighbors (G : SimpleGraph V) {t : ℕ} (anchors : Fin t → V) : Finset V :=
  Finset.univ.filter fun v => ∀ i, G.Adj (anchors i) v

/-- At each pre, select neighbors of all anchors if the anchors are distinct;
    otherwise there are no candidates. -/
noncomputable def graphCandidates (G : SimpleGraph V) {t : ℕ}
    (anchors : List V → Fin t → V) (pre : List V) : Finset V :=
  if Function.Injective (anchors pre) then commonNeighbors G (anchors pre) else ∅

/-- Graph-specific extension theorem: every admissible list is built by choosing a
    common neighbor of t distinct vertices already determined by its pre. -/
theorem card_rooted_sequences_le_pow (G : SimpleGraph V) (t C n : ℕ)
    (anchors : List V → Fin t → V)
    (hcommon : ∀ r : Fin t → V, Function.Injective r → (commonNeighbors G r).card ≤ C)
    (S : Finset (List V)) (hlen : ∀ l ∈ S, l.length = n)
    (hvalid : ∀ l ∈ S, ∀ (i : ℕ) (hi : i < l.length),
      Function.Injective (anchors (l.take i)) ∧
      ∀ j : Fin t, G.Adj (anchors (l.take i) j) l[i]) : S.card ≤ C^n := by
  refine card_sequences_le_pow (graphCandidates G anchors) C n ?_ S hlen ?_
  · intro pre
    by_cases h : Function.Injective (anchors pre)
    · simpa [graphCandidates, h] using hcommon (anchors pre) h
    · simp [graphCandidates, h]
  · intro l hl i hi
    obtain ⟨hinj, hadj⟩ := hvalid l hl i hi
    simp [graphCandidates, commonNeighbors, hinj, hadj]

end Graph

section NormGraph

open E571NormCore

variable {F : Type*} [Field F] [Fintype F]
variable {L : Type*} [Field L] [Fintype L] [Algebra F L]

/-- Three distinct vertices in the tagged quadratic norm graph have at most two
    common neighbors. This also handles triples mixing the two sides. -/
theorem normGraph_common_three (hdim : Module.finrank F L = 2)
    (r : Fin 3 → TaggedVertex F L) (hr : Function.Injective r) :
    (commonNeighbors (normGraph (F := F) (L := L)) r).card ≤ 2 := by
  classical
  let G := normGraph (F := F) (L := L)
  let S := commonNeighbors G r
  have hadj (i : Fin 3) (v : TaggedVertex F L) (hv : v ∈ S) : G.Adj (r i) v := by
    have hh := (Finset.mem_filter.mp hv).2
    exact hh i
  by_cases hs : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hs
    let ρ (i : Fin 3) : Vertex F L := untag (r i)
    have hρ : Function.Injective ρ := by
      intro i j hij
      apply hr
      exact tag_untag_injective _ _
        (tag_eq_of_common_neighbor _ _ _ (hadj i v₀ hv₀) (hadj j v₀ hv₀)) hij
    have hu : Set.InjOn (untag (F := F) (L := L)) (S : Set (TaggedVertex F L)) := by
      intro v hv w hw hvw
      exact tag_untag_injective v w
        (tag_eq_of_common_neighbor v w (r 0) (hadj 0 v hv).symm (hadj 0 w hw).symm) hvw
    have hS : ∀ v ∈ S.image untag,
        normIncidence (ρ 0) v ∧ normIncidence (ρ 1) v ∧ normIncidence (ρ 2) v := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨incidence_of_adj _ _ (hadj 0 x hx), incidence_of_adj _ _ (hadj 1 x hx),
        incidence_of_adj _ _ (hadj 2 x hx)⟩
    have hh := norm_incidence_common_neighbors hdim (ρ 0) (ρ 1) (ρ 2)
      (hρ.ne (by decide)) (hρ.ne (by decide)) (hρ.ne (by decide)) (S.image untag) hS
    rw [Finset.card_image_of_injOn hu] at hh
    exact hh
  · have hz : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    have hzero : S.card ≤ 2 := by rw [hz]; simp
    exact hzero

/-- A rooted pattern whose ordered vertices each see three distinct earlier
    vertices has at most 2^n realizations in the quadratic norm graph, provided
    its realizations are encoded as length-n lists satisfying `hvalid`. -/
theorem normGraph_rooted_sequences_le_pow (hdim : Module.finrank F L = 2) (n : ℕ)
    (anchors : List (TaggedVertex F L) → Fin 3 → TaggedVertex F L)
    (S : Finset (List (TaggedVertex F L))) (hlen : ∀ l ∈ S, l.length = n)
    (hvalid : ∀ l ∈ S, ∀ (i : ℕ) (hi : i < l.length),
      Function.Injective (anchors (l.take i)) ∧
      ∀ j : Fin 3, (normGraph (F := F) (L := L)).Adj (anchors (l.take i) j) l[i]) :
    S.card ≤ 2^n := by
  apply card_rooted_sequences_le_pow (normGraph (F := F) (L := L)) 3 2 n anchors
      (normGraph_common_three hdim) S hlen hvalid

end NormGraph
end E571Branching
