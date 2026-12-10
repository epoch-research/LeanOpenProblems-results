import Submission.Lower.Generic.Presentation

/-!
# Unions of overlapping rooted copies

The incremental balance proof works for cyclic graphs. A newly encountered
nonroot forces every edge incident to it to be new; root collisions are ruled
out by injectivity of each full copy and agreement of the root maps.
-/

noncomputable section

namespace Submission.Lower.Generic

open Erdos571.Rooted Finset
open scoped BigOperators

variable (F : Graph) (c : F.Bicoloring) {I V : Type*}

/-- An edge is ordered by its host part, not by its original incidence label. -/
def copyEdge (f : F.Vertex → V) (e : F.Edge) : V × V :=
  (f (endpoint F c e false), f (endpoint F c e true))

theorem copyEdge_injective (f : F.Vertex → V) (hf : Function.Injective f) :
    Function.Injective (copyEdge F c f) := by
  intro e g h
  apply endpoint_injective F c
  funext s
  cases s
  · exact hf (congrArg Prod.fst h)
  · exact hf (congrArg Prod.snd h)

/-- Distinct nonroot host vertices in a finite collection of rooted copies. -/
def nonrootUnion (f : I → F.Vertex → V) (t : Finset I) : Finset V := by
  classical
  exact t.biUnion fun i => univ.image fun n : F.Nonroot => f i (.inr n)

/-- Distinct (part-oriented) host edges in the same collection. -/
def edgeUnion (f : I → F.Vertex → V) (t : Finset I) : Finset (V × V) := by
  classical
  exact t.biUnion fun i => univ.image (copyEdge F c (f i))

@[simp] theorem mem_nonrootUnion (f : I → F.Vertex → V) (t : Finset I) (v : V) :
    v ∈ nonrootUnion F f t ↔ ∃ i ∈ t, ∃ n : F.Nonroot, f i (.inr n) = v := by
  classical
  simp [nonrootUnion]

@[simp] theorem mem_edgeUnion (f : I → F.Vertex → V) (t : Finset I) (w : V × V) :
    w ∈ edgeUnion F c f t ↔ ∃ i ∈ t, ∃ e : F.Edge, copyEdge F c (f i) e = w := by
  classical
  simp [edgeUnion]

/-- In a new copy, incident edges at vertices not previously seen are new.
This is exactly where excluding nonroot--root collisions is necessary. -/
theorem incident_edge_new (f : I → F.Vertex → V)
    (hinj : ∀ i, Function.Injective (f i))
    (hroot : ∀ i j r, f i (.inl r) = f j (.inl r))
    (t : Finset I) (i : I) (S : Finset F.Nonroot)
    (hS : ∀ n ∈ S, f i (.inr n) ∉ nonrootUnion F f t)
    (e : F.Edge) (he : e ∈ F.incidentEdges S) :
    copyEdge F c (f i) e ∉ edgeUnion F c f t := by
  classical
  intro hedge
  obtain ⟨j, hj, g, hg⟩ := (mem_edgeUnion F c f t _).mp hedge
  have heq (s : Bool) : f i (endpoint F c e s) = f j (endpoint F c g s) := by
    cases s
    · exact (congrArg Prod.fst hg).symm
    · exact (congrArg Prod.snd hg).symm
  have selected : ∃ n ∈ S, ∃ s : Bool, endpoint F c e s = .inr n := by
    rcases (F.mem_incidentEdges S e).mp he with h | h
    · cases hv : F.ends.left e with
      | inl r => simp [hv] at h
      | inr n =>
        exact ⟨n, by simpa [hv] using h, c.side (.inr n),
          hv ▸ endpoint_left F c e⟩
    · cases hv : F.ends.right e with
      | inl r => simp [hv] at h
      | inr n =>
        exact ⟨n, by simpa [hv] using h, c.side (.inr n),
          hv ▸ endpoint_right F c e⟩
  obtain ⟨n, hn, s, hs⟩ := selected
  have hh := heq s
  rw [hs] at hh
  cases hv : endpoint F c g s with
  | inl r =>
    rw [hv, ← hroot i j r] at hh
    cases hinj i hh
  | inr m =>
    apply hS n hn
    exact (mem_nonrootUnion F f t _).mpr ⟨j, hj, m, (hv ▸ hh).symm⟩

/-- **Union balance:** any finite union of injective copies agreeing on roots
satisfies `b*v ≤ a*e`, even when different copies overlap arbitrarily. -/
theorem union_balance (hbal : F.Balanced) (f : I → F.Vertex → V)
    (hinj : ∀ i, Function.Injective (f i))
    (hroot : ∀ i j r, f i (.inl r) = f j (.inl r)) (t : Finset I) :
    F.b * (nonrootUnion F f t).card ≤ F.a * (edgeUnion F c f t).card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [nonrootUnion, edgeUnion]
  | @insert i t hi ih =>
    let S : Finset F.Nonroot := univ.filter fun n => f i (.inr n) ∉ nonrootUnion F f t
    let nv := univ.image fun n : F.Nonroot => f i (.inr n)
    let ne := univ.image (copyEdge F c (f i))
    have hS (n : F.Nonroot) : n ∈ S ↔ f i (.inr n) ∉ nonrootUnion F f t := by
      simp [S]
    have hv : nv \ nonrootUnion F f t = S.image (fun n => f i (.inr n)) := by
      ext v
      simp only [nv, mem_sdiff, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨⟨n, rfl⟩, hn⟩
        exact ⟨n, (hS n).mpr hn, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨⟨n, rfl⟩, (hS n).mp hn⟩
    have hvc : (nv \ nonrootUnion F f t).card = S.card := by
      rw [hv, card_image_of_injective]
      exact (hinj i).comp Sum.inr_injective
    have hsub : (F.incidentEdges S).image (copyEdge F c (f i)) ⊆
        ne \ edgeUnion F c f t := by
      intro w hw
      obtain ⟨e, he, rfl⟩ := mem_image.mp hw
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),
        incident_edge_new F c f hinj hroot t i S (fun n hn => (hS n).mp hn) e he⟩
    have hec : (F.incidentEdges S).card ≤ (ne \ edgeUnion F c f t).card := by
      have h := card_le_card hsub
      rwa [card_image_of_injective _ (copyEdge_injective F c (f i) (hinj i))] at h
    have hvu : (nonrootUnion F f (insert i t)).card =
        (nv \ nonrootUnion F f t).card + (nonrootUnion F f t).card := by
      rw [nonrootUnion, biUnion_insert]
      exact (card_sdiff_add_card nv (nonrootUnion F f t)).symm
    have heu : (edgeUnion F c f (insert i t)).card =
        (ne \ edgeUnion F c f t).card + (edgeUnion F c f t).card := by
      rw [edgeUnion, biUnion_insert]
      exact (card_sdiff_add_card ne (edgeUnion F c f t)).symm
    rw [hvu, heu, hvc, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add ((hbal S).trans (Nat.mul_le_mul_left F.a hec)) ih

/-- The union of `t.card` copies has at most `t.card * b` distinct edges. -/
theorem card_edgeUnion_le (f : I → F.Vertex → V) (t : Finset I) :
    (edgeUnion F c f t).card ≤ t.card * F.b := by
  classical
  calc
    _ ≤ ∑ i ∈ t, (univ.image (copyEdge F c (f i))).card := card_biUnion_le
    _ ≤ ∑ _i ∈ t, F.b := sum_le_sum fun i _ => (card_image_le).trans_eq rfl
    _ = _ := by simp

end Submission.Lower.Generic
