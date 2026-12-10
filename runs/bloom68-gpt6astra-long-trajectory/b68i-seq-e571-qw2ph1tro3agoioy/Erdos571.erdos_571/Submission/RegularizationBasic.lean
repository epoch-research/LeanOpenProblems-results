import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Balanced

/-!
# Finite counting and pruning for almost-regularization

All selections in this file are over finite sets. In particular, the weighted
sampling lemma has exact cardinalities and entails no rounding assumptions.
-/

open Finset SimpleGraph

namespace Erdos571.Regularization

variable {V : Type*}

/-- The degree of `v` into a finite set of vertices. -/
noncomputable def degreeIn (G : SimpleGraph V) (s : Finset V) (v : V) : ℕ := by
  classical
  exact (s.filter (G.Adj v)).card

/-- The sum of the internal degrees, i.e. twice the number of induced edges. -/
noncomputable def mass (G : SimpleGraph V) (s : Finset V) : ℕ :=
  ∑ v ∈ s, degreeIn G s v

lemma degreeIn_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (v : V) : degreeIn G s v = (s.filter (G.Adj v)).card := by
  unfold degreeIn
  congr 1
  ext w
  simp

lemma degreeIn_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) :
    degreeIn G s v = ∑ w ∈ s, if G.Adj v w then 1 else 0 := by
  classical
  rw [degreeIn_eq_card_filter]
  exact Finset.card_filter _ _

@[simp] lemma degreeIn_empty (G : SimpleGraph V) (v : V) : degreeIn G ∅ v = 0 := by
  classical
  simp [degreeIn]

@[simp] lemma mass_empty (G : SimpleGraph V) : mass G ∅ = 0 := by
  simp [mass]

lemma degreeIn_mono (G : SimpleGraph V) {s t : Finset V} (h : s ⊆ t) (v : V) :
    degreeIn G s v ≤ degreeIn G t v := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma degreeIn_le_card (G : SimpleGraph V) (s : Finset V) (v : V) :
    degreeIn G s v ≤ s.card := by
  classical
  exact Finset.card_filter_le _ _

lemma sum_degreeIn_comm (G : SimpleGraph V) (s t : Finset V) :
    ∑ v ∈ s, degreeIn G t v = ∑ v ∈ t, degreeIn G s v := by
  classical
  simp_rw [degreeIn_eq_sum]
  rw [Finset.sum_comm]
  simp only [G.adj_comm]

lemma sum_degreeIn_le_mass_union [DecidableEq V] (G : SimpleGraph V) (s t : Finset V) :
    ∑ v ∈ t, degreeIn G s v ≤ mass G (s ∪ t) := by
  classical
  calc
    _ ≤ ∑ v ∈ t, degreeIn G (s ∪ t) v := Finset.sum_le_sum fun v _ ↦
      degreeIn_mono G Finset.subset_union_left v
    _ ≤ mass G (s ∪ t) := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_right (by simp)

lemma mass_mono (G : SimpleGraph V) {s t : Finset V} (h : s ⊆ t) :
    mass G s ≤ mass G t := by
  classical
  exact (Finset.sum_le_sum fun v _ ↦ degreeIn_mono G h v).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h (by simp))

lemma degreeIn_eq_degree_induce (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : s) :
    degreeIn G s v = (G.induce (s : Set V)).degree v := by
  classical
  rw [degreeIn_eq_card_filter, ← G.induce (s : Set V) |>.card_neighborSet_eq_degree,
    ← Fintype.card_coe]
  apply Fintype.card_congr
  exact {
    toFun := fun w ↦ ⟨⟨w, (Finset.mem_filter.mp w.prop).1⟩,
      (Finset.mem_filter.mp w.prop).2⟩
    invFun := fun w ↦ ⟨w.1, Finset.mem_filter.mpr ⟨w.1.prop, w.prop⟩⟩
    left_inv := by intro; rfl
    right_inv := by intro; rfl }

lemma mass_eq_twice_card_edges (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    mass G s = 2 * (G.induce (s : Set V)).edgeFinset.card := by
  classical
  rw [mass, ← (G.induce (s : Set V)).sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro v _
  exact degreeIn_eq_degree_induce G s v

@[simp] lemma degreeIn_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    degreeIn G Finset.univ v = G.degree v := by
  classical
  rw [degreeIn_eq_card_filter]
  simp [← SimpleGraph.neighborFinset_eq_filter]

lemma mass_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    mass G Finset.univ = 2 * G.edgeFinset.card := by
  classical
  simpa [mass] using G.sum_degrees_eq_twice_card_edges

lemma degreeIn_insert [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {s : Finset V} {v : V} (hv : v ∉ s)
    (w : V) : degreeIn G (insert v s) w = degreeIn G s w + if G.Adj w v then 1 else 0 := by
  classical
  simp only [degreeIn_eq_sum, Finset.sum_insert hv, Nat.add_comm]

lemma mass_insert [DecidableEq V] (G : SimpleGraph V) {s : Finset V} {v : V} (hv : v ∉ s) :
    mass G (insert v s) = mass G s + 2 * degreeIn G s v := by
  classical
  simp only [mass, Finset.sum_insert hv, degreeIn_insert G hv, G.irrefl,
    if_false, Nat.add_zero, Finset.sum_add_distrib]
  have h : (∑ w ∈ s, if G.Adj w v then 1 else 0) = degreeIn G s v := by
    simp_rw [G.adj_comm (v := v), degreeIn_eq_sum]
  rw [h]
  omega

lemma mass_erase [DecidableEq V] (G : SimpleGraph V) {s : Finset V} {v : V} (hv : v ∈ s) :
    mass G s = mass G (s.erase v) + 2 * degreeIn G s v := by
  classical
  have hm := mass_insert G (Finset.notMem_erase v s)
  have hd := degreeIn_insert G (Finset.notMem_erase v s) v
  rw [Finset.insert_erase hv] at hm hd
  simpa using hm.trans (congrArg (mass G (s.erase v) + 2 * ·) (by simpa using hd.symm))

lemma degreeIn_sdiff_add [DecidableEq V] (G : SimpleGraph V) {s t : Finset V} (ht : t ⊆ s) (v : V) :
    degreeIn G (s \ t) v + degreeIn G t v = degreeIn G s v := by
  classical
  simp only [degreeIn_eq_sum]
  exact Finset.sum_sdiff ht

/-- Deleting vertices loses at most twice their original degree sum in `mass`.
Equivalently, it loses at most their original degree sum in undirected edges. -/
lemma mass_le_sdiff_add [DecidableEq V] (G : SimpleGraph V) {s t : Finset V} (ht : t ⊆ s) :
    mass G s ≤ mass G (s \ t) + 2 * ∑ v ∈ t, degreeIn G s v := by
  classical
  have hsplit := Finset.sum_sdiff (f := degreeIn G s) ht
  have hinside : (∑ v ∈ s \ t, degreeIn G s v) =
      mass G (s \ t) + ∑ v ∈ s \ t, degreeIn G t v := by
    simp_rw [← degreeIn_sdiff_add G ht, Finset.sum_add_distrib]
    rfl
  have hcross : (∑ v ∈ s \ t, degreeIn G t v) ≤ ∑ v ∈ t, degreeIn G s v := by
    rw [sum_degreeIn_comm]
    exact Finset.sum_le_sum fun v _ ↦ degreeIn_mono G Finset.sdiff_subset v
  change (∑ v ∈ s \ t, degreeIn G s v) + (∑ v ∈ t, degreeIn G s v) = mass G s at hsplit
  omega

/-- An exact-cardinality weighted averaging lemma. It applies to arbitrary real
weights, not just nonnegative ones. -/
lemma exists_subset_card_mul_sum_ge (s : Finset V) (w : V → ℝ) {k : ℕ}
    (hk : k ≤ s.card) :
    ∃ t ⊆ s, t.card = k ∧ (k : ℝ) * (∑ v ∈ s, w v) ≤
      (s.card : ℝ) * (∑ v ∈ t, w v) := by
  classical
  obtain ⟨t₀, ht₀, hcard₀⟩ := Finset.exists_subset_card_eq hk
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image (s.powersetCard k)
    (fun t ↦ ∑ v ∈ t, w v) ⟨t₀, Finset.mem_powersetCard.mpr ⟨ht₀, hcard₀⟩⟩
  obtain ⟨hts, hcard⟩ := Finset.mem_powersetCard.mp ht
  have hswap {a b : V} (ha : a ∈ s \ t) (hb : b ∈ t) : w a ≤ w b := by
    have ha' : a ∉ t.erase b := fun h ↦ (Finset.mem_sdiff.mp ha).2
      (Finset.mem_of_mem_erase h)
    have hu : insert a (t.erase b) ∈ s.powersetCard k := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨Finset.insert_subset (Finset.mem_sdiff.mp ha).1
        (Finset.Subset.trans (Finset.erase_subset _ _) hts), ?_⟩
      rw [Finset.card_insert_of_notMem ha', Finset.card_erase_add_one hb, hcard]
    have h := hmax _ hu
    rw [Finset.sum_insert ha'] at h
    have hb' := Finset.sum_erase_add t w hb
    linarith
  have hsum : (k : ℝ) * (∑ a ∈ s \ t, w a) ≤
      ((s \ t).card : ℝ) * (∑ b ∈ t, w b) := by
    calc
      _ = ∑ a ∈ s \ t, ∑ _b ∈ t, w a := by simp [hcard, Finset.mul_sum]
      _ ≤ ∑ _a ∈ s \ t, ∑ b ∈ t, w b := by
        apply Finset.sum_le_sum
        intro a ha
        exact Finset.sum_le_sum fun b hb ↦ hswap ha hb
      _ = _ := by simp
  have hsplit := Finset.sum_sdiff (f := w) hts
  have hcards : ((s \ t).card : ℝ) + k = s.card := by
    exact_mod_cast (by simpa only [hcard] using
      Finset.card_sdiff_add_card_eq_card hts : (s \ t).card + k = s.card)
  refine ⟨t, hts, hcard, ?_⟩
  rw [← hsplit, mul_add, ← hcards, add_mul]
  linarith

/-- Low-degree pruning with exact loss accounting. Empty output is permitted in
this lemma; a positive retained mass ensures nonempty output in applications. -/
lemma exists_pruned_subset (G : SimpleGraph V) (s : Finset V) {d : ℝ} (hd : 0 ≤ d) :
    ∃ t ⊆ s,
      (mass G s : ℝ) - 2 * d * s.card ≤ mass G t ∧
      ∀ v ∈ t, d ≤ (degreeIn G t v : ℝ) := by
  classical
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image s.powerset
    (fun t ↦ (mass G t : ℝ) - 2 * d * t.card)
    ⟨s, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
  have hts := Finset.mem_powerset.mp ht
  refine ⟨t, hts, ?_, ?_⟩
  · have h := hmax s (Finset.mem_powerset.mpr Finset.Subset.rfl)
    have hnonneg : 0 ≤ 2 * d * t.card := by positivity
    linarith
  · intro v hv
    have h := hmax (t.erase v) (Finset.mem_powerset.mpr
      (Finset.Subset.trans (Finset.erase_subset _ _) hts))
    have hm : (mass G t : ℝ) = mass G (t.erase v) + 2 * (degreeIn G t v : ℝ) := by
      exact_mod_cast mass_erase G hv
    have hc : ((t.erase v).card : ℝ) + 1 = t.card := by
      exact_mod_cast Finset.card_erase_add_one hv
    nlinarith

/-- Real-valued degree sum identity, keeping the factor of two explicit. -/
lemma mass_real_eq_twice_card_edges (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    (mass G s : ℝ) = 2 * ((G.induce (s : Set V)).edgeFinset.card : ℝ) := by
  exact_mod_cast mass_eq_twice_card_edges G s

/-- The minimum degree is at most the average degree. -/
lemma card_mul_minDegree_le_twice_edges [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) * G.minDegree ≤ 2 * (G.edgeFinset.card : ℝ) := by
  have h : Fintype.card V * G.minDegree ≤ 2 * G.edgeFinset.card := by
    calc
      _ = ∑ _v : V, G.minDegree := by simp
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ G.minDegree_le_degree v
      _ = _ := G.sum_degrees_eq_twice_card_edges
  exact_mod_cast h

/-- The average degree is at most the maximum degree. -/
lemma twice_edges_le_card_mul_maxDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) * G.maxDegree := by
  have h : 2 * G.edgeFinset.card ≤ Fintype.card V * G.maxDegree := by
    calc
      _ = ∑ v : V, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _v : V, G.maxDegree := Finset.sum_le_sum fun v _ ↦ G.degree_le_maxDegree v
      _ = _ := by simp
  exact_mod_cast h

end Erdos571.Regularization
