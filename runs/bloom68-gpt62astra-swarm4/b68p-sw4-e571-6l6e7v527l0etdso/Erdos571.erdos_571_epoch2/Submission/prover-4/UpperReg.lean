import Submission.AlmostRegular
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-!
# Upper bounds from almost-regular hosts

To bound the ordinary extremal number it suffices to force a copy in almost-regular graphs
with sufficiently large normalized minimum degree. The threshold may depend on the degree
ratio but not on the order of the host. A maximum-cut argument gives a version in which
forcing is required only on bipartite almost-regular hosts.
-/

namespace Erdos571.Anchor

open SimpleGraph

universe u v
variable {W : Type v}

/-- A uniform upper bound forces containment in any graph with strictly more edges. -/
theorem contains_of_bound {H : SimpleGraph W} {C x : ℝ}
    (h : ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (1 + x))
    {V : Type u} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (he : C * (Fintype.card V : ℝ) ^ (1 + x) < J.edgeFinset.card) : H ⊑ J := by
  apply IsContained.of_extremalNumber_lt_card_edgeFinset
  exact_mod_cast (h (Fintype.card V)).trans_lt he

/-- A uniform `rpow` bound on the extremal number is also an asymptotic upper bound. -/
theorem isBigO_of_bound {H : SimpleGraph W} {C x : ℝ}
    (h : ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (1 + x)) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + x)) := by
  apply Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall ?_)
  intro n
  simpa only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    using h n

/-- If for every degree ratio `K` a large enough normalized minimum degree forces `H`,
then `ex(n,H) ≤ C n^(1+y)` for a single `C > 0` and every `n` (even `n = 0`).
The forcing hypothesis need only hold for hosts in one fixed universe. -/
theorem upper_of_almostRegular (H : SimpleGraph W) (y : ℝ) (hy : 0 < y)
    (hforce : ∀ K : ℕ, 0 < K → ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        c * (Fintype.card V : ℝ) ^ y ≤ G.minDegree →
        G.maxDegree ≤ K * G.minDegree → H ⊑ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (1 + y) := by
  obtain ⟨K, hK, hreg⟩ := Regularization.exists_almostRegular_induce.{u} y hy
  obtain ⟨c, hc, hf⟩ := hforce K hK
  refine ⟨8 * c, by positivity, fun n => ?_⟩
  let V := ULift.{u} (Fin n)
  have hcard : Fintype.card V = n := (Fintype.card_ulift _).trans (Fintype.card_fin n)
  have h₀ : 0 ≤ 8 * c * (n : ℝ) ^ (1 + y) := by positivity
  rw [← hcard] at h₀ ⊢
  apply (extremalNumber_le_iff_of_nonneg (V := V) H h₀).2
  intro G _ hfree
  by_cases hbot : G = ⊥
  · simpa only [edgeFinset_eq_empty.mpr hbot, Finset.card_empty, Nat.cast_zero] using h₀
  obtain ⟨a, _, _⟩ := ne_bot_iff_exists_adj.mp hbot
  have : Nonempty V := ⟨a⟩
  by_contra! he
  obtain ⟨t, ht, hmin, hmax⟩ := hreg V G (8 * c) (by positivity) he.le
  have : Nonempty ↥t := ht.coe_sort
  refine hfree ((hf (G.induce (t : Set V)) ?_ hmax).trans ⟨Copy.induce G _⟩)
  rw [show 8 * c / 8 = c by ring] at hmin
  simpa only [Finset.coe_sort_coe, Fintype.card_coe] using hmin

/-- The Big-O form of `upper_of_almostRegular`. -/
theorem isBigO_of_almostRegular (H : SimpleGraph W) (y : ℝ) (hy : 0 < y)
    (hforce : ∀ K : ℕ, 0 < K → ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        c * (Fintype.card V : ℝ) ^ y ≤ G.minDegree →
        G.maxDegree ≤ K * G.minDegree → H ⊑ G) :
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 + y)) := by
  obtain ⟨_, _, h⟩ := upper_of_almostRegular H y hy hforce
  exact isBigO_of_bound h

/-- A maximum cut of a finite graph retains at least half of the degree at *every* vertex. -/
theorem exists_cut_half_degree {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ s : Finset V, ∀ v, G.degree v ≤ 2 * (G.between (s : Set V) (s : Set V)ᶜ).degree v := by
  classical
  let cut (s : Finset V) := G.between (s : Set V) (s : Set V)ᶜ
  obtain ⟨s, _, hs⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (fun s => (cut s).edgeFinset.card) Finset.univ_nonempty
  refine ⟨s, fun v => ?_⟩
  change G.degree v ≤ 2 * (cut s).degree v
  let t := symmDiff s {v}
  have hv : v ∈ t ↔ v ∉ s := by simp [t, symmDiff_def]
  have hmem (w : V) (hw : w ≠ v) : w ∈ t ↔ w ∈ s := by simp [t, symmDiff_def, hw]
  -- Edges that do not meet `v` are unaffected by flipping its side.
  have hdel : (cut t).deleteIncidenceSet v = (cut s).deleteIncidenceSet v := by
    ext a b
    by_cases ha : a = v <;> by_cases hb : b = v <;>
      simp [deleteIncidenceSet_adj, cut, between_adj, ha, hb, hmem]
  have hcard_eq : ((cut t).deleteIncidenceSet v).edgeFinset.card =
      ((cut s).deleteIncidenceSet v).edgeFinset.card :=
    congrArg Finset.card (edgeFinset_inj.mpr hdel)
  rw [card_edgeFinset_deleteIncidenceSet, card_edgeFinset_deleteIncidenceSet] at hcard_eq
  -- The two cuts partition the neighbors of `v`.
  have hflip : (cut t).neighborFinset v = G.neighborFinset v \ (cut s).neighborFinset v := by
    ext w
    by_cases hw : w = v
    · simp [hw]
    · simp only [Finset.mem_sdiff, mem_neighborFinset, cut, between_adj, Set.mem_compl_iff,
        Finset.mem_coe, hv, hmem w hw]
      tauto
  have hsub : (cut s).neighborFinset v ⊆ G.neighborFinset v := fun w hw =>
    (G.mem_neighborFinset ..).mpr (((cut s).mem_neighborFinset ..).mp hw).1
  have hdeg : (cut t).degree v = G.degree v - (cut s).degree v := by
    rw [← card_neighborFinset_eq_degree, hflip, Finset.card_sdiff_of_subset hsub,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  have hmax := hs t (Finset.mem_univ t)
  have hle := (cut t).degree_le_card_edgeFinset v
  have hle' := (cut s).degree_le_card_edgeFinset v
  omega

/-- It even suffices to force `H` in bipartite almost-regular hosts. A maximum cut loses
at most a factor of two in minimum degree and does not increase maximum degree. -/
theorem upper_of_bipartite_almostRegular (H : SimpleGraph W) (y : ℝ) (hy : 0 < y)
    (hforce : ∀ K : ℕ, 0 < K → ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsBipartite → c * (Fintype.card V : ℝ) ^ y ≤ G.minDegree →
        G.maxDegree ≤ K * G.minDegree → H ⊑ G) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C * (n : ℝ) ^ (1 + y) := by
  apply upper_of_almostRegular.{u} H y hy
  intro K hK
  obtain ⟨c, hc, hf⟩ := hforce (2 * K) (by omega)
  refine ⟨2 * c, by positivity, ?_⟩
  intro V _ _ G _ hlow hratio
  classical
  obtain ⟨s, hs⟩ := exists_cut_half_degree G
  let B := G.between (s : Set V) (s : Set V)ᶜ
  have hle : B ≤ G := between_le
  obtain ⟨v, hv⟩ := B.exists_minimal_degree_vertex
  have hmin : G.minDegree ≤ 2 * B.minDegree := by
    rw [hv]
    exact (G.minDegree_le_degree v).trans (hs v)
  refine (hf B (between_isBipartite disjoint_compl_right) ?_ ?_).mono_right hle
  · have hmin' : (G.minDegree : ℝ) ≤ 2 * (B.minDegree : ℝ) := by exact_mod_cast hmin
    linarith only [hlow, hmin']
  · calc
      B.maxDegree ≤ G.maxDegree := maxDegree_mono hle
      _ ≤ K * G.minDegree := hratio
      _ ≤ K * (2 * B.minDegree) := Nat.mul_le_mul_left K hmin
      _ = 2 * K * B.minDegree := by ac_rfl

end Erdos571.Anchor
