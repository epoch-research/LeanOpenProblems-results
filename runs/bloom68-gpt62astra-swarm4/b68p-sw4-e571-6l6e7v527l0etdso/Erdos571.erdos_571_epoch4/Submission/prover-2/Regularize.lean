import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Reducing an extremal upper bound to bounded maximum degree -/

namespace Erdos571

open SimpleGraph Filter Finset

section

/-- Remove the edges touching `S`, without changing the vertex type. -/
private def isolate {V : Type*} (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ S ∧ y ∉ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ G.irrefl h.1⟩

local instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (isolate G S).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x y ∧ x ∉ S ∧ y ∉ S))

private lemma isolate_le {V : Type*} (G : SimpleGraph V) (S : Finset V) : isolate G S ≤ G :=
  fun _ _ h ↦ h.1

/-- Cover `Fin n` by `k` blocks, using the rows of a rectangle. -/
private lemma exists_blocks (n k : ℕ) (hk : 0 < k) :
    ∃ B : Fin k → Finset (Fin n), (∀ v, ∃ i, v ∈ B i) ∧ ∀ i, #(B i) ≤ n / k + 1 := by
  let d := n / k + 1
  have hd : n ≤ k * d := (Nat.lt_mul_div_succ n hk).le
  let f : Fin n ↪ Fin k × Fin d := (Fin.castLEEmb hd).trans finProdFinEquiv.symm.toEmbedding
  let B := fun i : Fin k ↦ univ.filter fun v : Fin n ↦ (f v).1 = i
  refine ⟨B, fun v ↦ ⟨(f v).1, by simp [B]⟩, fun i ↦ ?_⟩
  have hinj : (↑(B i) : Set (Fin n)).InjOn (fun v ↦ (f v).2) := by
    intro x hx y hy h
    apply f.injective
    exact Prod.ext (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) h
  simpa [d] using card_le_card_of_injOn (fun v ↦ (f v).2) (t := univ) (fun _ _ ↦ mem_univ _) hinj

/-- The high-degree set is small, and isolating it caps the maximum degree. -/
private lemma exists_high_set {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) (hn : 0 < n) (he : 0 < #G.edgeFinset) :
    ∃ S : Finset (Fin n), k * #S ≤ n ∧ n * (isolate G S).maxDegree ≤ 2 * k * #G.edgeFinset := by
  let e := #G.edgeFinset
  let S := univ.filter fun v : Fin n ↦ 2 * k * e < n * G.degree v
  refine ⟨S, ?_, ?_⟩
  · have hsum : #S * (2 * k * e) ≤ n * (2 * e) := calc
      _ = ∑ _v ∈ S, 2 * k * e := by simp
      _ ≤ ∑ v ∈ S, n * G.degree v := sum_le_sum fun v hv ↦ (mem_filter.mp hv).2.le
      _ ≤ ∑ v, n * G.degree v := sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = _ := by rw [← mul_sum, G.sum_degrees_eq_twice_card_edges]
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 * e by dsimp [e]; omega)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hsum
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨v, hv⟩ := (isolate G S).exists_maximal_degree_vertex
    rw [hv]
    by_cases h : v ∈ S
    · have hiso : (isolate G S).IsIsolated v := fun _ hvw ↦ hvw.2.1 h
      simp [hiso.degree_eq_zero]
    · have hlow : n * G.degree v ≤ 2 * k * e := le_of_not_gt fun h' ↦ h (mem_filter.mpr ⟨mem_univ _, h'⟩)
      exact (Nat.mul_le_mul_left n (degree_le_of_le (v := v) (isolate_le G S))).trans hlow

/-- Every edge either survives isolation or is contained in `S` together with one block.
Use the block capturing the most edges to bound the sum over all blocks. -/
private lemma exists_capture {n k : ℕ} (hk : 0 < k) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : ∃ U : Finset (Fin n), #U ≤ #S + (n / k + 1) ∧
      #G.edgeFinset ≤ #(isolate G S).edgeFinset + k * #(G.induce (U : Set (Fin n))).edgeFinset := by
  obtain ⟨B, hcover, hsize⟩ := exists_blocks n k hk
  let U := fun i ↦ S ∪ B i
  let E := fun i ↦ G.edgeFinset.filter fun e ↦ e.toFinset ⊆ U i
  have hcov : G.edgeFinset ⊆ (isolate G S).edgeFinset ∪ univ.biUnion E := by
    rintro ⟨⟨x, y⟩⟩ hxy
    have covering (i : Fin k) (hx : x ∈ U i) (hy : y ∈ U i) : s(x, y) ∈ univ.biUnion E := by
      refine mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hxy, ?_⟩⟩
      simpa [Sym2.toFinset_mk_eq, insert_subset_iff] using And.intro hx hy
    by_cases hx : x ∈ S
    · obtain ⟨i, hy⟩ := hcover y
      exact mem_union_right _ (covering i (mem_union_left _ hx) (mem_union_right _ hy))
    by_cases hy : y ∈ S
    · obtain ⟨i, hx'⟩ := hcover x
      exact mem_union_right _ (covering i (mem_union_right _ hx') (mem_union_left _ hy))
    exact mem_union_left _ (mem_edgeFinset.mpr (show (isolate G S).Adj x y from
      ⟨mem_edgeFinset.mp hxy, hx, hy⟩))
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j ↦ #(E j)) univ_nonempty
  refine ⟨U i, (card_union_le _ _).trans (Nat.add_le_add_left (hsize i) _), ?_⟩
  calc
    _ ≤ _ := card_le_card hcov
    _ ≤ _ := card_union_le _ _
    _ ≤ #(isolate G S).edgeFinset + ∑ j, #(E j) := Nat.add_le_add_left card_biUnion_le _
    _ ≤ #(isolate G S).edgeFinset + ∑ _j : Fin k, #(E i) := by
      exact Nat.add_le_add_left (sum_le_sum hi) _
    _ = _ := by simp [E, card_filter_edgeFinset_toFinset_subset]

/-- Either retain half the edges in a bounded-degree spanning subgraph, or capture a
`1 / (6r)` fraction of the edges on at most `n / r` vertices. -/
private lemma regularize_or_shrink {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (hr : 2 ≤ r) :
    (∃ J : SimpleGraph (Fin n), ∃ _ : DecidableRel J.Adj, J ≤ G ∧
      n * J.maxDegree ≤ 12 * r * #J.edgeFinset ∧ #G.edgeFinset ≤ 2 * #J.edgeFinset) ∨
    ∃ U : Finset (Fin n), #U < n ∧ r * #U ≤ n ∧
      #G.edgeFinset ≤ 6 * r * #(G.induce (U : Set (Fin n))).edgeFinset := by
  by_cases hreg : n * G.maxDegree ≤ 12 * r * #G.edgeFinset
  · exact Or.inl ⟨G, inferInstanceAs (DecidableRel G.Adj), le_rfl, hreg, by omega⟩
  have hmax : G.maxDegree ≤ #G.edgeFinset := G.maxDegree_le_of_forall_degree_le _
    (fun v ↦ G.degree_le_card_edgeFinset v)
  have hn : 3 * r < n := lt_of_not_ge fun h ↦ hreg (Nat.mul_le_mul (by omega) hmax)
  have he : 0 < #G.edgeFinset := by
    by_contra! h
    have h₀ : #G.edgeFinset = 0 := by omega
    have h₁ : G.maxDegree = 0 := by omega
    simp [h₀, h₁] at hreg
  obtain ⟨S, hS, hmax'⟩ := exists_high_set G (3 * r) (by omega) he
  let J := isolate G S
  by_cases hkeep : #G.edgeFinset ≤ 2 * #J.edgeFinset
  · left
    refine ⟨J, inferInstanceAs (DecidableRel J.Adj), isolate_le _ _, hmax'.trans ?_, hkeep⟩
    calc
      2 * (3 * r) * #G.edgeFinset ≤ 2 * (3 * r) * (2 * #J.edgeFinset) := Nat.mul_le_mul_left _ hkeep
      _ = 12 * r * #J.edgeFinset := by ring
  · right
    obtain ⟨U, hU, hcov⟩ := exists_capture (k := 3 * r) (by omega) G S
    have hsize : r * #U ≤ n := by
      have hm := Nat.mul_le_mul_left (3 * r) hU
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at hm
      have hd := Nat.mul_div_le n (3 * r)
      rw [Nat.mul_assoc 3 r (#U)] at hm
      omega
    refine ⟨U, ?_, hsize, ?_⟩
    · have := Nat.mul_le_mul_right (#U) hr
      omega
    · change #G.edgeFinset ≤ #J.edgeFinset + _ at hcov
      rw [show 6 * r = 2 * (3 * r) by omega, Nat.mul_assoc]
      omega

end

private lemma exists_shrink_ratio {u : ℝ} (hu : 0 < u) :
    ∃ r : ℕ, 2 ≤ r ∧ 6 * (r : ℝ) ≤ (r : ℝ) ^ (1 + u) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (max 1 ((6 : ℝ) ^ u⁻¹))
  have hr₁ : (1 : ℝ) < r := (le_max_left _ _).trans_lt hr
  have hr₂ : 1 < r := by exact_mod_cast hr₁
  refine ⟨r, hr₂, ?_⟩
  have hrpow : (6 : ℝ) ≤ (r : ℝ) ^ u := calc
    6 = ((6 : ℝ) ^ u⁻¹) ^ u := (Real.rpow_inv_rpow (by norm_num) hu.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hr.le) hu.le
  rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm (6 : ℝ)]
  exact mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg r)

/-- For a superlinear power, it suffices to bound the edges of forbidden-graph-free graphs
whose maximum degree is at most a constant times their average degree. -/
theorem upper_of_bounded_maxDegree {W : Type*} (H : SimpleGraph W) {u : ℝ} (hu : 0 < u)
    (h : ∀ K : ℝ, 0 < K → ∃ C : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      H.Free G → (n : ℝ) * (G.maxDegree : ℝ) ≤ K * (G.edgeFinset.card : ℝ) →
      (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (1 + u)) :
    Asymptotics.IsBigO atTop (fun n : ℕ ↦ (extremalNumber n H : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + u)) := by
  classical
  obtain ⟨r, hr, hrpow⟩ := exists_shrink_ratio hu
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨C, hC⟩ := h (12 * (r : ℝ)) (by positivity)
  let D := 2 * max C 0
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (le_max_right _ _)
  have hDC : 2 * C ≤ D := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  -- Shrinking by `r` pays for the factor `6r` in the edge count.
  have hscale {m n : ℕ} (hm : r * m ≤ n) :
      (6 * (r : ℝ)) * (m : ℝ) ^ (1 + u) ≤ (n : ℝ) ^ (1 + u) := calc
    _ ≤ (r : ℝ) ^ (1 + u) * (m : ℝ) ^ (1 + u) := mul_le_mul_of_nonneg_right hrpow (by positivity)
    _ = ((r : ℝ) * m) ^ (1 + u) := (Real.mul_rpow (by positivity) (by positivity)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) (by linarith)
  have bound (n : ℕ) : (extremalNumber n H : ℝ) ≤ D * (n : ℝ) ^ (1 + u) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg H (by positivity)]
      intro G _ hG
      simp only [Fintype.card_fin]
      rcases regularize_or_shrink G r hr with ⟨J, inst, hJG, hdeg, he⟩ | ⟨U, hlt, hm, he⟩
      · have hJ := hC n J (fun hc ↦ hG (hc.mono_right hJG)) (by exact_mod_cast hdeg)
        calc
          (#G.edgeFinset : ℝ) ≤ 2 * (#J.edgeFinset : ℝ) := by exact_mod_cast he
          _ ≤ 2 * (C * (n : ℝ) ^ (1 + u)) := mul_le_mul_of_nonneg_left hJ (by norm_num)
          _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hDC (by positivity)
      · let J := G.induce (U : Set (Fin n))
        have hJ : H.Free J := fun hc ↦ hG (hc.trans ⟨Copy.induce G _⟩)
        have hcard : #J.edgeFinset ≤ extremalNumber (#U) H := by
          simpa using card_edgeFinset_le_extremalNumber hJ
        have hsmall : (#J.edgeFinset : ℝ) ≤ D * (#U : ℝ) ^ (1 + u) :=
          (show (#J.edgeFinset : ℝ) ≤ (extremalNumber (#U) H : ℝ) by exact_mod_cast hcard).trans (ih _ hlt)
        calc
          (#G.edgeFinset : ℝ) ≤ (6 * (r : ℝ)) * (#J.edgeFinset : ℝ) := by exact_mod_cast he
          _ ≤ (6 * (r : ℝ)) * (D * (#U : ℝ) ^ (1 + u)) := mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = D * ((6 * (r : ℝ)) * (#U : ℝ) ^ (1 + u)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hscale hm) hD
  refine Asymptotics.isBigO_iff.mpr ⟨D, Eventually.of_forall fun n ↦ ?_⟩
  simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    using bound n

end Erdos571
