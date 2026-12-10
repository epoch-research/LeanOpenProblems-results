import Mathlib

/-! # Oriented edge counts at a density-maximizing vertex set

We use `arcs G S S` (twice the number of induced edges), so that the same
count handles degrees and rectangles `H × B`, even when `H` and `B` overlap.
The key small-set estimate is deterministic: cover the other endpoints by
blocks of size at most `H.card`.
-/

namespace Hub.Regular
open Finset SimpleGraph
variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of oriented edges from `S` to `T`, as a real number. -/
abbrev arcs (S T : Finset V) : ℝ := (G.interedges S T).card

/-- Degree into a vertex set in the ambient graph. -/
abbrev degIn (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

lemma arcs_eq_sum (S T : Finset V) : arcs G S T = ∑ v ∈ S, (degIn G T v : ℝ) := by
  simp only [arcs, degIn, interedges_def, card_filter, sum_product, Nat.cast_sum]

lemma arcs_univ [Fintype V] : arcs G univ univ = 2 * (G.edgeFinset.card : ℝ) := by
  have h : (G.interedges univ univ).card = 2 * G.edgeFinset.card := by
    simpa only [interedges_def, univ_product_univ] using G.two_mul_card_edgeFinset.symm
  exact_mod_cast h

/-- Deleting `H` loses at most twice the number of orientations from `H` into `S`. -/
lemma arcs_delete [DecidableEq V] (S H : Finset V) :
    arcs G S S ≤ arcs G (S \ H) (S \ H) + 2 * arcs G H S := by
  let keep := G.interedges (S \ H) (S \ H)
  have h : G.interedges S S ⊆ keep ∪ (G.interedges H S ∪ G.interedges S H) := by
    intro z hz
    obtain ⟨hx,hy,ha⟩ := G.mem_interedges_iff.mp hz
    by_cases h₁ : z.1 ∈ H
    · exact mem_union_right _ (mem_union_left _ (G.mem_interedges_iff.mpr ⟨h₁,hy,ha⟩))
    by_cases h₂ : z.2 ∈ H
    · exact mem_union_right _ (mem_union_right _ (G.mem_interedges_iff.mpr ⟨hx,h₂,ha⟩))
    exact mem_union_left _ (G.mem_interedges_iff.mpr ⟨mem_sdiff.mpr ⟨hx,h₁⟩,mem_sdiff.mpr ⟨hy,h₂⟩,ha⟩)
  have h' := (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _))
  have := G.symm
  have hs : (G.interedges S H).card = (G.interedges H S).card := Rel.card_interedges_comm S H
  rw [hs, ← two_mul] at h'
  exact_mod_cast h'

/-- A maximizing subset for the oriented edge count divided by `|S|^(1+y)`.
A graph with a positive edge count gives a positive maximum at nonempty `S`. -/
lemma exists_max_density [Fintype V] {y : ℝ} (hy : 0 < y) (hm : 0 < arcs G univ univ) :
    ∃ (S : Finset V) (c : ℝ), S.Nonempty ∧ 0 < c ∧
      arcs G S S = c * (S.card : ℝ)^(1+y) ∧
      ∀ T : Finset V, arcs G T T ≤ c * (T.card : ℝ)^(1+y) := by
  classical
  let dens (T : Finset V) := arcs G T T / (T.card : ℝ)^(1+y)
  obtain ⟨S,_,h⟩ := (univ : Finset (Finset V)).exists_max_image dens univ_nonempty
  have hu : (univ : Finset V).Nonempty := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.interedges univ univ).card by exact_mod_cast hm)
    exact ⟨_,(G.mem_interedges_iff.mp hz).1⟩
  have pos (T : Finset V) (hT : T.Nonempty) : 0 < (T.card : ℝ)^(1+y) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hT.card_pos) _
  have hc : 0 < dens S := (div_pos hm (pos _ hu)).trans_le (h _ (mem_univ _))
  have hS : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp [dens, arcs] at hc
    · exact hs
  refine ⟨S,dens S,hS,hc,(div_mul_cancel₀ _ (pos _ hS).ne').symm,?_⟩
  intro T
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [arcs, Real.zero_rpow (show 1 + y ≠ 0 by linarith)]
  · exact (div_le_iff₀ (pos _ hT)).mp (h T (mem_univ _))

/-- Embed a finite set in a rectangle and take its rows. No disjointness of
these blocks is needed for the ensuing upper bound. -/
private lemma block_cover (S : Finset V) {t : ℕ} (ht : 0 < t) :
    ∃ B : Fin (S.card / t + 1) → Finset V, (∀ i, B i ⊆ S) ∧
      (∀ i, (B i).card ≤ t) ∧ ∀ v ∈ S, ∃ i, v ∈ B i := by
  classical
  obtain ⟨e⟩ : Nonempty (S ↪ Fin (S.card / t + 1) × Fin t) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin]
    exact ((Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_succ_self _)).le
  let row (i : Fin (S.card / t + 1)) := univ.filter (fun v : S => (e v).1 = i)
  let B (i : Fin (S.card / t + 1)) := (row i).map (Function.Embedding.subtype (· ∈ S))
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i v hv
    obtain ⟨w, _, rfl⟩ := mem_map.mp hv
    exact w.property
  · intro i
    rw [show (B i).card = (row i).card from card_map _]
    calc
      _ ≤ (univ : Finset (Fin t)).card := by
        apply card_le_card_of_injOn (fun v => (e v).2) (fun _ _ => mem_univ _)
        intro v hv w hw h
        exact e.injective (Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) h)
      _ = _ := by simp
  · intro v hv
    let w : S := ⟨v, hv⟩
    exact ⟨(e w).1, mem_map.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩⟩

/-- If all subsets of `S` satisfy an induced edge bound with constant `c`,
then the orientations leaving a small `H ⊆ S` cost at most `8 c |S| |H|^y`.
This is the step that gains a *positive power* of the relative size of `H`. -/
lemma small_set_bound {S H : Finset V} (hHS : H ⊆ S) {c y : ℝ}
    (hc : 0 ≤ c) (hy : 0 < y) (hy' : y ≤ 1)
    (hmax : ∀ T ⊆ S, arcs G T T ≤ c * (T.card : ℝ)^(1+y)) :
    arcs G H S ≤ 8 * c * S.card * (H.card : ℝ)^y := by
  classical
  rcases H.eq_empty_or_nonempty with rfl | hH
  · simp [arcs, Real.zero_rpow hy.ne']
  let k := S.card / H.card + 1
  obtain ⟨B,hsub,hsize,hcov⟩ := block_cover S hH.card_pos
  have cover : S ⊆ (univ : Finset (Fin k)).biUnion B := by
    intro v hv
    obtain ⟨i,hi⟩ := hcov v hv
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have block (i : Fin k) : arcs G H (B i) ≤ c * (2 * (H.card : ℝ))^(1+y) := calc
    _ ≤ arcs G (H ∪ B i) (H ∪ B i) := Nat.cast_le.mpr (card_le_card
      (G.interedges_mono subset_union_left subset_union_right))
    _ ≤ c * ((H ∪ B i).card : ℝ)^(1+y) := hmax _ (union_subset hHS (hsub i))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc
      apply Real.rpow_le_rpow (by positivity) _ (by linarith)
      exact_mod_cast (card_union_le H (B i)).trans
        ((Nat.add_le_add_left (hsize i) _).trans_eq (two_mul _).symm)
  have count : arcs G H S ≤ ∑ i : Fin k, arcs G H (B i) := by
    have hi := card_le_card (G.interedges_mono (Subset.rfl : H ⊆ H) cover)
    rw [G.interedges_biUnion_right] at hi
    exact_mod_cast hi.trans card_biUnion_le
  have hk : (k : ℝ) * H.card ≤ 2 * S.card := by
    have hk' : k * H.card ≤ 2 * S.card := by
      dsimp [k]; rw [add_mul, one_mul, two_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self ..) (card_le_card hHS)
    exact_mod_cast hk'
  have h₂ : (2 : ℝ)^(1+y) ≤ 4 := calc
    _ ≤ (2 : ℝ)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = _ := by norm_num
  calc
    _ ≤ ∑ i : Fin k, arcs G H (B i) := count
    _ ≤ (k : ℝ) * (c * (2 * (H.card : ℝ))^(1+y)) := by
      simpa using (sum_le_sum (s := (univ : Finset (Fin k))) fun i _ => block i)
    _ = c * (2 : ℝ)^(1+y) * ((k : ℝ) * H.card) * (H.card : ℝ)^y := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _),
        Real.rpow_one_add' (Nat.cast_nonneg _) (by linarith : 1+y ≠ 0)]
      ring
    _ ≤ c * 4 * (2 * S.card) * (H.card : ℝ)^y := by gcongr
    _ = _ := by ring

end Hub.Regular
