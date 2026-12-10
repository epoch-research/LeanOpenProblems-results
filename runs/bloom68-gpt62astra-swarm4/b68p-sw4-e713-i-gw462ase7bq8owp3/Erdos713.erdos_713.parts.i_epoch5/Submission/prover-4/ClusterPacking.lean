import Submission.ClusterDefs

/-! # Packing a cleaned family of candidate bags

A bound on the overlaps of the common neighborhoods gives a first-moment bound at
one vertex. This separates the candidates with large common neighborhood. A second
moment over *all* candidates then controls the number of vertices they miss.
-/

open Finset SimpleGraph

namespace E713.Cluster

open Classical in
/-- When an additional set is inserted, its intersection with the old union is
covered by its pairwise intersections with the old sets. -/
theorem sum_card_le_card_biUnion_add_sq {ι α : Type*} (s : Finset ι) (A : ι → Finset α)
    {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b) :
    ∑ i ∈ s, ((A i).card : ℝ) ≤ ((s.biUnion A).card : ℝ) + (s.card : ℝ)^2 * b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := ih (fun j hj k hk => hp j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have hI : ((A i ∩ s.biUnion A).card : ℝ) ≤ (s.card : ℝ) * b := calc
      _ = ((s.biUnion fun j => A i ∩ A j).card : ℝ) := by rw [inter_biUnion]
      _ ≤ ∑ j ∈ s, ((A i ∩ A j).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _j ∈ s, b := sum_le_sum fun j hj =>
        hp i (mem_insert_self ..) j (mem_insert_of_mem hj) (by rintro rfl; exact hi hj)
      _ = _ := by simp
    have he : ((A i ∪ s.biUnion A).card : ℝ) + (A i ∩ s.biUnion A).card =
        (A i).card + ((s.biUnion A).card : ℝ) := by
      exact_mod_cast card_union_add_card_inter (A i) (s.biUnion A)
    rw [sum_insert hi, biUnion_insert, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    nlinarith only [hs, hI, he, hb, mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hb]

variable {V : Type*}

open Classical in
/-- Candidates containing the given vertex (the index family for local sums). -/
noncomputable def candidatesAt (ℱ : Finset (Finset V)) (u : V) : Finset (Finset V) :=
  ℱ.filter (fun F => u ∈ F)

@[simp] theorem mem_candidatesAt {ℱ : Finset (Finset V)} {u : V} {F : Finset V} :
    F ∈ candidatesAt ℱ u ↔ F ∈ ℱ ∧ u ∈ F := by
  classical
  exact mem_filter

variable [Fintype V]

/-- Keep exactly those candidates meeting the common-neighborhood threshold. -/
noncomputable def largeCandidates (G : SimpleGraph V) (ℱ : Finset (Finset V)) (d η : ℝ) :
    Finset (Finset V) := ℱ.filter fun F => (1 - η) * d ≤ ((common G F).card : ℝ)

@[simp] theorem mem_largeCandidates {G : SimpleGraph V} {ℱ : Finset (Finset V)}
    {d η : ℝ} {F : Finset V} : F ∈ largeCandidates G ℱ d η ↔
    F ∈ ℱ ∧ (1 - η) * d ≤ ((common G F).card : ℝ) := mem_filter

open Classical in
/-- The sum of all common-neighborhood sizes at `u` exceeds its degree by at most
`ε`, provided at most `K` candidates pass through `u` and their pair overlaps are
at most `ε/K²`. The hypothesis on overlaps is stated without division. -/
theorem sum_card_common_candidatesAt_le (G : SimpleGraph V) (ℱ : Finset (Finset V))
    (u : V) {K : ℕ} {ε : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε)
    (hcount : (candidatesAt ℱ u).card ≤ K)
    (hpair : ∀ F ∈ candidatesAt ℱ u, ∀ H ∈ candidatesAt ℱ u, F ≠ H →
      (K : ℝ)^2 * ((common G F ∩ common G H).card : ℝ) ≤ ε) :
    ∑ F ∈ candidatesAt ℱ u, ((common G F).card : ℝ) ≤ (G.degree u : ℝ) + ε := by
  classical
  let s := candidatesAt ℱ u
  have hKpos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKsq : 0 < (K : ℝ)^2 := sq_pos_of_pos hKpos
  have hs : (s.card : ℝ) ≤ K := by exact_mod_cast hcount
  have hsub : s.biUnion (common G) ⊆ G.neighborFinset u :=
    biUnion_subset.mpr fun _ hF => common_subset G (mem_candidatesAt.mp hF).2
  have hdeg : ((s.biUnion (common G)).card : ℝ) ≤ G.degree u := by
    exact_mod_cast (card_le_card hsub).trans_eq (G.card_neighborFinset_eq_degree u)
  have hb : 0 ≤ ε / (K : ℝ)^2 := div_nonneg hε hKsq.le
  calc
    _ ≤ ((s.biUnion (common G)).card : ℝ) + (s.card : ℝ)^2 * (ε / (K : ℝ)^2) :=
      sum_card_le_card_biUnion_add_sq s (common G) hb fun F hF H hH hn =>
        (le_div_iff₀ hKsq).2 (by simpa only [mul_comm] using hpair F hF H hH hn)
    _ ≤ (G.degree u : ℝ) + (K : ℝ)^2 * (ε / (K : ℝ)^2) :=
      add_le_add hdeg (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) hb)
    _ = _ := by field_simp

open Classical in
/-- A candidate vertex satisfies the degree cap; a vertex in no candidate contributes
zero. Thus the scaled first-moment estimate holds at *every* vertex. -/
theorem sum_card_common_candidatesAt_le_scale (G : SimpleGraph V) (ℱ : Finset (Finset V))
    {d ζ : ℝ} {K : ℕ} (hd : 0 ≤ d) (hζ : 0 ≤ ζ) (hK : 1 ≤ K)
    (hdeg : ∀ F ∈ ℱ, ∀ u ∈ F, (G.degree u : ℝ) ≤ (1 + ζ) * d)
    (hcount : ∀ u : V, (candidatesAt ℱ u).card ≤ K)
    (hpair : ∀ (u : V), ∀ F ∈ ℱ, ∀ H ∈ ℱ, u ∈ F → u ∈ H → F ≠ H →
      (K : ℝ)^2 * ((common G F ∩ common G H).card : ℝ) ≤ ζ * d) (u : V) :
    ∑ F ∈ candidatesAt ℱ u, ((common G F).card : ℝ) ≤ (1 + 2 * ζ) * d := by
  classical
  by_cases hs : (candidatesAt ℱ u).Nonempty
  · obtain ⟨F, hF⟩ := hs
    have hdu := hdeg F (mem_candidatesAt.mp hF).1 u (mem_candidatesAt.mp hF).2
    have hsum := sum_card_common_candidatesAt_le G ℱ u hK (mul_nonneg hζ hd) (hcount u)
      fun A hA H hH => hpair u A (mem_candidatesAt.mp hA).1 H (mem_candidatesAt.mp hH).1
        (mem_candidatesAt.mp hA).2 (mem_candidatesAt.mp hH).2
    linarith only [hsum, hdu]
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

/-- Two distinct large candidates cannot share a vertex: at that vertex the sum
of just their two contributions would already exceed the local first moment. -/
theorem largeCandidates_pairwiseDisjoint (G : SimpleGraph V) (ℱ : Finset (Finset V))
    {d ζ η : ℝ} (hd : 0 < d) (hgap : 2 * η + 2 * ζ < 1)
    (hlocal : ∀ u : V, ∑ F ∈ candidatesAt ℱ u, ((common G F).card : ℝ) ≤ (1 + 2 * ζ) * d) :
    (largeCandidates G ℱ d η : Set (Finset V)).PairwiseDisjoint id := by
  classical
  intro F hF H hH hn
  obtain ⟨hF, hbigF⟩ := mem_largeCandidates.mp hF
  obtain ⟨hH, hbigH⟩ := mem_largeCandidates.mp hH
  apply Finset.disjoint_left.mpr
  intro u huF huH
  have hp : ((common G F).card : ℝ) + (common G H).card ≤
      ∑ A ∈ candidatesAt ℱ u, ((common G A).card : ℝ) :=
    add_le_sum (fun A _ => Nat.cast_nonneg (α := ℝ) (common G A).card)
      (mem_candidatesAt.mpr ⟨hF, huF⟩) (mem_candidatesAt.mpr ⟨hH, huH⟩) hn
  have hlt := mul_lt_mul_of_pos_right (show 1 + 2 * ζ < (1 - η) + (1 - η) by linarith) hd
  linarith only [hlt, hbigF, hbigH, hp.trans (hlocal u)]

/-- Re-index a candidate-weighted incidence count by vertices. -/
theorem sum_card_mul_eq_sum_candidatesAt (ℱ : Finset (Finset V)) (w : Finset V → ℝ) :
    ∑ F ∈ ℱ, (F.card : ℝ) * w F = ∑ u : V, ∑ F ∈ candidatesAt ℱ u, w F := calc
  _ = ∑ F ∈ ℱ, ∑ _u ∈ F, w F := by simp
  _ = _ := sum_comm' (f := fun F _ => w F) fun F u => by simp

/-- A uniform bound `a*d` on the individual contributions at `u` turns the
local first-moment bound into a local square-mass bound. -/
theorem sum_sq_common_candidatesAt_le (G : SimpleGraph V) (ℱ : Finset (Finset V))
    (u : V) {d ζ a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hcap : ∀ F ∈ candidatesAt ℱ u, ((common G F).card : ℝ) ≤ a * d)
    (hlocal : ∑ F ∈ candidatesAt ℱ u, ((common G F).card : ℝ) ≤ (1 + 2 * ζ) * d) :
    ∑ F ∈ candidatesAt ℱ u, ((common G F).card : ℝ)^2 ≤ a * (1 + 2 * ζ) * d^2 := calc
  _ ≤ ∑ F ∈ candidatesAt ℱ u, (a * d) * (common G F).card := by
    apply sum_le_sum
    intro F hF
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hcap F hF) (Nat.cast_nonneg _)
  _ = (a * d) * ∑ F ∈ candidatesAt ℱ u, ((common G F).card : ℝ) := (mul_sum ..).symm
  _ ≤ (a * d) * ((1 + 2 * ζ) * d) := mul_le_mul_of_nonneg_left hlocal (mul_nonneg ha hd)
  _ = _ := by ring

/-- `c` counts covered vertices and `m` counts missed ones. No division by the
number of vertices is needed, so this works also on an empty vertex type. -/
private theorem coverage_arithmetic {n c m d ζ η : ℝ} (hd : 0 < d) (hζ : 0 ≤ ζ)
    (hη : 0 < η) (hn : 0 ≤ n) (hm : 0 ≤ m) (hpart : c + m = n)
    (h : (1 - ζ) * n * d^2 ≤ c * ((1 + ζ) * (1 + 2 * ζ) * d^2) +
      m * ((1 - η) * (1 + 2 * ζ) * d^2)) : (1 - 4 * ζ / η) * n ≤ c := by
  have h₁ : (1 - ζ) * n ≤ ((1 + ζ) * c + (1 - η) * m) * (1 + 2 * ζ) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hd)
    exact h.trans_eq (by ring)
  have h₂ : (1 - 3 * ζ) * n ≤ (1 + ζ) * c + (1 - η) * m := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + 2 * ζ by positivity)
    calc
      (1 - 3 * ζ) * n * (1 + 2 * ζ) = (1 - ζ) * n - 6 * ζ^2 * n := by ring
      _ ≤ (1 - ζ) * n := sub_le_self _ (by positivity)
      _ ≤ _ := h₁
  have hc : ζ * c ≤ ζ * n := mul_le_mul_of_nonneg_left (by linarith only [hm, hpart]) hζ
  rw [one_sub_div hη.ne', div_mul_eq_mul_div, div_le_iff₀ hη]
  linarith only [h₂, hc, hpart, congrArg (fun x : ℝ => η * x) hpart]

open Classical in
/-- All but at most `(4*ζ/η)*n` vertices belong to a large candidate. This
coverage statement requires no uniformity of candidate sizes or disjointness. -/
theorem largeCandidates_coverage (G : SimpleGraph V) (ℱ : Finset (Finset V))
    {d ζ η : ℝ} (hd : 0 < d) (hζ : 0 ≤ ζ) (hη : 0 < η) (hη' : η ≤ 1)
    (hdeg : ∀ F ∈ ℱ, ∀ u ∈ F, (G.degree u : ℝ) ≤ (1 + ζ) * d)
    (hmass : (1 - ζ) * nV V * d^2 ≤ ∑ F ∈ ℱ, (F.card : ℝ) * ((common G F).card : ℝ)^2)
    (hlocal : ∀ u : V, ∑ F ∈ candidatesAt ℱ u, ((common G F).card : ℝ) ≤ (1 + 2 * ζ) * d) :
    (1 - 4 * ζ / η) * nV V ≤ (((largeCandidates G ℱ d η).biUnion id).card : ℝ) := by
  classical
  let C := (largeCandidates G ℱ d η).biUnion id
  let M (u : V) := ∑ F ∈ candidatesAt ℱ u, ((common G F).card : ℝ)^2
  have hall (u : V) : M u ≤ (1 + ζ) * (1 + 2 * ζ) * d^2 := by
    apply sum_sq_common_candidatesAt_le G ℱ u hd.le (by positivity) _ (hlocal u)
    intro F hF
    obtain ⟨hF, hu⟩ := mem_candidatesAt.mp hF
    calc
      ((common G F).card : ℝ) ≤ G.degree u := by
        exact_mod_cast (card_le_card (common_subset G hu)).trans_eq (G.card_neighborFinset_eq_degree u)
      _ ≤ _ := hdeg F hF u hu
  have hout (u : V) (hu : u ∈ Cᶜ) : M u ≤ (1 - η) * (1 + 2 * ζ) * d^2 := by
    apply sum_sq_common_candidatesAt_le G ℱ u hd.le (sub_nonneg.mpr hη') _ (hlocal u)
    intro F hF
    obtain ⟨hF, huF⟩ := mem_candidatesAt.mp hF
    apply le_of_lt
    apply lt_of_not_ge
    intro hbig
    exact mem_compl.mp hu (mem_biUnion.mpr ⟨F, mem_largeCandidates.mpr ⟨hF, hbig⟩, huF⟩)
  have hpart : (C.card : ℝ) + Cᶜ.card = nV V := by exact_mod_cast card_add_card_compl C
  apply coverage_arithmetic hd hζ hη (Nat.cast_nonneg _) (Nat.cast_nonneg _) hpart
  calc
    (1 - ζ) * nV V * d^2 ≤ ∑ u : V, M u := hmass.trans_eq (sum_card_mul_eq_sum_candidatesAt ..)
    _ = (∑ u ∈ C, M u) + ∑ u ∈ Cᶜ, M u := (sum_add_sum_compl C M).symm
    _ ≤ (∑ _u ∈ C, (1 + ζ) * (1 + 2 * ζ) * d^2) + ∑ _u ∈ Cᶜ, (1 - η) * (1 + 2 * ζ) * d^2 :=
      add_le_add (sum_le_sum fun u _ => hall u) (sum_le_sum hout)
    _ = _ := by simp

open Classical in
/-- Packing theorem for an abstract cleaned family. Its witness is the *entire*
threshold filter, not an unspecified subfamily. Only candidate vertices need obey
the upper degree bound. For example, `η ≤ 1/4` and `ζ < η` imply the gap hypothesis.
The degree scale must be positive, but neither `0 < t` nor `Nonempty V` is needed. -/
theorem pack_cleaned_candidates (G : SimpleGraph V) (ℱ : Finset (Finset V))
    {t K : ℕ} {rel : V → V → Prop} {d ζ η : ℝ}
    (hd : 0 < d) (hζ : 0 ≤ ζ) (hη : 0 < η) (hgap : 2 * η + 2 * ζ < 1) (hK : 1 ≤ K)
    (hsize : ∀ F ∈ ℱ, F.card = t) (hsafe : ∀ F ∈ ℱ, (F : Set V).Pairwise rel)
    (hdeg : ∀ F ∈ ℱ, ∀ u ∈ F, (G.degree u : ℝ) ≤ (1 + ζ) * d)
    (hmass : (1 - ζ) * nV V * d^2 ≤ ∑ F ∈ ℱ, (F.card : ℝ) * ((common G F).card : ℝ)^2)
    (hcount : ∀ u : V, (candidatesAt ℱ u).card ≤ K)
    (hpair : ∀ (u : V), ∀ F ∈ ℱ, ∀ H ∈ ℱ, u ∈ F → u ∈ H → F ≠ H →
      (K : ℝ)^2 * ((common G F ∩ common G H).card : ℝ) ≤ ζ * d) :
    ∃ B : Bags G t rel, B.blocks = largeCandidates G ℱ d η ∧
      (1 - 4 * ζ / η) * nV V ≤ (t : ℝ) * B.blocks.card ∧
      ∀ F ∈ B.blocks, (1 - η) * d ≤ ((common G F).card : ℝ) ∧
        ∀ u ∈ F, (G.degree u : ℝ) ≤ (1 + ζ) * d := by
  classical
  have hlocal := sum_card_common_candidatesAt_le_scale G ℱ hd.le hζ hK hdeg hcount hpair
  let B : Bags G t rel := {
    blocks := largeCandidates G ℱ d η
    size := fun F hF => hsize F (mem_largeCandidates.mp hF).1
    disj := largeCandidates_pairwiseDisjoint G ℱ hd hgap hlocal
    safe := fun F hF => hsafe F (mem_largeCandidates.mp hF).1 }
  have hc : (B.blocks.biUnion id).card = t * B.blocks.card := calc
    _ = ∑ F ∈ B.blocks, F.card := card_biUnion B.disj
    _ = ∑ _F ∈ B.blocks, t := sum_congr rfl fun F hF => B.size F hF
    _ = _ := by simp [Nat.mul_comm]
  refine ⟨B, rfl, ?_, fun F hF => ⟨(mem_largeCandidates.mp hF).2, hdeg F (mem_largeCandidates.mp hF).1⟩⟩
  have hcov := largeCandidates_coverage G ℱ hd hζ hη (by linarith) hdeg hmass hlocal
  exact hcov.trans_eq (by exact_mod_cast hc)

end E713.Cluster
