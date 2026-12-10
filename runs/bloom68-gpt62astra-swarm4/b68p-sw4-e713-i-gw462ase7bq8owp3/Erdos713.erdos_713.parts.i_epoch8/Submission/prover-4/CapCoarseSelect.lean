import Submission.CapCoarseWedges

/-! # Selecting all principal rows and the six star centers

The odd positions are free. First choose a short list `J` in a neighborhood,
losing at most half of it to ineligible partners. The surviving `S` has high
total incidence. In fact, with our choice of constant it supplies six centers
with enough neighbors each to place even *all seven* positions at that index.
-/

namespace Cap713.Coarse
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

omit [Fintype V] in
/-- A simultaneous greedy choice, avoiding the images of a previously placed
family. Both families use the very same vertex type. -/
theorem pick_fresh {A B : Type*} [Fintype A] [Fintype B] (g : A ↪ V) (L : B → Finset V)
    (large : ∀ b, Fintype.card A + Fintype.card B ≤ (L b).card) :
    ∃ f : B ↪ V, (∀ b, f b ∈ L b) ∧ ∀ a b, g a ≠ f b := by
  let old := univ.map g
  let opts (b : B) := L b \ old
  have opt (b : B) : Fintype.card B ≤ (opts b).card := by
    have h := le_card_sdiff old (L b)
    simp only [old, card_map, card_univ] at h
    exact le_trans (by have := large b; omega) h
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp (by
    intro I; rcases I.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · exact (card_le_univ I).trans ((opt b).trans (card_le_card (subset_biUnion_of_mem opts hb))))
  exact ⟨⟨f, hf⟩, fun b ↦ (mem_sdiff.mp (hm b)).1, fun a b he ↦
    (mem_sdiff.mp (hm b)).2 ((show g a = f b from he) ▸ mem_map_of_mem g (mem_univ a))⟩

omit [Fintype V] in
/-- Sparse missing ordered pairs give a small list with a large common neighborhood. -/
private theorem rectangle (U : Finset V) (R : V → V → Prop) (k : ℕ) (hk : 0 < k)
    (room : 2*k ≤ U.card)
    (sparse : 4*k * (∑ x ∈ U, (U.filter fun y ↦ ¬ R x y).card) ≤ U.card * U.card) :
    ∃ J S : Finset V, J.card = k ∧ U.card ≤ 2*S.card ∧ ∀ x ∈ J, ∀ y ∈ S, R x y := by
  let bad (x : V) := U.filter fun y ↦ ¬ R x y
  let good := U.filter fun x ↦ 2*k*(bad x).card ≤ U.card
  let B := U \ good
  have hB : B.card * U.card ≤ 2*k * ∑ x ∈ U, (bad x).card := by
    calc
      _ = ∑ _x ∈ B, U.card := by simp
      _ ≤ ∑ x ∈ B, 2*k*(bad x).card := by
        apply sum_le_sum; intro x hx
        have hx' := mem_sdiff.mp hx
        exact le_of_lt (lt_of_not_ge fun h ↦ hx'.2 (mem_filter.mpr ⟨hx'.1, h⟩))
      _ ≤ ∑ x ∈ U, 2*k*(bad x).card := sum_le_sum_of_subset sdiff_subset
      _ = _ := (mul_sum ..).symm
  have half : 2*B.card ≤ U.card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < U.card by omega)
    change 4*k*(∑ x ∈ U, (bad x).card) ≤ _ at sparse
    nlinarith only [hB, sparse]
  have enough : k ≤ good.card := by
    have h := card_le_card_sdiff_add_card (s := U) (t := good)
    change U.card ≤ B.card + good.card at h; omega
  obtain ⟨J, hJ, size⟩ := exists_subset_card_eq enough
  let lost := J.biUnion bad
  have small : 2*lost.card ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      k*(2*lost.card) = 2*k*lost.card := by ring
      _ ≤ 2*k*∑ x ∈ J, (bad x).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ x ∈ J, 2*k*(bad x).card := mul_sum ..
      _ ≤ ∑ _x ∈ J, U.card := sum_le_sum fun x hx ↦ (mem_filter.mp (hJ hx)).2
      _ = k*U.card := by simp [size]
  refine ⟨J, U \ lost, size, ?_, ?_⟩
  · have := card_le_card_sdiff_add_card (s := U) (t := lost); omega
  · intro x hx y hy; by_contra hn
    exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨(mem_sdiff.mp hy).1, hn⟩⟩)

private theorem many_centers (G : SimpleGraph V) (k d : ℕ) (S : Finset V)
    (hd : ∀ x, d ≤ (Nhood G x).card) (h12 : 12 ≤ d) (hS : d ≤ 2*S.card)
    (hsq : 8*k*Fintype.card V < d*d) :
    ∃ c : Fin 6 ↪ V, ∀ j, k ≤ (S.filter (G.Adj (c j))).card := by
  let cnt (l : V) := (S.filter (G.Adj l)).card
  let L := univ.filter fun l ↦ k ≤ cnt l
  have incidence : S.card*d ≤ ∑ l, cnt l := by
    calc
      _ = ∑ _x ∈ S, d := by simp
      _ ≤ ∑ x ∈ S, (Nhood G x).card := sum_le_sum fun x _ ↦ hd x
      _ = ∑ l, cnt l := by
        simp only [Nhood, cnt, card_filter]; rw [sum_comm]
        apply sum_congr rfl; intro l _; apply sum_congr rfl; intro x _
        by_cases h : G.Adj x l
        · simp [h, h.symm]
        · simp [h, mt SimpleGraph.Adj.symm h]
  have six : 6 ≤ L.card := by
    by_contra! few
    have up : (∑ l, cnt l) ≤ Fintype.card V*k + L.card*S.card := by
      calc
        _ ≤ ∑ l, (k + if l ∈ L then S.card else 0) := by
          apply sum_le_sum; intro l _; by_cases hl : l ∈ L
          · simp only [hl, if_true]; exact (card_filter_le ..).trans (Nat.le_add_left ..)
          · have h : ¬ k ≤ cnt l := fun hh ↦ hl (mem_filter.mpr ⟨mem_univ _, hh⟩)
            simp only [hl, if_false, add_zero]; omega
        _ = _ := by simp [sum_add_distrib]
    nlinarith only [incidence, up, Nat.mul_le_mul_right S.card (show L.card ≤ 6 by omega),
      Nat.mul_le_mul_right S.card h12, Nat.mul_le_mul_left d hS, hsq]
  obtain ⟨e⟩ : Nonempty (Fin 6 ↪ L) := Embedding.nonempty_of_card_le (by simpa using six)
  exact ⟨e.trans (Embedding.subtype _), fun j ↦ (mem_filter.mp (e j).2).2⟩

/-- We may impose extra flags. Every even position is put at a neighbor of the
center with this index; at the six star indices this is exactly the right center. -/
private def groupOf (p : Pos) : Fin 6 := ⟨p.2.val / 2 % 6, Nat.mod_lt _ (by decide)⟩

private lemma group_star (j : Fin 6) (p : Fin 7) : groupOf (starPos j p) = j := by
  apply Fin.ext; change 2*j.val / 2 % 6 = j.val; omega

/-- Deterministic selection in an ordinary graph of sufficiently high minimum degree. -/
theorem select_roots [Nonempty V] (G : SimpleGraph V) (k d : ℕ)
    (hk : Fintype.card Pos + 6 ≤ k) (hd : ∀ x, d ≤ (Nhood G x).card)
    (room : 2*k+12 ≤ d) (scale : 100*k*k*Fintype.card V < d*d) : Nonempty (Roots G k) := by
  have hkpos : 0 < k := by omega
  obtain ⟨l, hl⟩ := good_neighborhood G k
  let U := Nhood G l
  have hu : d ≤ U.card := hd l
  obtain ⟨J, S, hJ, hS, allR⟩ := rectangle U (Eligible G k) k hkpos (by omega) (by
    calc
      _ ≤ 4*k*(9*k*Fintype.card V) := Nat.mul_le_mul_left _ hl
      _ ≤ 100*k*k*Fintype.card V := by ring_nf; omega
      _ ≤ d*d := scale.le
      _ ≤ U.card*U.card := Nat.mul_le_mul hu hu)
  have hsq : 8*k*Fintype.card V < d*d := by
    apply lt_of_le_of_lt _ scale
    have := Nat.mul_le_mul_right (k*Fintype.card V) (show 8 ≤ 100*k by omega)
    nlinarith only [this]
  obtain ⟨c, hc⟩ := many_centers G k d S hd (by omega) (hu.trans hS) hsq
  let E (p : Pos) := p.2.val % 2 = 0
  let opts (p : Pos) := if E p then S.filter (G.Adj (c (groupOf p))) else J
  obtain ⟨r, hr, apart⟩ := pick_fresh c opts (by
    intro p; rw [Fintype.card_fin]; by_cases h : E p
    · simpa only [opts, if_pos h, Nat.add_comm 6] using hk.trans (hc (groupOf p))
    · simp only [opts, if_neg h, hJ, Nat.add_comm 6]; exact hk)
  have heven (p : Pos) (hp : E p) : r p ∈ S ∧ G.Adj (c (groupOf p)) (r p) :=
    mem_filter.mp (by simpa only [opts, if_pos hp] using hr p)
  have hodd (p : Pos) (hp : ¬ E p) : r p ∈ J := by simpa only [opts, if_neg hp] using hr p
  refine ⟨⟨r, c, fun p j ↦ (apart j p).symm, ?_, ?_⟩⟩
  · intro j p
    have hp : E (starPos j p) := by change (2*j.val)%2=0; omega
    simpa only [group_star] using (heven _ hp).2.symm
  · intro p q hpq
    by_cases h : E p
    · have hq : ¬ E q := by unfold E at *; omega
      exact eligible_swap (allR _ (hodd _ hq) _ (heven _ h).1)
    · have hq : E q := by unfold E at *; omega
      exact allR _ (hodd _ h) _ (heven _ hq).1

end
end Cap713.Coarse
