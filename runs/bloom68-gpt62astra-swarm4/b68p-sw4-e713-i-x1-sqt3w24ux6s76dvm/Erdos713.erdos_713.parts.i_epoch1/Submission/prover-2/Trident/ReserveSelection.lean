import Submission.Trident.Fan

/-!
# Common reserves in a finite relation

We use integer reciprocal densities, so no limiting argument or divisibility assumption is
needed. Keep columns of large degree and select rows one at a time. Each previously chosen row
can forbid a bounded set of future rows. Double counting the remaining incidences still gives
one row retaining a fixed fraction of the live columns.
-/

namespace Trident.Reserve
open Finset

variable {V : Type*}

open Classical in
/-- Ordered pairs of a relation from `S` to `T`. -/
noncomputable def relPairs (R : V → V → Prop) (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter fun xy => R xy.1 xy.2

open Classical in
theorem card_relPairs_cols (R : V → V → Prop) (S T : Finset V) :
    (relPairs R S T).card = ∑ y ∈ T, (S.filter fun x => R x y).card := by
  classical
  simp only [relPairs, card_filter, sum_product_right]

open Classical in
theorem card_relPairs_rows (R : V → V → Prop) (S T : Finset V) :
    (relPairs R S T).card = ∑ x ∈ S, (T.filter fun y => R x y).card := by
  classical
  simp only [relPairs, card_filter, sum_product]

open Classical in
private theorem dense_columns {S : Finset V} {R : V → V → Prop} {P : ℕ}
    (hs : 0 < S.card) (hd : S.card ^ 2 ≤ P * (relPairs R S S).card) :
    ∃ T ⊆ S, S.card ≤ (2*P) * T.card ∧
      ∀ y ∈ T, S.card ≤ (2*P) * (S.filter fun x => R x y).card := by
  classical
  let d := fun y => (S.filter fun x => R x y).card
  let good := fun y => S.card ≤ 2*P*d y
  let T := S.filter good
  refine ⟨T, filter_subset .., ?_, fun _ h => (mem_filter.mp h).2⟩
  rw [card_relPairs_cols] at hd
  change S.card^2 ≤ P * ∑ y ∈ S, d y at hd
  have hsum : 2*P*(∑ y ∈ S, d y) ≤ S.card^2 + T.card*(2*P*S.card) := by
    calc
      _ = ∑ y ∈ S, 2*P*d y := mul_sum ..
      _ ≤ ∑ y ∈ S, (S.card + if good y then 2*P*S.card else 0) := by
        apply sum_le_sum
        intro y _
        by_cases h : good y
        · simp only [if_pos h]
          exact (Nat.mul_le_mul_left _ (card_filter_le S _)).trans (Nat.le_add_left ..)
        · simpa only [if_neg h, add_zero] using (le_of_lt (lt_of_not_ge h))
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter]
        simp [T, pow_two]
  apply Nat.le_of_mul_le_mul_left (c := S.card) _ hs
  nlinarith only [hd, hsum]

open Classical in
/-- If the eligible rows still cover each column often enough, one row retains many columns. -/
private theorem select_row {S E U : Finset V} {R : V → V → Prop} {a : ℕ}
    (hs : 0 < S.card) (hu : 0 < U.card)
    (he : 2*a*E.card ≤ S.card)
    (hc : ∀ y ∈ U, S.card ≤ a*(S.filter fun x => R x y).card) :
    ∃ x ∈ S \ E, U.card ≤ 2*a*(U.filter (R x)).card := by
  classical
  let A := S \ E
  have hcol (y : V) (hy : y ∈ U) : S.card ≤ 2*a*(A.filter fun x => R x y).card := by
    have heq : (S.filter fun x => R x y) \ E = A.filter fun x => R x y := by
      ext; simp [A]; tauto
    have hsub := card_le_card_sdiff_add_card (s := S.filter fun x => R x y) (t := E)
    rw [heq] at hsub
    have h := (hc y hy).trans (Nat.mul_le_mul_left a hsub)
    nlinarith only [h, he]
  have hsum : S.card * U.card ≤ (2*a) * ∑ x ∈ A, (U.filter (R x)).card := by
    rw [← card_relPairs_rows, card_relPairs_cols, mul_sum]
    simpa [mul_comm U.card] using sum_le_sum hcol
  have hne : A.Nonempty := by
    by_contra! h
    simp [h, hs.ne', hu.ne'] at hsum
  apply exists_le_of_sum_le (s := A) (f := fun _ => U.card) (g := fun x => 2*a*(U.filter (R x)).card) hne
  rw [← mul_sum, sum_const, nsmul_eq_mul]
  exact (Nat.mul_le_mul_right _ (card_le_card (sdiff_subset : A ⊆ S))).trans hsum

/-- Denominator for the size of the common neighborhood of `r` distinct selected rows. -/
def reserveFactor (r P : ℕ) : ℕ := (2*P) * (4*P)^r

open Classical in
/-- Finite selection with exclusions. `Bad` is a symmetric conflict relation, including equality;
each row in `S` forbids at most `m` rows. No symmetry assumption is needed for `R`. -/
theorem common_reserve (R Bad : V → V → Prop) (S : Finset V) (r P m : ℕ)
    (hdiag : ∀ x, Bad x x) (hsymm : ∀ {x y}, Bad x y → Bad y x)
    (hs : 0 < S.card) (hd : S.card ^ 2 ≤ P * (relPairs R S S).card)
    (hbad : ∀ x ∈ S, (S.filter (Bad x)).card ≤ m)
    (hbudget : 4*P*r*m ≤ S.card) :
    ∃ (f : Fin r ↪ V) (U : Finset V), (∀ i, f i ∈ S) ∧ U ⊆ S ∧
      S.card ≤ reserveFactor r P * U.card ∧
      (∀ i j, i ≠ j → ¬Bad (f i) (f j)) ∧ ∀ i u, u ∈ U → R (f i) u := by
  classical
  obtain ⟨T, hTS, hTsize, hTcol⟩ := dense_columns hs hd
  have build (j : ℕ) (hj : j ≤ r) :
      ∃ (F U : Finset V), F.card = j ∧ F ⊆ S ∧ U ⊆ T ∧
        S.card ≤ reserveFactor j P * U.card ∧
        (F : Set V).Pairwise (fun x y => ¬Bad x y) ∧ ∀ x ∈ F, ∀ u ∈ U, R x u := by
    induction j with
    | zero => exact ⟨∅, T, by simp, empty_subset _, Subset.rfl, by simpa [reserveFactor] using hTsize,
          by simp, by simp⟩
    | succ j ih =>
      obtain ⟨F, U, hjF, hFS, hUT, hUsize, hFpair, hFU⟩ := ih (by omega)
      let E := F.biUnion fun x => S.filter (Bad x)
      have hE : E.card ≤ r*m := (card_biUnion_le_card_mul F _ m (fun x hx => hbad x (hFS hx))).trans
        (Nat.mul_le_mul_right _ (hjF ▸ (show j ≤ r by omega)))
      have hbudget' : 2*(2*P)*E.card ≤ S.card := by
        calc
          _ ≤ 2*(2*P)*(r*m) := Nat.mul_le_mul_left _ hE
          _ = 4*P*r*m := by ring
          _ ≤ _ := hbudget
      have hUpos : 0 < U.card := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz, hs.ne'] at hUsize
      obtain ⟨x, hx, hxU⟩ := select_row hs hUpos hbudget' (fun y hy => hTcol y (hUT hy))
      obtain ⟨hxS, hxE⟩ := mem_sdiff.mp hx
      have hgood (y : V) (hy : y ∈ F) : ¬Bad y x :=
        fun h => hxE (mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hxS, h⟩⟩)
      have hxF : x ∉ F := fun h => hgood x h (hdiag x)
      refine ⟨insert x F, U.filter (R x), by simp [hxF, hjF], insert_subset hxS hFS,
        (filter_subset ..).trans hUT, ?_, ?_, ?_⟩
      · calc
          _ ≤ reserveFactor j P * U.card := hUsize
          _ ≤ reserveFactor j P * (2*(2*P)*(U.filter (R x)).card) := Nat.mul_le_mul_left _ hxU
          _ = _ := by simp only [reserveFactor, pow_succ]; ring
      · rw [coe_insert]
        exact hFpair.insert fun y hy _ => ⟨fun h => hgood y hy (hsymm h), hgood y hy⟩
      · intro y hy u hu
        rcases mem_insert.mp hy with rfl | hy
        · exact (mem_filter.mp hu).2
        · exact hFU _ hy _ (mem_filter.mp hu).1
  obtain ⟨F, U, hFr, hFS, hUT, hsize, hpair, hall⟩ := build r le_rfl
  let e := (F.equivFinOfCardEq hFr).symm
  let f := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ F))
  refine ⟨f, U, fun i => hFS (e i).property, hUT.trans hTS, hsize, ?_, ?_⟩
  · exact fun i j hij => hpair (e i).property (e j).property (f.injective.ne hij)
  · exact fun i => hall _ (e i).property

end Trident.Reserve
