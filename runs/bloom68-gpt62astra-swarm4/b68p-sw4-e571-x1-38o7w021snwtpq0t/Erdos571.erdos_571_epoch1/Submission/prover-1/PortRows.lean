import FormalConjecturesUtil

/-!
# Port rows with disjoint block witnesses

Starting with a dense finite set of rows, successively fix one block per coordinate.
At each step, retain a dense set of tails compatible with *every* selected leaf.
The forbidden set grows only by the off-anchor footprint of the block just chosen.
-/

namespace Erdos571.PortRows

open Finset

/-- Number of high-degree leaves used at one coordinate. -/
def stepLeaves (t Q : ℕ) : ℕ := 2 * Q * (t + 1)

/-- Reciprocal density guaranteed for the remaining tails after one restriction. -/
def nextDensity (t Q : ℕ) : ℕ := stepLeaves t Q * 2 ^ stepLeaves t Q

/-- A uniform denominator for the size threshold on the oracle input `X`. -/
def densityLoss : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, t, Q => max (2 * Q) (densityLoss k t (nextDensity t Q))

/-- A uniform number of leaves to request from each block oracle. -/
def leafCount : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, t, Q => max (stepLeaves t Q) (leafCount k t (nextDensity t Q))

/-- Bound a sum by giving each summand a baseline `a` and charging at most `b`
extra for each summand at or above the baseline. -/
private lemma split_sum {α : Type*} (S : Finset α) (f : α → ℕ) (a b : ℕ)
    (hb : ∀ x ∈ S, f x ≤ b) :
    ∑ x ∈ S, f x ≤ S.card * a + (S.filter (fun x ↦ a ≤ f x)).card * b := by
  classical
  calc
    _ ≤ ∑ x ∈ S, (a + if a ≤ f x then b else 0) := by
      apply sum_le_sum
      intro x hx
      have := hb x hx
      split_ifs <;> omega
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp

/-- A dense relation has many heads of degree at least `B / (2Q)` (cross-multiplied). -/
private lemma many_heads {α : Type*} (S : Finset α) (deg : α → ℕ) {D B Q : ℕ}
    (hB : 0 < B) (hS : S.card ≤ D) (hd : ∀ x ∈ S, deg x ≤ B)
    (he : D * B ≤ Q * ∑ x ∈ S, deg x) :
    D ≤ 2 * Q * (S.filter (fun x ↦ B ≤ 2 * Q * deg x)).card := by
  have hu := split_sum S (fun x ↦ 2 * Q * deg x) B (2 * Q * B)
    (fun x hx ↦ Nat.mul_le_mul_left _ (hd x hx))
  rw [← mul_sum] at hu
  apply Nat.le_of_mul_le_mul_right _ hB
  nlinarith only [he, hu, Nat.mul_le_mul_right B hS]

/-- In a set of exactly `c(t + 1)` leaves of scaled degree at least `B`, find `t`
leaves with a dense set of common tails. All counts are natural numbers. -/
private lemma common_tails {α β : Type*} (A : Finset α) (T : Finset β)
    (r : α → β → Prop) [∀ x z, Decidable (r x z)] {B c t : ℕ}
    (hc : 0 < c) (hB : 0 < B) (hT : T.card ≤ B) (hA : A.card = c * (t + 1))
    (hdeg : ∀ x ∈ A, B ≤ c * (T.filter (r x)).card) :
    ∃ Z ⊆ A, Z.card = t ∧ ∃ U ⊆ T, B ≤ (A.card * 2 ^ A.card) * U.card ∧
      ∀ x ∈ Z, ∀ z ∈ U, r x z := by
  classical
  let mask (z : β) := A.filter fun x ↦ r x z
  let S := T.filter fun z ↦ t ≤ (mask z).card
  have incid : (t + 1) * B ≤ ∑ z ∈ T, (mask z).card := by
    apply Nat.le_of_mul_le_mul_left _ hc
    calc
      c * ((t + 1) * B) = ∑ x ∈ A, B := by simp [hA, Nat.mul_assoc]
      _ ≤ ∑ x ∈ A, c * (T.filter (r x)).card := sum_le_sum hdeg
      _ = c * ∑ z ∈ T, (mask z).card := by
        rw [← mul_sum]
        exact congrArg (c * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r)
  have hu := split_sum T (fun z ↦ (mask z).card) t A.card (fun _ _ ↦ card_filter_le ..)
  change (∑ z ∈ T, (mask z).card) ≤ T.card * t + S.card * A.card at hu
  have hrich : B ≤ A.card * S.card := by
    nlinarith only [incid, hu, Nat.mul_le_mul_right t hT]
  have hSne : S.Nonempty := by
    apply card_pos.mp
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hrich
    omega
  -- Tails with the same mask have the very same neighbors in `A`.
  obtain ⟨K, hK, hmax⟩ := (S.image mask).exists_max_image
    (fun K ↦ (S.filter (fun z ↦ mask z = K)).card) (hSne.image _)
  have hcount := S.card_le_mul_card_image (f := mask) _ hmax
  have him : (S.image mask).card ≤ 2 ^ A.card := by
    rw [← card_powerset]
    apply card_le_card
    intro K hK
    obtain ⟨z, _, rfl⟩ := mem_image.mp hK
    exact mem_powerset.mpr (filter_subset ..)
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hK
  obtain ⟨Z, hZm, hZ⟩ := exists_subset_card_eq (show t ≤ (mask z).card from (mem_filter.mp hz).2)
  let U := S.filter fun w ↦ mask w = mask z
  refine ⟨Z, hZm.trans (filter_subset ..), hZ, U, (filter_subset ..).trans (filter_subset ..), ?_, ?_⟩
  · calc
      B ≤ A.card * S.card := hrich
      _ ≤ A.card * (U.card * (S.image mask).card) := Nat.mul_le_mul_left _ hcount
      _ ≤ A.card * (U.card * 2 ^ A.card) := by gcongr
      _ = _ := by ring
  · intro x hx w hw
    have e : mask w = mask z := (mem_filter.mp hw).2
    exact (mem_filter.mp (show x ∈ mask w from e ▸ hZm hx)).2

/-- Count rows by their heads, injecting each head fiber into its compatible tails. -/
private lemma rows_le_sum {V : Type*} [DecidableEq V] {k : ℕ}
    (N : Fin (k + 1) → Finset V) (R : Finset (Fin (k + 1) → V))
    (hR : ∀ f ∈ R, ∀ i, f i ∈ N i) :
    R.card ≤ ∑ x ∈ N 0, ((Fintype.piFinset (fun i : Fin k ↦ N i.succ)).filter
      (fun z ↦ (Fin.cons x z : Fin (k + 1) → V) ∈ R)).card := by
  classical
  calc
    R.card = ∑ x ∈ N 0, (R.filter (fun f ↦ f 0 = x)).card :=
      card_eq_sum_card_fiberwise fun f hf ↦ hR f hf 0
    _ ≤ _ := by
      apply sum_le_sum
      intro x _
      apply card_le_card_of_injOn (fun f : Fin (k + 1) → V ↦ Fin.tail f)
      · intro f hf
        have hfR : f ∈ R := (mem_filter.mp hf).1
        have hx : f 0 = x := (mem_filter.mp hf).2
        exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i ↦ hR f hfR i.succ),
          by simpa only [← hx, Fin.cons_self_tail] using hfR⟩
      · intro f hf g hg e
        funext i
        cases i using Fin.cases with
        | zero => exact (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
        | succ i => exact congrFun e i

/-- A dense finite row relation admits a full `t`-by-…-by-`t` grid of leaves,
with one valid disjoint block per coordinate. `W` is the *off-anchor* footprint:
only these vertices enter the forbidden set for subsequent choices. The constants
`densityLoss k t Q` and `leafCount k t Q` do not depend on the footprint bound,
the initial forbidden set, the ambient degree bound, or the witness predicate. -/
theorem exists_grid {V : Type*} {k t Q D h : ℕ}
    (N : Fin k → Finset V) (R : Finset (Fin k → V))
    (P : Fin k → Finset V → Finset V → Prop) (F₀ : Finset V)
    (hD : 0 < D) (hQ : 1 ≤ Q) (hN : ∀ i, (N i).card ≤ D)
    (hR : ∀ f ∈ R, ∀ i, f i ∈ N i) (hdens : D ^ k ≤ Q * R.card)
    (pick : ∀ i (X : Finset V), X ⊆ N i → D ≤ densityLoss k t Q * X.card →
      ∀ F : Finset V, F.card ≤ F₀.card + k * h →
      ∃ W Y : Finset V, P i W Y ∧ Disjoint W F ∧ W.card ≤ h ∧
        Y ⊆ W ∧ Y ⊆ X ∧ leafCount k t Q ≤ Y.card) :
    ∃ W Y Z : Fin k → Finset V,
      (∀ i, P i (W i) (Y i) ∧ Disjoint (W i) F₀ ∧ (W i).card ≤ h ∧
        Y i ⊆ W i ∧ Y i ⊆ N i ∧ leafCount k t Q ≤ (Y i).card ∧
        Z i ⊆ Y i ∧ (Z i).card = t) ∧
      Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧
      ∀ f : Fin k → V, (∀ i, f i ∈ Z i) → f ∈ R := by
  classical
  -- Keep the oracle thresholds fixed throughout the induction. In particular,
  -- even the last returned block retains the *original* leaf-count guarantee.
  generalize eL : densityLoss k t Q = L at pick
  generalize eM : leafCount k t Q = M at pick ⊢
  have hL := eL.le
  have hM := eM.le
  clear eL eM
  induction k generalizing Q F₀ with
  | zero =>
    have hpos : 0 < R.card := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at hdens
    obtain ⟨f, hf⟩ := card_pos.mp hpos
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun {i} ↦ i.elim0, ?_⟩
    exact fun g _ ↦ (Subsingleton.elim f g) ▸ hf
  | succ k ih =>
    let T := Fintype.piFinset fun i : Fin k ↦ N i.succ
    let r (x : V) (z : Fin k → V) := (Fin.cons x z : Fin (k + 1) → V) ∈ R
    let deg (x : V) := (T.filter (r x)).card
    let X := (N 0).filter fun x ↦ D ^ k ≤ 2 * Q * deg x
    have hT : T.card ≤ D ^ k := calc
      T.card = ∏ i : Fin k, (N i.succ).card := Fintype.card_piFinset _
      _ ≤ ∏ _ : Fin k, D := prod_le_prod' fun i _ ↦ hN i.succ
      _ = _ := by simp
    have hsum : R.card ≤ ∑ x ∈ N 0, deg x := rows_le_sum N R hR
    have he : D * D ^ k ≤ Q * ∑ x ∈ N 0, deg x := calc
      D * D ^ k = D ^ (k + 1) := (pow_succ' D k).symm
      _ ≤ Q * R.card := hdens
      _ ≤ _ := Nat.mul_le_mul_left _ hsum
    have hB : 0 < D ^ k := pow_pos hD _
    have hX : D ≤ 2 * Q * X.card := many_heads (N 0) deg hB (hN 0)
      (fun x _ ↦ (card_filter_le T (r x)).trans hT) he
    have hL₀ : 2 * Q ≤ L := (le_max_left ..).trans hL
    have hM₀ : stepLeaves t Q ≤ M := (le_max_left ..).trans hM
    obtain ⟨W₀, Y₀, hp₀, hd₀, hw₀, hyw₀, hyx₀, hym₀⟩ :=
      pick 0 X (filter_subset ..) (hX.trans (Nat.mul_le_mul_right _ hL₀)) F₀ (by omega)
    obtain ⟨A, hAY, hA⟩ := exists_subset_card_eq (hM₀.trans hym₀)
    obtain ⟨Z₀, hZA, hZ₀, U, hUT, hU, hrect⟩ :=
      common_tails A T r (c := 2 * Q) (t := t) (by positivity) hB hT hA
        (fun x hx ↦ (mem_filter.mp (hyx₀ (hAY hx))).2)
    have hU' : D ^ k ≤ nextDensity t Q * U.card := by simpa only [nextDensity, hA] using hU
    have hnext : 0 < nextDensity t Q := by
      unfold nextDensity stepLeaves
      positivity
    -- The only new forbidden vertices are those in W₀, so all later queries fit.
    have hbudget : (F₀ ∪ W₀).card + k * h ≤ F₀.card + (k + 1) * h := by
      have := card_union_le F₀ W₀
      rw [Nat.succ_mul]
      omega
    obtain ⟨W', Y', Z', hi, hpair, hgrid⟩ :=
      ih (Q := nextDensity t Q) (N := fun i ↦ N i.succ) (R := U) (P := fun i ↦ P i.succ)
        (F₀ := F₀ ∪ W₀) hnext (fun i ↦ hN i.succ)
        (fun f hf ↦ Fintype.mem_piFinset.mp (hUT hf)) hU'
        (fun i X hXN hX F hF ↦ pick i.succ X hXN hX F (hF.trans hbudget))
        ((le_max_right ..).trans hL) ((le_max_right ..).trans hM)
    refine ⟨Fin.cons W₀ W', Fin.cons Y₀ Y', Fin.cons Z₀ Z', ?_, ?_, ?_⟩
    · refine Fin.forall_fin_succ.mpr ⟨?_, fun i ↦ ?_⟩
      · exact ⟨hp₀, hd₀, hw₀, hyw₀, hyx₀.trans (filter_subset ..), hym₀, hZA.trans hAY, hZ₀⟩
      · obtain ⟨hp, hd, hrest⟩ := hi i
        exact ⟨hp, disjoint_of_subset_right subset_union_left hd, hrest⟩
    · have havoid (i : Fin k) : Disjoint (W' i) W₀ := (disjoint_union_right.mp (hi i).2.1).2
      exact pairwise_fin_succ_iff.mpr ⟨havoid, fun j ↦ (havoid j).symm, hpair⟩
    · intro f hf
      have htail : Fin.tail f ∈ U := hgrid _ (fun i ↦ hf i.succ)
      simpa only [r, Fin.cons_self_tail] using hrect (f 0) (hf 0) (Fin.tail f) htail

end Erdos571.PortRows
