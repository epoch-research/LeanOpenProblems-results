import Submission.EG.Traces

/-! Groups with large pairwise common neighborhoods, by dependent random choice. -/

namespace EG

open scoped BigOperators

/-- Ordered samples with replacement. -/
private def tuples (V : Finset ℕ) : Finset (Fin 12 → ℕ) :=
  Fintype.piFinset fun _ => V

private theorem card_tuples (V : Finset ℕ) : (tuples V).card = V.card ^ 12 :=
  Fintype.card_piFinset_const V 12

private theorem tuples_mono {V U : Finset ℕ} (h : V ⊆ U) : tuples V ⊆ tuples U :=
  Fintype.piFinset_subset _ _ fun _ => h

/-- Count incidences of a sample with a family of subsets, in the two orders. -/
private theorem tuple_incidences {α : Type*} (s : Finset α) (U : Finset ℕ)
    (N : α → Finset ℕ) (hN : ∀ x ∈ s, N x ⊆ U) :
    (∑ t ∈ tuples U, (s.filter fun x => t ∈ tuples (N x)).card) =
      ∑ x ∈ s, (N x).card ^ 12 := by
  classical
  calc
    _ = ∑ x ∈ s, ((tuples U).filter fun t => t ∈ tuples (N x)).card :=
      (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := s) (t := tuples U) (fun x t => t ∈ tuples (N x))).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have he : (tuples U).filter (fun t => t ∈ tuples (N x)) = tuples (N x) := by
        ext t
        exact Finset.mem_filter.trans (and_iff_right_of_imp (fun ht => tuples_mono (hN x hx) ht))
      rw [he, card_tuples]

/-- The finite averaging argument. `A t` is the common neighborhood of the sample in `Y`.
From it remove the first endpoints of all surviving bad ordered pairs `B t`. -/
private theorem extract_group {Y U : Finset ℕ} (N : ℕ → Finset ℕ) {d b k : ℕ}
    (hY : Y.Nonempty) (hdpos : 0 < d) (hN : ∀ x ∈ Y, N x ⊆ U)
    (hd : ∀ x ∈ Y, d ≤ (N x).card) (hbad : 2 * (Y.card * b ^ 12) ≤ d ^ 12)
    (hT : U.card ^ 12 ≤ k * d ^ 12) :
    ∃ H ⊆ Y, Y.card ≤ (2 * k) * H.card ∧
      (H : Set ℕ).Pairwise (fun x y => b ≤ (N x ∩ N y).card) := by
  classical
  let M (p : ℕ × ℕ) := N p.1 ∩ N p.2
  let P := (Y ×ˢ Y).filter fun p => (M p).card < b
  let A (t : Fin 12 → ℕ) := Y.filter fun x => t ∈ tuples (N x)
  let B (t : Fin 12 → ℕ) := P.filter fun p => t ∈ tuples (M p)
  let G (t : Fin 12 → ℕ) := A t \ (B t).image Prod.fst
  have hM : ∀ p ∈ P, M p ⊆ U := by
    intro p hp z hz
    exact hN p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      (Finset.mem_inter.mp hz).1
  have ha : Y.card * d ^ 12 ≤ ∑ t ∈ tuples U, (A t).card := calc
    _ = ∑ _x ∈ Y, d ^ 12 := by simp
    _ ≤ ∑ x ∈ Y, (N x).card ^ 12 :=
      Finset.sum_le_sum fun x hx => Nat.pow_le_pow_left (hd x hx) _
    _ = _ := (tuple_incidences Y U N hN).symm
  have hb : (∑ t ∈ tuples U, (B t).card) ≤ Y.card * (Y.card * b ^ 12) := calc
    _ = ∑ p ∈ P, (M p).card ^ 12 := tuple_incidences P U M hM
    _ ≤ ∑ _p ∈ P, b ^ 12 := Finset.sum_le_sum fun p hp =>
      Nat.pow_le_pow_left (Finset.mem_filter.mp hp).2.le _
    _ = P.card * b ^ 12 := by simp
    _ ≤ (Y ×ˢ Y).card * b ^ 12 := Nat.mul_le_mul_right _ (Finset.card_filter_le ..)
    _ = _ := by rw [Finset.card_product, Nat.mul_assoc]
  have hdel : (∑ t ∈ tuples U, (A t).card) ≤
      (∑ t ∈ tuples U, (G t).card) + ∑ t ∈ tuples U, (B t).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => Finset.card_le_card_sdiff_add_card.trans
      (Nat.add_le_add_left Finset.card_image_le _)
  have hcost : 2 * (∑ t ∈ tuples U, (B t).card) ≤ Y.card * d ^ 12 := calc
    _ ≤ 2 * (Y.card * (Y.card * b ^ 12)) := Nat.mul_le_mul_left _ hb
    _ = Y.card * (2 * (Y.card * b ^ 12)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hbad
  have hgain : Y.card * d ^ 12 ≤ 2 * (∑ t ∈ tuples U, (G t).card) := by omega
  have havg : (∑ _t ∈ tuples U, Y.card) ≤ ∑ t ∈ tuples U, (2 * k) * (G t).card := calc
    _ = U.card ^ 12 * Y.card := by simp [card_tuples]
    _ ≤ (k * d ^ 12) * Y.card := Nat.mul_le_mul_right _ hT
    _ = k * (Y.card * d ^ 12) := by ac_rfl
    _ ≤ k * (2 * ∑ t ∈ tuples U, (G t).card) := Nat.mul_le_mul_left _ hgain
    _ = _ := by rw [← Finset.mul_sum]; ac_rfl
  obtain ⟨u, hu⟩ := hY
  have hUpos := hdpos.trans_le ((hd u hu).trans (Finset.card_le_card (hN u hu)))
  have hne : (tuples U).Nonempty :=
    Fintype.piFinset_nonempty.mpr fun _ => Finset.card_pos.mp hUpos
  obtain ⟨t, _, ht⟩ := Finset.exists_le_of_sum_le hne havg
  refine ⟨G t, Finset.sdiff_subset.trans (Finset.filter_subset _ _), ht, ?_⟩
  intro x hx y hy _
  by_contra! hsmall
  have hxA : x ∈ A t := (Finset.mem_sdiff.mp hx).1
  have hyA : y ∈ A t := (Finset.mem_sdiff.mp hy).1
  have hp : (x, y) ∈ P := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hxA).1, (Finset.mem_filter.mp hyA).1⟩, hsmall⟩
  have htM : t ∈ tuples (M (x, y)) := Fintype.mem_piFinset.mpr fun i =>
    Finset.mem_inter.mpr ⟨Fintype.mem_piFinset.mp (Finset.mem_filter.mp hxA).2 i,
      Fintype.mem_piFinset.mp (Finset.mem_filter.mp hyA).2 i⟩
  have hpB : (x, y) ∈ B t := Finset.mem_filter.mpr ⟨hp, htM⟩
  exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image_of_mem Prod.fst hpB)

/-- Apply the incidence estimates after clearing the sampling denominator. -/
private theorem good_group {q : ℕ} (hq : 2 ≤ q) {Y U : Finset ℕ} {E : Edges}
    (hY : Y.Nonempty) (hy : Y.card ≤ q ^ 10001) (hu : U.card ≤ q ^ 10001)
    (hd : ∀ x ∈ Y, q ^ 9998 ≤ (nbr U E x).card) :
    ∃ H ⊆ Y, Y.card ≤ (2 * q ^ 36) * H.card ∧
      (H : Set ℕ).Pairwise (fun x y => q ^ 8000 ≤ (nbr U E x ∩ nbr U E y).card) := by
  have hbad : 2 * (Y.card * (q ^ 8000) ^ 12) ≤ (q ^ 9998) ^ 12 := by
    refine (Nat.mul_le_mul hq (Nat.mul_le_mul_right _ hy)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_succ', ← pow_mul]
    exact pow_le_pow_right' ((by decide : 1 ≤ 2).trans hq) (by decide)
  have hT : U.card ^ 12 ≤ q ^ 36 * (q ^ 9998) ^ 12 := by
    apply (Nat.pow_le_pow_left hu 12).trans_eq
    simp only [← pow_mul, ← pow_add]
  exact extract_group (nbr U E) hY (pow_pos ((by decide : 0 < 2).trans_le hq) _)
    (fun _ _ => Finset.filter_subset _ _) hd hbad hT

private def Labelable (R : ℕ → ℕ → Prop) (Y : Finset ℕ) (m : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ x ∈ Y, f x < m) ∧
    ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → f x = f y → R x y

private theorem label_mono {R Y m n} (hm : m ≤ n) (h : Labelable R Y m) : Labelable R Y n := by
  obtain ⟨f, hf, hr⟩ := h
  exact ⟨f, fun x hx => (hf x hx).trans_le hm, hr⟩

/-- Color `H` with a fresh label after coloring the remainder. -/
private theorem label_sdiff {R : ℕ → ℕ → Prop} {Y H : Finset ℕ} {m : ℕ}
    (hgood : (H : Set ℕ).Pairwise R)
    (h : Labelable R (Y \ H) m) : Labelable R Y (m + 1) := by
  classical
  obtain ⟨f, hf, hr⟩ := h
  refine ⟨fun x => if x ∈ H then m else f x, ?_, ?_⟩
  · intro x hx
    change (if x ∈ H then m else f x) < m + 1
    split_ifs with hH
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hf x (Finset.mem_sdiff.mpr ⟨hx, hH⟩))
  · intro x hx y hy hne heq
    by_cases hX : x ∈ H <;> by_cases hY : y ∈ H
    · exact hgood hX hY hne
    · exact ((hf y (Finset.mem_sdiff.mpr ⟨hy, hY⟩)).ne'
        (by simpa only [if_pos hX, if_neg hY] using heq)).elim
    · exact ((hf x (Finset.mem_sdiff.mpr ⟨hx, hX⟩)).ne
        (by simpa only [if_neg hX, if_pos hY] using heq)).elim
    · exact hr x (Finset.mem_sdiff.mpr ⟨hx, hX⟩) y (Finset.mem_sdiff.mpr ⟨hy, hY⟩) hne
        (by simpa only [if_neg hX, if_neg hY] using heq)

/-- Peel groups in layers between successive powers of `q`. While the remainder has
more than `a = q^n` vertices, each new label removes at least `a` from `k * Y.card`.
Thus `k*q` fresh labels suffice to pass from the next layer down to this one. -/
private theorem label_powers {S : Finset ℕ} {R : ℕ → ℕ → Prop} {k : ℕ} (hk : 0 < k)
    (pick : ∀ Y ⊆ S, Y.Nonempty → ∃ H ⊆ Y, Y.card ≤ k * H.card ∧ (H : Set ℕ).Pairwise R)
    (q n : ℕ) : ∀ Y ⊆ S, Y.card ≤ q ^ n → Labelable R Y (1 + n * (k * q)) := by
  induction n with
  | zero =>
    intro Y _ hsize
    rw [pow_zero] at hsize
    refine ⟨fun _ => 0, fun _ _ => by simp, ?_⟩
    intro x hx y hy hne _
    exact (hne (Finset.card_le_one.mp hsize x hx y hy)).elim
  | succ n ih =>
    let a := q ^ n
    let m := 1 + n * (k * q)
    have peel (r : ℕ) : ∀ Y ⊆ S, k * Y.card ≤ k * a + r * a → Labelable R Y (m + r) := by
      induction r with
      | zero =>
        intro Y hYS hb
        have hc : k * Y.card ≤ k * a := by simpa using hb
        exact ih Y hYS (Nat.le_of_mul_le_mul_left hc hk)
      | succ r ihr =>
        intro Y hYS hb
        by_cases hsmall : Y.card ≤ a
        · exact label_mono (Nat.le_add_right m _) (ih Y hYS hsmall)
        obtain ⟨H, hHY, hfrac, hgood⟩ := pick Y hYS (Finset.card_pos.mp (by omega))
        have hc : k * (Y \ H).card ≤ k * a + r * a := by
          have he : k * (Y \ H).card + k * H.card = k * Y.card := by
            rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hHY]
          rw [Nat.succ_mul] at hb
          omega
        exact label_sdiff hgood (ihr _ (Finset.sdiff_subset.trans hYS) hc)
    intro Y hYS hsize
    have hb : k * Y.card ≤ k * a + (k * q) * a := calc
      _ ≤ k * q ^ (n + 1) := Nat.mul_le_mul_left _ hsize
      _ = (k * q) * a := by rw [pow_succ', ← Nat.mul_assoc]
      _ ≤ _ := Nat.le_add_left _ _
    simpa only [m, Nat.succ_mul, Nat.add_assoc] using peel (k * q) Y hYS hb

private theorem label_budget {q : ℕ} (hbig : 20003 ≤ q) :
    1 + 10001 * ((2 * q ^ 36) * q) ≤ q ^ 100 := by
  have hq1 := (by decide : 1 ≤ 20003).trans hbig
  calc
    _ = 1 + 20002 * q ^ 37 := by rw [Nat.mul_assoc 2, ← pow_succ, ← Nat.mul_assoc]
    _ ≤ q ^ 37 + 20002 * q ^ 37 := Nat.add_le_add_right (one_le_pow₀ hq1) _
    _ = 20003 * q ^ 37 := (Nat.add_comm ..).trans (Nat.succ_mul 20002 _).symm
    _ ≤ q * q ^ 37 := Nat.mul_le_mul_right _ hbig
    _ = q ^ 38 := (pow_succ' q 37).symm
    _ ≤ _ := pow_le_pow_right' hq1 (by decide)

set_option linter.unusedVariables false in -- The ambient lower bound is retained in the interface.
/-- Label the vertices of `S` so that distinct vertices with the same label have at
least `q^8000` common neighbors in `U`. Only the upper bound on `W.card` is needed. -/
theorem common_groups {q : ℕ} (hq : 2 ^ 10000 ≤ q) {W S U : Finset ℕ} {E : Edges}
    (ht₁ : q ^ 10000 ≤ W.card) (ht₂ : W.card ≤ q ^ 10001) (hS : S ⊆ W) (hU : U ⊆ W)
    (hd : ∀ x ∈ S, q ^ 9998 ≤ (nbr U E x).card) :
    ∃ f : ℕ → ℕ, (∀ x ∈ S, f x < q ^ 100) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y → q ^ 8000 ≤ ((nbr U E x) ∩ (nbr U E y)).card := by
  have hbig : 20003 ≤ q := (show 20003 ≤ (2 : ℕ) ^ 15 by decide).trans
    ((pow_le_pow_right' (by decide : 1 ≤ (2 : ℕ)) (by decide : 15 ≤ 10000)).trans hq)
  have hq2 := (by decide : 2 ≤ 20003).trans hbig
  have hq0 := (by decide : 0 < 2).trans_le hq2
  let R (x y : ℕ) := q ^ 8000 ≤ (nbr U E x ∩ nbr U E y).card
  change Labelable R S (q ^ 100)
  refine label_mono (label_budget hbig) (label_powers (R := R)
    (Nat.mul_pos (by decide : 0 < 2) (pow_pos hq0 36)) ?_ q 10001 S (Finset.Subset.refl S)
    ((Finset.card_le_card hS).trans ht₂))
  intro Y hYS hne
  exact good_group hq2 hne ((Finset.card_le_card (hYS.trans hS)).trans ht₂)
    ((Finset.card_le_card hU).trans ht₂) (fun x hx => hd x (hYS hx))

end EG
