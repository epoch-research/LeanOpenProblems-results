import Submission.PortDef

/-!
# Finite dependent random choice for port planting

We count ordered tuples with replacement. All estimates are in `ℕ`: the first
moment and probability bounds are stated with their denominators cleared.
-/

namespace E713.Ports

open Finset
open scoped Classical

/-- A point with `d` eligible neighbors is incident to exactly `d ^ card Y` tuples. -/
private theorem row_tuple_count (Y : Type*) {V : Type*} [Fintype Y]
    (S : Finset V) (q : V → Prop) :
    (univ.filter (fun t : Y → ↥S => ∀ i, q (t i : V))).card =
      (S.filter q).card ^ Fintype.card Y := by
  have h : univ.filter (fun t : Y → ↥S => ∀ i, q (t i : V)) =
      Fintype.piFinset (fun _ : Y => S.attach.filter (fun v : ↥S => q (v : V))) := by
    ext t
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset, prod_const, card_univ, filter_attach q S, card_map, card_attach]

/-- Double-count the incidences between `P` and the ordered tuples from `S`. -/
theorem port_tuple_mass_eq (Y : Type*) {V : Type*} [Fintype Y]
    (P S : Finset V) (Q : V → V → Prop) :
    (∑ t : Y → ↥S, (P.filter (fun x => ∀ i, Q x (t i : V))).card) =
      ∑ x ∈ P, (S.filter (Q x)).card ^ Fintype.card Y := by
  calc
    _ = ∑ x ∈ P, (univ.filter (fun t : Y → ↥S => ∀ i, Q x (t i : V))).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := P) (t := univ) (fun x (t : Y → ↥S) => ∀ i, Q x (t i : V))).symm
    _ = _ := sum_congr rfl (fun x _ => row_tuple_count Y S (Q x))

/-- The uniform tuple has at least `P.card / c ^ Fintype.card Y` common neighbors
on average (in denominator-cleared form). -/
theorem port_tuple_mass_le (Y : Type*) {V : Type*} [Fintype Y]
    (P S : Finset V) (Q : V → V → Prop) (c : ℕ)
    (hdeg : ∀ x ∈ P, S.card ≤ c * (S.filter (Q x)).card) :
    P.card * S.card ^ Fintype.card Y ≤ c ^ Fintype.card Y *
      ∑ t : Y → ↥S, (P.filter (fun x => ∀ i, Q x (t i : V))).card := by
  rw [port_tuple_mass_eq, mul_sum]
  apply P.card_nsmul_le_sum
  intro x hx
  simpa only [Nat.mul_pow] using Nat.pow_le_pow_left (hdeg x hx) (Fintype.card Y)

/-- Expose two specified, distinct coordinates. An exceptional tuple is determined
by its ordered bad pair and the values at the remaining coordinates. -/
private theorem fixed_pair_count_le {Y V : Type*} [Fintype Y]
    (S : Finset V) (B : V → V → Prop) (i j : Y) (hij : i ≠ j) :
    (univ.filter (fun t : Y → ↥S => B (t i : V) (t j : V))).card ≤
      ((S ×ˢ S).filter (fun p => B p.1 p.2)).card * S.card ^ (Fintype.card Y - 2) := by
  let rest := ((univ : Finset Y).erase i).erase j
  let D := (S ×ˢ S).filter (fun p => B p.1 p.2)
  let enc (t : Y → ↥S) : (V × V) × (↥rest → ↥S) :=
    (((t i : V), (t j : V)), fun k => t k)
  have hinj : Function.Injective enc := by
    intro t u h
    funext k
    by_cases hki : k = i
    · subst k
      exact Subtype.ext (congrArg (fun z => z.1.1) h)
    by_cases hkj : k = j
    · subst k
      exact Subtype.ext (congrArg (fun z => z.1.2) h)
    exact congrArg (fun z => z.2 ⟨k, by simp [rest, hki, hkj]⟩) h
  have hrest : rest.card = Fintype.card Y - 2 := by
    simp [rest, card_erase_of_mem, hij.symm, Nat.sub_sub]
  calc
    _ ≤ (D ×ˢ (univ : Finset (↥rest → ↥S))).card := by
      apply card_le_card_of_injOn enc _ hinj.injOn
      intro t ht
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(t i).2, (t j).2⟩,
        (mem_filter.mp ht).2⟩, mem_univ _⟩
    _ = _ := by simp [D, hrest]

/-- Union bound over ordered pairs of distinct positions. The bad pairs in `S ×ˢ S`
are also ordered, so this bound does not require `B` to be symmetric. -/
theorem port_bad_tuple_count_le (Y : Type*) {V : Type*} [Fintype Y]
    (S : Finset V) (B : V → V → Prop) :
    (univ.filter (fun t : Y → ↥S => ∃ i j, i ≠ j ∧ B (t i : V) (t j : V))).card ≤
      (Fintype.card Y) ^ 2 * ((S ×ˢ S).filter (fun p => B p.1 p.2)).card *
        S.card ^ (Fintype.card Y - 2) := by
  let I := (univ : Finset (Y × Y)).filter (fun p => p.1 ≠ p.2)
  let E (p : Y × Y) := univ.filter (fun t : Y → ↥S => B (t p.1 : V) (t p.2 : V))
  let D := (S ×ˢ S).filter (fun p => B p.1 p.2)
  have hI : I.card ≤ (Fintype.card Y) ^ 2 := by
    simpa [I, pow_two] using card_filter_le (univ : Finset (Y × Y)) (fun p => p.1 ≠ p.2)
  calc
    _ ≤ (I.biUnion E).card := by
      apply card_le_card
      intro t ht
      obtain ⟨i, j, hij, hb⟩ := (mem_filter.mp ht).2
      exact mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩,
        mem_filter.mpr ⟨mem_univ _, hb⟩⟩
    _ ≤ I.card * (D.card * S.card ^ (Fintype.card Y - 2)) :=
      card_biUnion_le_card_mul I E _ (fun p hp => fixed_pair_count_le S B p.1 p.2 (mem_filter.mp hp).2)
    _ ≤ (Fintype.card Y) ^ 2 * (D.card * S.card ^ (Fintype.card Y - 2)) :=
      Nat.mul_le_mul_right _ hI
    _ = _ := (Nat.mul_assoc ..).symm

/-- Probability version of `port_bad_tuple_count_le`, with denominators cleared. -/
theorem port_bad_tuple_prob_le (Y : Type*) {V : Type*} [Fintype Y]
    (S : Finset V) (B : V → V → Prop) (hY : 2 ≤ Fintype.card Y) :
    (univ.filter (fun t : Y → ↥S => ∃ i j, i ≠ j ∧ B (t i : V) (t j : V))).card *
      S.card ^ 2 ≤ (Fintype.card Y) ^ 2 * ((S ×ˢ S).filter (fun p => B p.1 p.2)).card *
        S.card ^ Fintype.card Y := by
  have h := Nat.mul_le_mul_right (S.card ^ 2) (port_bad_tuple_count_le Y S B)
  rw [Nat.mul_assoc _ (S.card ^ (Fintype.card Y - 2)), Nat.pow_sub_mul_pow S.card hY] at h
  exact h

/-- Discard a small exceptional set from a first-moment bound. Nonemptiness of
its complement is important here: the total weight may be zero. -/
private theorem exists_clean_of_mass {T : Type*} [Fintype T]
    (D : Finset T) (w : T → ℕ) (M C : ℕ)
    (hn : 0 < Fintype.card T) (hc : 0 < C) (hcap : ∀ t, w t ≤ M)
    (hD : 4 * C * D.card ≤ Fintype.card T)
    (hmass : M * Fintype.card T ≤ C * ∑ t, w t) :
    ∃ t ∉ D, M ≤ 2 * C * w t := by
  have h2D : 2 * D.card ≤ Fintype.card T :=
    (Nat.mul_le_mul_right D.card (show 2 ≤ 4 * C by omega)).trans hD
  have hclean : Dᶜ.Nonempty := by
    rw [← card_pos, card_compl]
    omega
  let g (t : T) := 2 * C * w t
  have hbadSum : ∑ t ∈ D, g t ≤ Fintype.card T * M := calc
    _ ≤ D.card * (2 * C * M) :=
      D.sum_le_card_nsmul g _ (fun t _ => Nat.mul_le_mul_left _ (hcap t))
    _ = (2 * C * D.card) * M := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right M
      ((Nat.mul_le_mul_right D.card (show 2 * C ≤ 4 * C by omega)).trans hD)
  by_contra hnone
  have hcleanSum : ∑ t ∈ Dᶜ, g t < Fintype.card T * M := calc
    _ < ∑ _t ∈ Dᶜ, M := sum_lt_sum_of_nonempty hclean (fun t ht =>
      lt_of_not_ge (fun h => hnone ⟨t, mem_compl.mp ht, h⟩))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right M Dᶜ.card_le_univ
  have ht := add_lt_add_of_le_of_lt hbadSum hcleanSum
  rw [sum_add_sum_compl] at ht
  apply ht.not_ge
  calc
    _ = 2 * (M * Fintype.card T) := by ring
    _ ≤ 2 * (C * ∑ t, w t) := Nat.mul_le_mul_left 2 hmass
    _ = ∑ t, g t := by rw [← Nat.mul_assoc, mul_sum]

/-- Finite dependent random choice for port planting. The diagonal of `S ×ˢ S`
is bad, so avoiding bad pairs at distinct positions also gives injectivity. -/
theorem exists_port_tuple (Y : Type*) {V : Type*} [Fintype Y] [Fintype V]
    (P S : Finset V) (Q B : V → V → Prop) (c : ℕ)
    (hY : 2 ≤ Fintype.card Y) (hS : 0 < S.card) (hc : 0 < c)
    (hdeg : ∀ x ∈ P, S.card ≤ c * (S.filter (Q x)).card)
    (hdiag : ∀ v ∈ S, B v v)
    (hbad : 4 * c ^ Fintype.card Y * (Fintype.card Y + 1) ^ 2 *
      ((S ×ˢ S).filter (fun p => B p.1 p.2)).card ≤ S.card ^ 2) :
    ∃ y : Y ↪ V, (∀ i, y i ∈ S) ∧ (Pairwise fun i j => ¬ B (y i) (y j)) ∧
      P.card ≤ 2 * c ^ Fintype.card Y * (P.filter (fun x => ∀ i, Q x (y i))).card := by
  let l := Fintype.card Y
  let C := c ^ l
  let D := univ.filter (fun t : Y → ↥S => ∃ i j, i ≠ j ∧ B (t i : V) (t j : V))
  let A := (S ×ˢ S).filter (fun p => B p.1 p.2)
  let w (t : Y → ↥S) := (P.filter (fun x => ∀ i, Q x (t i : V))).card
  have hN : Fintype.card (Y → ↥S) = S.card ^ l := by simp [l]
  have hD : 4 * C * D.card ≤ Fintype.card (Y → ↥S) := calc
    _ ≤ 4 * C * (l ^ 2 * A.card * S.card ^ (l - 2)) :=
      Nat.mul_le_mul_left _ (port_bad_tuple_count_le Y S B)
    _ ≤ 4 * C * ((l + 1) ^ 2 * A.card * S.card ^ (l - 2)) := by
      gcongr
      omega
    _ = (4 * C * (l + 1) ^ 2 * A.card) * S.card ^ (l - 2) := by ac_rfl
    _ ≤ S.card ^ 2 * S.card ^ (l - 2) := Nat.mul_le_mul_right _ hbad
    _ = _ := by rw [hN, Nat.mul_comm, Nat.pow_sub_mul_pow S.card hY]
  obtain ⟨t, ht, hw⟩ := exists_clean_of_mass D w P.card C (hN ▸ pow_pos hS l)
    (pow_pos hc l) (fun _ => card_filter_le _ _) hD
    (hN ▸ port_tuple_mass_le Y P S Q c hdeg)
  have hpair : Pairwise (fun i j => ¬ B (t i : V) (t j : V)) := by
    intro i j hij hb
    exact ht (mem_filter.mpr ⟨mem_univ _, i, j, hij, hb⟩)
  let y : Y ↪ V := ⟨fun i => (t i : V), by
    intro i j heq
    by_contra hij
    apply hpair hij
    change (t i : V) = (t j : V) at heq
    rw [heq]
    exact hdiag _ (t j).2⟩
  exact ⟨y, fun i => (t i).2, hpair, hw⟩

end E713.Ports
