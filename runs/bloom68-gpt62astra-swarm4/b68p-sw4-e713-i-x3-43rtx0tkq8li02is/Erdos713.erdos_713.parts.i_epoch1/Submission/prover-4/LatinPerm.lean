import Submission.LatinBase

/-!
# Reducing a partial Latin square to permutations

`table_to_almost_commuting` bounds the total square and commutation errors by
`4 * h` and `12 * h * n` respectively, where `h` counts the empty cells of an
`n` by `n` table. No density threshold is needed. `triples_to_almost_commuting`
gives the same bounds directly for a finite set of Latin triples.
-/

namespace Erdos713.Latin

open Finset

variable {X : Type*}

/- Tables and symbol extensions -/

/-- A symbol occurs at most once in each row. -/
def RowUnique (L : X → X → Option X) : Prop :=
  ∀ i A B s, L i A = some s → L i B = some s → A = B

/-- A symbol occurs at most once in each column. -/
def ColUnique (L : X → X → Option X) : Prop :=
  ∀ A i j s, L i A = some s → L j A = some s → i = j

/-- Equal symbols on a diagonal of a filled rectangle force equal symbols on
its other diagonal. -/
def Intercalate (L : X → X → Option X) : Prop :=
  ∀ a b A B s t u, L a A = some s → L b B = some s →
    L a B = some t → L b A = some u → t = u

variable [Fintype X]

/-- Number of cells equal to `none`, counted one column at a time. -/
noncomputable def missingCells (L : X → X → Option X) : ℕ := by
  classical exact ∑ A, (univ.filter fun i => L i A = none).card

/-- The original domain of the partial permutation belonging to `s`. -/
noncomputable def presentRows (L : X → X → Option X) (s : X) : Finset X := by
  classical exact univ.filter fun i => ∃ A, L i A = some s

@[simp] theorem mem_presentRows (L : X → X → Option X) (s i : X) :
    i ∈ presentRows L s ↔ ∃ A, L i A = some s := by
  classical simp [presentRows]

/-- Extend the row-to-column partial bijection for each symbol. The two
projections on the set of its occurrences are both injections. -/
theorem exists_symbol_perms (L : X → X → Option X) (hr : RowUnique L) (hc : ColUnique L) :
    ∃ p : X → Equiv.Perm X, ∀ s i A, L i A = some s → p s i = A := by
  classical
  suffices H : ∀ s, ∃ g : Equiv.Perm X, ∀ i A, L i A = some s → g i = A by
    choose p hp using H
    exact ⟨p, hp⟩
  intro s
  let D := {z : X × X // L z.1 z.2 = some s}
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair (fun z : D => z.val.1)
    (fun z : D => z.val.2) (by
      rintro ⟨⟨i, A⟩, hA⟩ ⟨⟨j, B⟩, hB⟩ hij
      change i = j at hij
      subst j
      exact Subtype.ext (Prod.ext rfl (hr i A B s hA hB))) (by
      rintro ⟨⟨i, A⟩, hi⟩ ⟨⟨j, B⟩, hj⟩ hAB
      change A = B at hAB
      subst B
      exact Subtype.ext (Prod.ext (hc A i j s hi hj) rfl))
  exact ⟨g, fun i A h => hg ⟨(i, A), h⟩⟩

private theorem cell_of_present {L : X → X → Option X} {p : X → Equiv.Perm X}
    (hp : ∀ s i A, L i A = some s → p s i = A) {s i : X} (hi : i ∈ presentRows L s) :
    L i (p s i) = some s := by
  obtain ⟨A, hA⟩ := (mem_presentRows L s i).mp hi
  rwa [hp s i A hA]

private theorem valid_of_extending {L : X → X → Option X} {p : X → Equiv.Perm X}
    (hp : ∀ s i A, L i A = some s → p s i = A) : Valid p (presentRows L) := by
  intro s t i hs ht he
  exact Option.some.inj ((cell_of_present hp hs).symm.trans (he ▸ cell_of_present hp ht))

/-- The indicator of a proposition, as a natural number. -/
private noncomputable def hit (P : Prop) : ℕ := by classical exact if P then 1 else 0

private theorem sum_hit (P : X → Prop) [DecidablePred P] :
    (∑ x, hit (P x)) = (univ.filter P).card := by
  classical
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [hit, hx]

private theorem sum_notMem (S : Finset X) :
    (∑ x, hit (x ∉ S)) = (Fintype.card X - S.card) := by
  classical
  rw [sum_hit, ← Finset.card_compl S]
  congr 1
  ext
  simp

private theorem holes_sum (ok : X → Finset X) :
    holes ok = ∑ s, ∑ i, hit (i ∉ ok s) := by
  classical simp [holes, sum_notMem, Finset.card_compl]

private theorem missing_sum (L : X → X → Option X) :
    missingCells L = ∑ A, ∑ i, hit (L i A = none) := by
  classical simp only [missingCells, sum_hit]

/-- Row by row, the occurring symbols are in bijection with the filled
columns. Thus the count of holes in the symbol domains is the cell count. -/
theorem holes_presentRows (L : X → X → Option X) (hr : RowUnique L) (hc : ColUnique L) :
    holes (presentRows L) = missingCells L := by
  classical
  obtain ⟨p, hp⟩ := exists_symbol_perms L hr hc
  have hv := valid_of_extending hp
  rw [holes_sum, missing_sum, Finset.sum_comm, Finset.sum_comm (f := fun A i => hit (L i A = none))]
  apply sum_congr rfl
  intro i _
  let S := univ.filter fun s => i ∈ presentRows L s
  let T := univ.filter fun A => L i A ≠ none
  have eqCard : S.card = T.card := by
    apply Finset.card_nbij (fun s => p s i)
    · intro s hs
      have h := cell_of_present hp (mem_filter.mp hs).2
      simp [T, h]
    · intro s hs t ht he
      exact hv s t i (mem_filter.mp hs).2 (mem_filter.mp ht).2 he
    · intro A hA
      cases h : L i A with
      | none => exact False.elim ((mem_filter.mp hA).2 h)
      | some s => exact ⟨s, mem_filter.mpr ⟨mem_univ _, (mem_presentRows ..).mpr ⟨A, h⟩⟩,
          hp s i A h⟩
  calc
    (∑ s, hit (i ∉ presentRows L s)) = ∑ s, hit (s ∉ S) := by simp [S]
    _ = Fintype.card X - S.card := sum_notMem S
    _ = Fintype.card X - T.card := by rw [eqCard]
    _ = ∑ A, hit (A ∉ T) := (sum_notMem T).symm
    _ = ∑ A, hit (L i A = none) := by simp [T]

/- Counting defective rectangles -/

private theorem dh_sum (g k : Equiv.Perm X) :
    dh g k = ∑ i, hit (g i ≠ k i) := by
  classical rw [sum_hit]; rfl

private def rel (p : X → Equiv.Perm X) (s t : X) : Equiv.Perm X := (p s)⁻¹ * p t

private theorem rectangle_square {L : X → X → Option X} {p : X → Equiv.Perm X}
    (hp : ∀ s i A, L i A = some s → p s i = A) (hr : Intercalate L) {s t i : X}
    (hi : i ∈ presentRows L s) (ht : i ∈ presentRows L t)
    (hj : rel p s t i ∈ presentRows L s) (hm : L (rel p s t i) (p s i) ≠ none) :
    rel p s t (rel p s t i) = i := by
  let j := rel p s t i
  have he : p s j = p t i := (p s).apply_symm_apply _
  have hsj : L j (p t i) = some s := he ▸ cell_of_present hp hj
  cases h : L j (p s i) with
  | none => exact (hm h).elim
  | some u =>
    have htu := hr i j (p s i) (p t i) s t u (cell_of_present hp hi) hsj (cell_of_present hp ht) h
    subst u
    change (p s).symm (p t j) = i
    rw [hp t j _ h, Equiv.symm_apply_apply]

private theorem hit_le_four {P A B C D : Prop} (h : P → A ∨ B ∨ C ∨ D) :
    hit P ≤ hit A + hit B + hit C + hit D := by
  classical
  by_cases hp : P
  · rcases h hp with hx | hx | hx | hx <;> simp [hit, hp, hx] <;> omega
  · simp [hit, hp]

private theorem square_charge {L : X → X → Option X} {p : X → Equiv.Perm X}
    (hp : ∀ s i A, L i A = some s → p s i = A) (hr : Intercalate L) (s t i : X) :
    hit (rel p s t (rel p s t i) ≠ i) ≤
      hit (i ∉ presentRows L s) + hit (i ∉ presentRows L t) +
      hit (rel p s t i ∉ presentRows L s) +
      hit (i ∈ presentRows L t ∧ L (rel p s t i) (p s i) = none) := by
  classical
  apply hit_le_four
  intro hb
  by_cases hi : i ∈ presentRows L s
  · by_cases ht : i ∈ presentRows L t
    · by_cases hj : rel p s t i ∈ presentRows L s
      · by_cases hm : L (rel p s t i) (p s i) = none
        · exact Or.inr (Or.inr (Or.inr ⟨ht, hm⟩))
        · exact (hb (rectangle_square hp hr hi ht hj hm)).elim
      · exact Or.inr (Or.inr (Or.inl hj))
    · exact Or.inr (Or.inl ht)
  · exact Or.inl hi

/-- With `s,i` fixed, the missing fourth corners charged by valid `t` lie in
column `p s i`, and their row indices are all different. -/
private theorem fourth_row {L : X → X → Option X} {p : X → Equiv.Perm X}
    (hv : Valid p (presentRows L)) (s i : X) :
    (∑ t, hit (i ∈ presentRows L t ∧ L (rel p s t i) (p s i) = none)) ≤
      ∑ j, hit (L j (p s i) = none) := by
  classical
  rw [sum_hit, sum_hit]
  apply card_le_card_of_injOn (fun t => rel p s t i)
  · intro t ht
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2.2⟩
  · intro t ht u hu he
    exact hv t u i (mem_filter.mp ht).2.1 (mem_filter.mp hu).2.1 ((p s).symm.injective he)

private theorem fourth_sum {L : X → X → Option X} {p : X → Equiv.Perm X}
    (hv : Valid p (presentRows L)) (s : X) :
    (∑ t, ∑ i, hit (i ∈ presentRows L t ∧ L (rel p s t i) (p s i) = none)) ≤ missingCells L := by
  classical
  rw [sum_comm, missing_sum]
  calc
    _ ≤ ∑ i, ∑ j, hit (L j (p s i) = none) := sum_le_sum fun i _ => fourth_row hv s i
    _ = _ := Equiv.sum_comp (p s) fun A => ∑ j, hit (L j A = none)

/-- The total square defect of the relative permutations before normalization.
Three of the four charges range over holes in symbol domains. For the fourth,
fixing `s` and the empty cell determines both `i` and the valid `t`. -/
theorem relative_square_sum_le (L : X → X → Option X) (hr : RowUnique L) (hc : ColUnique L)
    (hrect : Intercalate L) (p : X → Equiv.Perm X) (hp : ∀ s i A, L i A = some s → p s i = A) :
    (∑ s, ∑ t, dh (((p s)⁻¹ * p t) * ((p s)⁻¹ * p t)) 1) ≤
      4 * missingCells L * Fintype.card X := by
  classical
  let w (s : X) := ∑ i, hit (i ∉ presentRows L s)
  have hw : (∑ s, w s) = missingCells L := (holes_sum _).symm.trans (holes_presentRows L hr hc)
  have hj (s t) : (∑ i, hit (rel p s t i ∉ presentRows L s)) = w s :=
    Equiv.sum_comp (rel p s t) fun i => hit (i ∉ presentRows L s)
  have hs (s) : (∑ t, dh (rel p s t * rel p s t) 1) ≤
      Fintype.card X * w s + missingCells L + Fintype.card X * w s + missingCells L := by
    calc
      _ ≤ ∑ t, ∑ i, (hit (i ∉ presentRows L s) + hit (i ∉ presentRows L t) +
            hit (rel p s t i ∉ presentRows L s) +
            hit (i ∈ presentRows L t ∧ L (rel p s t i) (p s i) = none)) := by
        apply sum_le_sum
        intro t _
        rw [dh_sum]
        exact sum_le_sum fun i _ => square_charge hp hrect s t i
      _ = Fintype.card X * w s + missingCells L + Fintype.card X * w s +
            (∑ t, ∑ i, hit (i ∈ presentRows L t ∧ L (rel p s t i) (p s i) = none)) := by
        simp only [sum_add_distrib, hj, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
        rw [← hw]
      _ ≤ _ := Nat.add_le_add_left (fourth_sum (valid_of_extending hp) s) _
  calc
    _ ≤ ∑ s, (Fintype.card X * w s + missingCells L + Fintype.card X * w s + missingCells L) :=
      sum_le_sum fun s _ => hs s
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, hw, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
      ring

/- Normalization and Hamming error bounds -/

private theorem perm_triangle (g h k : Equiv.Perm X) : dh g k ≤ dh g h + dh h k := by
  classical exact hammingDist_triangle (g : X → X) h k

private theorem perm_symmetry (g h : Equiv.Perm X) : dh g h = dh h g := by
  classical exact hammingDist_comm (g : X → X) h

private theorem perm_right (g h k : Equiv.Perm X) : dh (g * k) (h * k) = dh g h := by
  rw [dh_sum, dh_sum]
  exact Equiv.sum_comp k fun i => hit (g i ≠ h i)

private theorem inverse_error (g : Equiv.Perm X) : dh g g⁻¹ = dh (g * g) 1 := by
  simpa only [inv_mul_cancel] using (perm_right g g⁻¹ g).symm

/-- Compare `g * h` to `g⁻¹ * h`, then to its inverse `h⁻¹ * g`, and finally
to `h * g`. Each of the three changes costs one square defect. -/
private theorem commutation_charge (g h : Equiv.Perm X) :
    dh (g * h) (h * g) ≤ dh (g * g) 1 + dh (h * h) 1 + dh ((g⁻¹ * h) * (g⁻¹ * h)) 1 := by
  let r := g⁻¹ * h
  have A : dh (g * h) r = dh (g * g) 1 := (perm_right g g⁻¹ h).trans (inverse_error g)
  have B : dh r (h⁻¹ * g) = dh (r * r) 1 := by
    simpa only [r, mul_inv_rev, inv_inv] using inverse_error r
  have C : dh (h⁻¹ * g) (h * g) = dh (h * h) 1 := by
    rw [perm_right, perm_symmetry, inverse_error]
  calc
    _ ≤ dh (g * h) r + dh r (h * g) := perm_triangle _ _ _
    _ ≤ dh (g * h) r + (dh r (h⁻¹ * g) + dh (h⁻¹ * g) (h * g)) :=
      Nat.add_le_add_left (perm_triangle _ _ _) _
    _ = _ := by rw [A, B, C]; dsimp only [r]; omega

/-- An average bound for relative square defects yields absolute square and
commutation bounds after a single common change of columns. -/
theorem normalize_relative_errors [Nonempty X] (p : X → Equiv.Perm X) (k : ℕ)
    (hd : (∑ s, ∑ t, dh (((p s)⁻¹ * p t) * ((p s)⁻¹ * p t)) 1) ≤ k * Fintype.card X) :
    ∃ a : X, selfErr (fun t => (p a)⁻¹ * p t) ≤ k ∧
      commErr (fun t => (p a)⁻¹ * p t) ≤ 3 * k * Fintype.card X := by
  classical
  let R (s t : X) := dh (rel p s t * rel p s t) 1
  have hsum : (∑ s, ∑ t, R s t) ≤ ∑ _ : X, k := by
    simpa only [R, rel, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_comm (Fintype.card X) k]
      using hd
  obtain ⟨a, _, ha⟩ := exists_le_of_sum_le univ_nonempty hsum
  refine ⟨a, ha, ?_⟩
  let q (t : X) := rel p a t
  have hrel (s t : X) : (q s)⁻¹ * q t = rel p s t := by simp [q, rel, mul_assoc]
  have hcomm (s t : X) : dh (q s * q t) (q t * q s) ≤ R a s + R a t + R s t := by
    simpa only [hrel] using commutation_charge (q s) (q t)
  calc
    commErr q ≤ ∑ s, ∑ t, (R a s + R a t + R s t) :=
      sum_le_sum fun s _ => sum_le_sum fun t _ => hcomm s t
    _ = Fintype.card X * (∑ t, R a t) + Fintype.card X * (∑ t, R a t) + (∑ s, ∑ t, R s t) := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← mul_sum]
    _ ≤ Fintype.card X * k + Fintype.card X * k + k * Fintype.card X :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ ha)) hd
    _ = _ := by ring

/-- Strong form of the reduction: the domains are the original symbol domains,
and one common permutation `e` of the columns recovers every original entry. -/
theorem table_reduction_with_columns [Nonempty X] (L : X → X → Option X)
    (hr : RowUnique L) (hc : ColUnique L) (hrect : Intercalate L) :
    ∃ (e : Equiv.Perm X) (p : X → Equiv.Perm X),
      (∀ s i A, L i A = some s ↔ i ∈ presentRows L s ∧ p s i = e A) ∧
      Valid p (presentRows L) ∧ selfErr p ≤ 4 * missingCells L ∧
      commErr p ≤ 12 * missingCells L * Fintype.card X := by
  obtain ⟨g, hg⟩ := exists_symbol_perms L hr hc
  obtain ⟨a, ha, hb⟩ := normalize_relative_errors g (4 * missingCells L)
    (relative_square_sum_le L hr hc hrect g hg)
  let e := (g a)⁻¹
  refine ⟨e, fun s => e * g s, ?_, ?_, ha, ?_⟩
  · intro s i A
    constructor
    · intro h
      exact ⟨(mem_presentRows ..).mpr ⟨A, h⟩, congrArg e (hg s i A h)⟩
    · rintro ⟨hi, he⟩
      exact e.injective he ▸ cell_of_present hg hi
  · intro s t i hs ht he
    exact valid_of_extending hg s t i hs ht (e.injective he)
  · simpa only [e, ← mul_assoc, show (3 : ℕ) * 4 = 12 by rfl] using hb

/-- Finite quantitative reduction from a partial Latin square satisfying the
intercalate rule. The bounds use the actual number of empty cells, not an
upper bound on their density. -/
theorem table_to_almost_commuting [Nonempty X] (L : X → X → Option X)
    (hr : RowUnique L) (hc : ColUnique L) (hrect : Intercalate L) :
    ∃ (p : X → Equiv.Perm X) (ok : X → Finset X),
      Valid p ok ∧ holes ok = missingCells L ∧ selfErr p ≤ 4 * missingCells L ∧
      commErr p ≤ 12 * missingCells L * Fintype.card X := by
  obtain ⟨_, p, _, hv, hs, hc'⟩ := table_reduction_with_columns L hr hc hrect
  exact ⟨p, presentRows L, hv, holes_presentRows L hr hc, hs, hc'⟩

/- Finite sets of Latin triples -/

/-- Build a table from `(row, column, symbol)` triples by choosing a symbol
in each occupied cell. Under cell uniqueness the choice is immaterial. -/
noncomputable def tableOfTriples (T : Finset (X × X × X)) (i A : X) : Option X := by
  classical exact if h : ∃ s, (i, A, s) ∈ T then some h.choose else none

theorem tableOfTriples_eq_some (T : Finset (X × X × X))
    (hcell : ∀ i A s t, (i, A, s) ∈ T → (i, A, t) ∈ T → s = t) (i A s : X) :
    tableOfTriples T i A = some s ↔ (i, A, s) ∈ T := by
  classical
  by_cases h : ∃ t, (i, A, t) ∈ T
  · rw [tableOfTriples, dif_pos h, Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, hcell i A _ s h.choose_spec⟩
  · simp only [tableOfTriples, dif_neg h, reduceCtorEq, false_iff]
    exact fun hs => h ⟨s, hs⟩

/-- The empty-cell count is the ambient number of cells minus the number
of triples as soon as each cell carries at most one symbol. -/
theorem missingCells_tableOfTriples (T : Finset (X × X × X))
    (hcell : ∀ i A s t, (i, A, s) ∈ T → (i, A, t) ∈ T → s = t) :
    missingCells (tableOfTriples T) = Fintype.card X ^ 2 - T.card := by
  classical
  let S := univ.filter fun z : X × X => ∃ t, (z.1, z.2, t) ∈ T
  have hc : T.card = S.card := by
    apply card_nbij (fun z : X × X × X => (z.1, z.2.1))
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _, z.2.2, hz⟩
    · rintro ⟨i, A, s⟩ hs ⟨j, B, t⟩ ht he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact congrArg (fun u => (i, A, u)) (hcell i A s t hs ht)
    · rintro ⟨i, A⟩ h
      obtain ⟨t, ht⟩ := (mem_filter.mp h).2
      exact ⟨(i, A, t), ht, rfl⟩
  have hempty (i A : X) : tableOfTriples T i A = none ↔ (i, A) ∉ S := by
    by_cases h : ∃ s, (i, A, s) ∈ T <;> simp [tableOfTriples, S, h]
  calc
    missingCells (tableOfTriples T) = ∑ A, ∑ i, hit ((i, A) ∉ S) := by simp_rw [missing_sum, hempty]
    _ = ∑ z : X × X, hit (z ∉ S) :=
      (Fintype.sum_prod_type_right (fun z : X × X => hit (z ∉ S))).symm
    _ = Fintype.card (X × X) - S.card := sum_notMem S
    _ = _ := by rw [Fintype.card_prod, ← hc, pow_two]

/-- Version with the input and all Latin/intercalate hypotheses directly in
terms of membership of a finite set of triples. -/
theorem triples_to_almost_commuting [Nonempty X] (T : Finset (X × X × X))
    (hcell : ∀ i A s t, (i, A, s) ∈ T → (i, A, t) ∈ T → s = t)
    (hr : ∀ i A B s, (i, A, s) ∈ T → (i, B, s) ∈ T → A = B)
    (hc : ∀ A i j s, (i, A, s) ∈ T → (j, A, s) ∈ T → i = j)
    (hrect : ∀ a b A B s t u, (a, A, s) ∈ T → (b, B, s) ∈ T →
      (a, B, t) ∈ T → (b, A, u) ∈ T → t = u) :
    ∃ (p : X → Equiv.Perm X) (ok : X → Finset X),
      Valid p ok ∧ holes ok = Fintype.card X ^ 2 - T.card ∧
      selfErr p ≤ 4 * (Fintype.card X ^ 2 - T.card) ∧
      commErr p ≤ 12 * (Fintype.card X ^ 2 - T.card) * Fintype.card X := by
  have he := tableOfTriples_eq_some T hcell
  have hr' : RowUnique (tableOfTriples T) := by simpa only [RowUnique, he] using hr
  have hc' : ColUnique (tableOfTriples T) := by simpa only [ColUnique, he] using hc
  have hrect' : Intercalate (tableOfTriples T) := by simpa only [Intercalate, he] using hrect
  simpa only [missingCells_tableOfTriples T hcell] using
    table_to_almost_commuting (tableOfTriples T) hr' hc' hrect'

end Erdos713.Latin
