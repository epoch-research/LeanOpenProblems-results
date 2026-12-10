import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Pruning and normalizing an approximate characteristic-two Latin square

`cell i x = some a` means that row `i`, column `x` contains the symbol `a`.
`Laws` only constrains filled entries; its rectangle axiom only needs to be
checked on *distinct* rows and columns.  The three copies of the same finite
type `X` may be obtained by independently labeling rows, columns and symbols.

For `m = Fintype.card X`, `HoleBound cell ε` allows at most `ε*m²` holes,
`GoodRows cell τ` retains rows with at most `τ*m` holes, and `rawDist` (below)
counts disagreements without dividing by `m`.

`exists_normalized_rows` gives the count, a base and symbol relabeling, and the
three Hamming estimates together. Alternatively, set `C := L.normalize H hετ`
or use `L.normalizeAt base` at a specified good row. Then use `C.col_inj L`,
`C.agreements_le L`, `C.separated L`, `C.relative_square L`, `C.square L`, and
`C.commute L`. All these bounds hold for *any* completion satisfying `C.agrees`
and `C.base_id`. `HoleBound.column_holes_le` supplies a columnwise hole budget.
-/

namespace Erdos713.LatinRows

open Finset
open scoped Classical BigOperators

noncomputable section

variable {X : Type*}

/-- There is an original entry, rather than a completion, at this position. -/
def Filled (cell : X → X → Option X) (i x : X) : Prop := ∃ a, cell i x = some a

/-- Partial Latinity and the diagonal implication on completely filled rectangles.
In the rectangle, `cell i y = cell j x = some c` is the crossing equality. -/
structure Laws (cell : X → X → Option X) : Prop where
  row_inj : ∀ {i x y a}, cell i x = some a → cell i y = some a → x = y
  col_inj : ∀ {i j x a}, cell i x = some a → cell j x = some a → i = j
  rectangle : ∀ {i j x y a b c}, i ≠ j → x ≠ y →
    cell i x = some a → cell i y = some c → cell j x = some c → cell j y = some b → a = b

@[simp] theorem not_filled_iff {cell : X → X → Option X} {i x : X} :
    ¬ Filled cell i x ↔ cell i x = none := by cases h : cell i x <;> simp [Filled, h]

/-- Allow degenerate rectangles without adding any assumption to `Laws`. -/
theorem Laws.diagonal {cell : X → X → Option X} (L : Laws cell) {i j x y a b c : X}
    (hix : cell i x = some a) (hiy : cell i y = some c)
    (hjx : cell j x = some c) (hjy : cell j y = some b) : a = b := by
  by_cases hij : i = j
  · subst j
    exact (Option.some.inj (hix.symm.trans hjx)).trans (Option.some.inj (hiy.symm.trans hjy))
  by_cases hxy : x = y
  · subst y
    exact (Option.some.inj (hix.symm.trans hiy)).trans (Option.some.inj (hjx.symm.trans hjy))
  exact L.rectangle hij hxy hix hiy hjx hjy

variable [Fintype X]

/-- The missing columns of an original row. -/
def holes (cell : X → X → Option X) (i : X) : Finset X := univ.filter fun x => cell i x = none

@[simp] theorem mem_holes {cell : X → X → Option X} {i x : X} :
    x ∈ holes cell i ↔ cell i x = none := by simp [holes]

theorem filled_iff_not_mem_holes {cell : X → X → Option X} {i x : X} :
    Filled cell i x ↔ x ∉ holes cell i := by cases h : cell i x <;> simp [Filled, h]

/-- Rowwise count of missing cells in the whole square. -/
def totalHoles (cell : X → X → Option X) : ℕ := ∑ i, (holes cell i).card

/-- Equivalent single count over the square, for use with a hypothesis on pairs. -/
theorem totalHoles_eq_card_filter (cell : X → X → Option X) :
    totalHoles cell = (univ.filter fun z : X × X => cell z.1 z.2 = none).card := by
  simp only [totalHoles, holes, card_filter, Fintype.sum_prod_type]

/-- The exact fraction of missing cells (zero by convention when `X` is empty). -/
def holeDensity (cell : X → X → Option X) : ℝ := totalHoles cell / (Fintype.card X : ℝ)^2

/-- The pruning result also works with an upper bound, not necessarily the exact density. -/
def HoleBound (cell : X → X → Option X) (ε : ℝ) : Prop :=
  (totalHoles cell : ℝ) ≤ ε * (Fintype.card X : ℝ)^2

theorem holeBound_holeDensity (cell : X → X → Option X) : HoleBound cell (holeDensity cell) := by
  cases isEmpty_or_nonempty X with
  | inl h => simp [HoleBound, holeDensity, totalHoles]
  | inr h =>
    have hm : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [HoleBound, holeDensity, hm]

theorem HoleBound.nonneg [Nonempty X] {cell : X → X → Option X} {ε : ℝ} (H : HoleBound cell ε) :
    0 ≤ ε := by
  have hm : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans H) (sq_pos_of_pos hm)

/-- Rows with `≤ τ*m` holes. No integrality restriction on the cutoff is needed. -/
def goodRows (cell : X → X → Option X) (τ : ℝ) : Finset X :=
  univ.filter fun i => ((holes cell i).card : ℝ) ≤ τ * Fintype.card X

/-- Finite index type of the retained rows. -/
abbrev GoodRows (cell : X → X → Option X) (τ : ℝ) := ↥(goodRows cell τ)

@[simp] theorem mem_goodRows {cell : X → X → Option X} {τ : ℝ} {i : X} :
    i ∈ goodRows cell τ ↔ ((holes cell i).card : ℝ) ≤ τ * Fintype.card X := by simp [goodRows]

theorem goodRow_holes_le {cell : X → X → Option X} {τ : ℝ} (i : GoodRows cell τ) :
    ((holes cell i).card : ℝ) ≤ τ * Fintype.card X := mem_goodRows.mp i.property

/-- Total holes in good rows are charged only once, even if counted by columns. -/
theorem sum_holes_goodRows_le (cell : X → X → Option X) (τ : ℝ) :
    (∑ i : GoodRows cell τ, (holes cell i).card) ≤ totalHoles cell := by
  calc
    _ = ∑ i ∈ goodRows cell τ, (holes cell i).card := sum_attach _ _
    _ ≤ totalHoles cell := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)

theorem sum_column_holes_goodRows_le (cell : X → X → Option X) (τ : ℝ) :
    (∑ x, (univ.filter fun i : GoodRows cell τ => ¬ Filled cell i x).card) ≤ totalHoles cell := by
  calc
    _ = ∑ i : GoodRows cell τ, (univ.filter fun x => ¬ Filled cell i x).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun (i : GoodRows cell τ) x => ¬ Filled cell i x)).symm
    _ ≤ totalHoles cell := by simpa [holes] using sum_holes_goodRows_le cell τ

/-- The real-valued budget for the packing step. Unfilled positions in *good*
rows can be counted by columns and all charged to the original hole bound. -/
theorem HoleBound.column_holes_le {cell : X → X → Option X} {ε : ℝ} (H : HoleBound cell ε) (τ : ℝ) :
    (∑ x, ((univ.filter fun i : GoodRows cell τ => ¬ Filled cell i x).card : ℝ)) ≤
      ε * (Fintype.card X : ℝ)^2 := by
  apply le_trans _ H
  exact_mod_cast sum_column_holes_goodRows_le cell τ

/-- Markov's inequality for the number of discarded rows. This multiplicative
form needs no positivity assumptions. -/
theorem badRows_mass_le (cell : X → X → Option X) (τ : ℝ) :
    ((Fintype.card X : ℝ) - Fintype.card (GoodRows cell τ)) * (τ * Fintype.card X) ≤
      totalHoles cell := by
  let B := univ.filter fun i => ¬ ((holes cell i).card : ℝ) ≤ τ * Fintype.card X
  have hcount : (goodRows cell τ).card + B.card = Fintype.card X := card_filter_add_card_filter_not _
  have hb : ((goodRows cell τ).card : ℝ) + (B.card : ℝ) = (Fintype.card X : ℝ) := by
    exact_mod_cast hcount
  rw [Fintype.card_coe, ← hb, add_sub_cancel_left]
  calc
    _ = ∑ _i ∈ B, (τ * Fintype.card X) := by simp [hb]
    _ ≤ ∑ i ∈ B, ((holes cell i).card : ℝ) :=
      sum_le_sum fun _ hi => le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)
    _ ≤ ∑ i, ((holes cell i).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := by simp [totalHoles]

/-- If the whole square has at most `ε*m²` holes, retain at least `(1-ε/τ)*m` rows. -/
theorem card_goodRows_lower {cell : X → X → Option X} {ε τ : ℝ}
    (H : HoleBound cell ε) (hτ : 0 < τ) :
    (1 - ε / τ) * Fintype.card X ≤ (Fintype.card (GoodRows cell τ) : ℝ) := by
  by_cases hm : Fintype.card X = 0
  · simp [hm]
  have hm' : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h := (badRows_mass_le cell τ).trans H
  rw [← mul_assoc, pow_two, ← mul_assoc] at h
  have h' := le_of_mul_le_mul_right h hm'
  have hb := (le_div_iff₀ hτ).mpr h'
  rw [mul_div_right_comm] at hb
  linarith

/-- If there are no holes then no row is discarded, even at cutoff `τ=0`. -/
theorem card_goodRows_of_zero {cell : X → X → Option X} {τ : ℝ}
    (H : HoleBound cell 0) (hτ : 0 ≤ τ) : Fintype.card (GoodRows cell τ) = Fintype.card X := by
  have hz : totalHoles cell = 0 := by simpa [HoleBound] using H
  have he : goodRows cell τ = univ := eq_univ_of_forall fun i => by
    have hi : (holes cell i).card ≤ totalHoles cell :=
      single_le_sum (f := fun k => (holes cell k).card) (fun k _ => Nat.zero_le _) (mem_univ i)
    rw [hz] at hi
    simp [Nat.le_zero.mp hi, mul_nonneg hτ (Nat.cast_nonneg (Fintype.card X))]
  rw [Fintype.card_coe, he, card_univ]

/-- A good base exists at any cutoff at least the global density bound. The
nonstrict `ε ≤ τ` includes `ε=τ=0`; positive order is needed for a base row. -/
theorem nonempty_goodRows [Nonempty X] {cell : X → X → Option X} {ε τ : ℝ}
    (H : HoleBound cell ε) (hετ : ε ≤ τ) : Nonempty (GoodRows cell τ) := by
  by_contra h
  have hall (i : X) : τ * Fintype.card X < ((holes cell i).card : ℝ) :=
    lt_of_not_ge fun hi => h ⟨⟨i, mem_goodRows.mpr hi⟩⟩
  have hlt : τ * (Fintype.card X : ℝ)^2 < totalHoles cell := calc
    _ = ∑ _i : X, (τ * Fintype.card X) := by simp; ring
    _ < ∑ i, ((holes cell i).card : ℝ) := sum_lt_sum_of_nonempty univ_nonempty fun i _ => hall i
    _ = _ := by simp [totalHoles]
  exact hlt.not_ge (H.trans (mul_le_mul_of_nonneg_right hετ (sq_nonneg _)))

/-! ## Extending the rows and choosing coordinates on symbols -/

variable {cell : X → X → Option X} {τ : ℝ}

/-- Any one partial row extends to a permutation, with no density hypothesis. -/
theorem Laws.exists_row_completion (L : Laws cell) (i : X) :
    ∃ σ : Equiv.Perm X, ∀ x a, cell i x = some a → σ x = a := by
  let D := {x : X // Filled cell i x}
  let f (x : D) : X := x.property.choose
  have hf (x : D) : cell i x = some (f x) := x.property.choose_spec
  have hinj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (L.row_inj ((hf x).trans (congrArg some h)) (hf y))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair ((↑) : D → X) f Subtype.val_injective hinj
  refine ⟨σ, fun x a ha => ?_⟩
  let u : D := ⟨x, a, ha⟩
  exact (hσ u).trans (Option.some.inj ((hf u).symm.trans ha))

/-- The chosen completion in the original labeling of symbols. -/
def Laws.completeRow (L : Laws cell) (i : X) : Equiv.Perm X := (L.exists_row_completion i).choose

theorem Laws.completeRow_agrees (L : Laws cell) (i : X) {x a : X} (ha : cell i x = some a) :
    L.completeRow i x = a := (L.exists_row_completion i).choose_spec x a ha

/-- A common symbol relabeling and a family of completed rows. `relabel` maps
original symbols to the new ones, so that `p` maps columns to new symbols. -/
structure NormalizedRows (cell : X → X → Option X) (τ : ℝ) where
  base : GoodRows cell τ
  relabel : Equiv.Perm X
  p : GoodRows cell τ → Equiv.Perm X
  base_id : p base = 1
  agrees : ∀ (i : GoodRows cell τ) {x a : X}, cell i x = some a → p i x = relabel a

/-- Normalize at *any* specified retained row. The symbol relabeling is the
inverse of its completed permutation. Multiplication of permutations is composition. -/
def Laws.normalizeAt (L : Laws cell) (base : GoodRows cell τ) : NormalizedRows cell τ where
  base := base
  relabel := (L.completeRow base)⁻¹
  p i := (L.completeRow base)⁻¹ * L.completeRow i
  base_id := inv_mul_cancel _
  agrees := by intro i x a h; rw [Equiv.Perm.mul_apply, L.completeRow_agrees i h]

@[simp] theorem Laws.normalizeAt_base (L : Laws cell) (base : GoodRows cell τ) :
    (L.normalizeAt base).base = base := rfl

theorem Laws.normalizeAt_relabel (L : Laws cell) (base : GoodRows cell τ) :
    (L.normalizeAt base).relabel = (L.completeRow base)⁻¹ := rfl

theorem Laws.normalizeAt_p (L : Laws cell) (base i : GoodRows cell τ) :
    (L.normalizeAt base).p i = (L.completeRow base)⁻¹ * L.completeRow i := rfl

/-- Obtain completed, normalized rows directly from a global hole bound. -/
def Laws.normalize [Nonempty X] (L : Laws cell) {ε : ℝ} (H : HoleBound cell ε) (hετ : ε ≤ τ) :
    NormalizedRows cell τ := L.normalizeAt (nonempty_goodRows H hετ).some

namespace NormalizedRows

variable (C : NormalizedRows cell τ)

/-- Column injectivity holds on original filled cells, not necessarily on new entries. -/
theorem col_inj (L : Laws cell) (x : X) (i j : GoodRows cell τ)
    (hi : Filled cell i x) (hj : Filled cell j x) (he : C.p i x = C.p j x) : i = j := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  have h : a = b := C.relabel.injective ((C.agrees i ha).symm.trans (he.trans (C.agrees j hb)))
  exact Subtype.ext (L.col_inj (h ▸ ha) hb)

/-- Transfer the fully filled rectangle law to the relabeled permutations. -/
theorem diagonal (L : Laws cell) {i j : GoodRows cell τ} {x y : X}
    (hix : Filled cell i x) (hiy : Filled cell i y) (hjx : Filled cell j x) (hjy : Filled cell j y)
    (hcross : C.p i y = C.p j x) : C.p i x = C.p j y := by
  obtain ⟨a, ha⟩ := hix
  obtain ⟨c, hc⟩ := hiy
  obtain ⟨c', hc'⟩ := hjx
  obtain ⟨b, hb⟩ := hjy
  have he : c = c' := C.relabel.injective ((C.agrees i hc).symm.trans (hcross.trans (C.agrees j hc')))
  subst c'
  rw [C.agrees i ha, C.agrees j hb, L.diagonal ha hc hc' hb]

end NormalizedRows

/-! ## Raw Hamming estimates -/

/-- **Number** of disagreements, not the fraction; the abbreviation only supplies
the constant type family and function coercions to Mathlib's `hammingDist`. -/
abbrev rawDist (u v : Equiv.Perm X) : ℕ := hammingDist (β := fun _ : X => X) u v

theorem agreements_add_rawDist (u v : Equiv.Perm X) :
    (univ.filter fun x => u x = v x).card + rawDist u v = Fintype.card X :=
  card_filter_add_card_filter_not (fun x : X => u x = v x)

theorem rawDist_mul_right (u v s : Equiv.Perm X) : rawDist (u * s) (v * s) = rawDist u v := by
  unfold rawDist hammingDist
  apply Finset.card_equiv s
  intro x
  rw [mem_filter, mem_filter]
  simp [Equiv.Perm.mul_apply]

theorem rawDist_sq_one (u : Equiv.Perm X) : rawDist (u ^ 2) 1 = rawDist u u⁻¹ := by
  simpa only [pow_two, inv_mul_cancel] using rawDist_mul_right u u⁻¹ u

/-- Three changes suffice: `uv → u⁻¹v → v⁻¹u → vu`. -/
theorem rawDist_swap_mul_le (u v : Equiv.Perm X) :
    rawDist (u * v) (v * u) ≤ rawDist (u ^ 2) 1 + rawDist ((u⁻¹ * v) ^ 2) 1 + rawDist (v ^ 2) 1 := by
  have tri (a b c : Equiv.Perm X) : rawDist a c ≤ rawDist a b + rawDist b c :=
    hammingDist_triangle (β := fun _ : X => X) a b c
  calc
    _ ≤ rawDist (u * v) (u⁻¹ * v) + (rawDist (u⁻¹ * v) (v⁻¹ * u) + rawDist (v⁻¹ * u) (v * u)) :=
      (tri _ _ _).trans (Nat.add_le_add_left (tri _ _ _) _)
    _ = _ := by
      simp only [rawDist_mul_right, rawDist_sq_one, mul_inv_rev, inv_inv, add_assoc]
      rw [show rawDist v⁻¹ v = rawDist v v⁻¹ from hammingDist_comm ..]

namespace NormalizedRows

variable (C : NormalizedRows cell τ)

/-- Agreement of distinct completed rows is confined to the union of their holes. -/
theorem agreements_le_holes (L : Laws cell) {i j : GoodRows cell τ} (hne : i ≠ j) :
    (univ.filter fun x => C.p i x = C.p j x).card ≤ (holes cell i).card + (holes cell j).card := by
  refine (card_le_card ?_).trans (card_union_le (holes cell i) (holes cell j))
  intro x hx
  by_contra h
  rw [mem_union, not_or] at h
  exact hne (C.col_inj L x i j (filled_iff_not_mem_holes.mpr h.1) (filled_iff_not_mem_holes.mpr h.2)
    (mem_filter.mp hx).2)

/-- Distinct good rows agree in at most `2*τ*m` columns. -/
theorem agreements_le (L : Laws cell) {i j : GoodRows cell τ} (hne : i ≠ j) :
    ((univ.filter fun x => C.p i x = C.p j x).card : ℝ) ≤ 2 * τ * Fintype.card X := by
  have h : ((univ.filter fun x => C.p i x = C.p j x).card : ℝ) ≤
      ((holes cell i).card : ℝ) + ((holes cell j).card : ℝ) := by
    exact_mod_cast C.agreements_le_holes L hne
  linarith [goodRow_holes_le i, goodRow_holes_le j]

/-- Same statement in the raw Hamming distance interface. -/
theorem separated (L : Laws cell) {i j : GoodRows cell τ} (hne : i ≠ j) :
    (1 - 2 * τ) * Fintype.card X ≤ (rawDist (C.p i) (C.p j) : ℝ) := by
  have hsum : ((univ.filter fun x => C.p i x = C.p j x).card : ℝ) + (rawDist (C.p i) (C.p j) : ℝ) =
      Fintype.card X := by exact_mod_cast agreements_add_rawDist (C.p i) (C.p j)
  linarith [C.agreements_le L hne]

/-- Put `q = (p i)⁻¹ * p j`. If neither `x` nor `q x` is in the union `B` of
the two row hole sets, the original rectangle gives `q (q x) = x`. The entire
exceptional set is thus contained in `B ∪ q⁻¹(B)`. -/
theorem relative_square_le_holes (L : Laws cell) (i j : GoodRows cell τ) :
    rawDist (((C.p i)⁻¹ * C.p j) ^ 2) 1 ≤ 2 * ((holes cell i).card + (holes cell j).card) := by
  let q := (C.p i)⁻¹ * C.p j
  let B := holes cell i ∪ holes cell j
  have both (z : X) (hz : z ∉ B) : Filled cell i z ∧ Filled cell j z :=
    ⟨filled_iff_not_mem_holes.mpr fun h => hz (mem_union_left _ h),
     filled_iff_not_mem_holes.mpr fun h => hz (mem_union_right _ h)⟩
  have cross (z : X) : C.p i (q z) = C.p j z := by simp [q, Equiv.Perm.mul_apply]
  have fix (x : X) (hx : x ∉ B) (hy : q x ∉ B) : q (q x) = x := by
    obtain ⟨hix, hjx⟩ := both _ hx
    obtain ⟨hiy, hjy⟩ := both _ hy
    apply (C.p i).injective
    rw [cross]
    exact (C.diagonal L hix hiy hjx hjy (cross x)).symm
  have hsub : (univ.filter fun x => q (q x) ≠ x) ⊆ B ∪ B.map q.symm.toEmbedding := by
    intro x hx
    by_cases hb : x ∈ B
    · exact mem_union_left _ hb
    refine mem_union_right _ (mem_map.mpr ⟨q x, ?_, q.symm_apply_apply x⟩)
    exact by_contra fun hh => (mem_filter.mp hx).2 (fix x hb hh)
  calc
    rawDist (q ^ 2) 1 = (univ.filter fun x => q (q x) ≠ x).card := by
      simp only [rawDist, hammingDist, pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    _ ≤ (B ∪ B.map q.symm.toEmbedding).card := card_le_card hsub
    _ ≤ B.card + (B.map q.symm.toEmbedding).card := card_union_le _ _
    _ = 2 * B.card := by simp [two_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_union_le _ _)

/-- The square of any relative permutation differs from the identity in at most `4*τ*m` columns. -/
theorem relative_square (L : Laws cell) (i j : GoodRows cell τ) :
    (rawDist (((C.p i)⁻¹ * C.p j) ^ 2) 1 : ℝ) ≤ 4 * τ * Fintype.card X := by
  have h : (rawDist (((C.p i)⁻¹ * C.p j) ^ 2) 1 : ℝ) ≤
      2 * (((holes cell i).card : ℝ) + ((holes cell j).card : ℝ)) := by
    exact_mod_cast C.relative_square_le_holes L i j
  linarith [goodRow_holes_le i, goodRow_holes_le j]

/-- In particular every single row is approximately an involution, since the base row is `1`. -/
theorem square (L : Laws cell) (i : GoodRows cell τ) :
    (rawDist (C.p i ^ 2) 1 : ℝ) ≤ 4 * τ * Fintype.card X := by
  simpa only [C.base_id, inv_one, one_mul] using C.relative_square L C.base i

/-- The completed permutations commute outside at most `12*τ*m` columns. -/
theorem commute (L : Laws cell) (i j : GoodRows cell τ) :
    (rawDist (C.p i * C.p j) (C.p j * C.p i) : ℝ) ≤ 12 * τ * Fintype.card X := by
  calc
    _ ≤ (rawDist (C.p i ^ 2) 1 : ℝ) + (rawDist (((C.p i)⁻¹ * C.p j) ^ 2) 1 : ℝ) +
        (rawDist (C.p j ^ 2) 1 : ℝ) := by exact_mod_cast rawDist_swap_mul_le (C.p i) (C.p j)
    _ ≤ _ := by linarith [C.square L i, C.relative_square L i j, C.square L j]

end NormalizedRows

/-- Prune and normalize a positive-order square with at most `ε*m²` holes at
cutoff `ε ≤ τ`. The count includes `ε=τ=0` (all rows); the separation and both
upper bounds are **unnormalized**. `C.base_id` and `C.agrees` specify the
identity row and agreement with the original square up to `C.relabel`.
For estimates at an independently chosen good base, apply the individual lemmas
to `C := L.normalizeAt base`. -/
theorem exists_normalized_rows [Nonempty X] (L : Laws cell) {ε : ℝ}
    (H : HoleBound cell ε) (hετ : ε ≤ τ) :
    (1 - ε / τ) * Fintype.card X ≤ (Fintype.card (GoodRows cell τ) : ℝ) ∧
    ∃ C : NormalizedRows cell τ,
      (∀ (x : X) (i j : GoodRows cell τ), Filled cell i x → Filled cell j x →
        C.p i x = C.p j x → i = j) ∧
      (∀ i j, i ≠ j → (1 - 2 * τ) * Fintype.card X ≤ (rawDist (C.p i) (C.p j) : ℝ)) ∧
      (∀ i j, (rawDist (((C.p i)⁻¹ * C.p j) ^ 2) 1 : ℝ) ≤ 4 * τ * Fintype.card X) ∧
      (∀ i j, (rawDist (C.p i * C.p j) (C.p j * C.p i) : ℝ) ≤ 12 * τ * Fintype.card X) := by
  let C := L.normalize H hετ
  refine ⟨?_, C, C.col_inj L, fun _ _ h => C.separated L h, C.relative_square L, C.commute L⟩
  rcases lt_or_eq_of_le (H.nonneg.trans hετ) with hτ | hτ
  · exact card_goodRows_lower H hτ
  · have hε : ε = 0 := le_antisymm (hετ.trans hτ.ge) H.nonneg
    subst ε τ
    simp [card_goodRows_of_zero H (le_refl 0)]

end
end Erdos713.LatinRows
