import Submission.E66DynamicSigns

/-! # Mixed reflected products, including tag doublings and arbitrary sign rows

The narrow and wide queries are literal natural-index prefix lookups into a *single* tape.
Left/right row sets and per-row width flags may all be different. `exists_dyadic_tape`
simultaneously handles all stages from one summable budget; repeats at the same stage cost
nothing, whatever the round number or number of sorts.
-/
set_option autoImplicit false
noncomputable section
namespace E66DynamicSigns
open Finset SignBalance
open scoped BigOperators

abbrev RowTape := Tape (ℕ × ℕ)

/-- Separate row sets and separate width selectors at the two endpoints. At least one
left row must survive the character expansion. The right set is arbitrary. -/
abbrev Pattern (D : ℕ) := {q : (Finset (Fin D) × (Fin D → Bool)) × (Finset (Fin D) × (Fin D → Bool)) //
  q.1.1.Nonempty}

/-- A wide input, with the low representative always `t.val`. -/
def liftTag {m : ℕ} (hi : Bool) (t : ZMod m) : ZMod (2*m) :=
  ((((if hi then m else 0) + t.val) : ℕ) : ZMod (2*m))

/-- Wide = true: use the actual wide index. Otherwise query its reduction modulo `m`. -/
def tagArg {m : ℕ} (wide : Bool) (t : ZMod (2*m)) : ℕ :=
  if wide then t.val else (reduceTag 2 m t).val

@[simp] theorem reduce_liftTag {m : ℕ} [NeZero m] (hi : Bool) (t : ZMod m) :
    reduceTag 2 m (liftTag hi t) = t := by cases hi <;> simp [liftTag]

@[simp] theorem cast_tagArg {m : ℕ} [NeZero m] (wide : Bool) (t : ZMod (2*m)) :
    (tagArg wide t : ZMod m) = reduceTag 2 m t := by
  cases wide
  · exact ZMod.natCast_zmod_val _
  · simpa only [tagArg,if_true,map_natCast] using congrArg (reduceTag 2 m) (ZMod.natCast_zmod_val t)

/-- Reflected correlation with arbitrary rows at opposite ends, and per-end/per-row widths. -/
def mixed {D m : ℕ} (p : Pattern D) (ω : RowTape) (J t : ZMod (2*m)) : ℤ :=
  (∏ c ∈ p.val.1.1, sign (ω (c.val,tagArg (p.val.1.2 c) t))) *
  ∏ c ∈ p.val.2.1, sign (ω (c.val,tagArg (p.val.2.2 c) (J-t)))

theorem abs_mixed {D m : ℕ} (p : Pattern D) (ω : RowTape) (J t : ZMod (2*m)) :
    |(mixed p ω J t : ℝ)| = 1 := by
  have h (k) : |(sign (ω k) : ℝ)| = 1 := by rcases sign_cases (ω k) with e|e <;> simp [e]
  simp [mixed,abs_mul,abs_prod,h]

def blockRows (m a b : ℕ) (hi : Bool) :=
  tagInterval m (a - if hi then m else 0) (b - if hi then m else 0)

def orient {m : ℕ} (T : Finset (ZMod m)) (J : ZMod m) (s : Bool) : Finset (ZMod m) :=
  if s then T.filter fun i ↦ i.val < (J-i).val else T.filter fun i ↦ (J-i).val < i.val

private theorem orient_separates {m : ℕ} {T : Finset (ZMod m)} {J : ZMod m} {s : Bool}
    {i j : ZMod m} (hi : i ∈ orient T J s) (hj : j ∈ orient T J s) : i ≠ J-j := by
  rintro rfl; cases s <;> simp_all [orient] <;> omega

/-- The private-coordinate certificate for a mixed test: once a wide half and a strict *base*
orientation are fixed, reduction modulo `m` locates the entire row. It excludes every
opposite endpoint independent of the wide lookup flags there. -/
def dyadicPiece {D m : ℕ} [NeZero m] (p : Pattern D) (J : ZMod (2*m)) (a b : ℕ)
    (hi side : Bool) : Piece (ℕ × ℕ) where
  Row := ZMod m
  Col := Fin D ⊕ Fin D
  rows := orient (blockRows m a b hi) (reduceTag 2 m J) side
  cols := p.val.1.1.disjSum p.val.2.1
  key t := Sum.elim (fun c ↦ (c.val,tagArg (p.val.1.2 c) (liftTag hi t)))
    (fun c ↦ (c.val,tagArg (p.val.2.2 c) (J-liftTag hi t)))
  privateBit := by
    intro i hi'
    obtain ⟨c,hc⟩ := p.property
    refine ⟨.inl c,inl_mem_disjSum.mpr hc,?_⟩
    intro j hj z _ he
    have harg := congrArg (fun k : ℕ × ℕ ↦ (k.2 : ZMod m)) he
    cases z with
    | inl d =>
      have hrow : d.val = c.val := congrArg Prod.fst he
      exact ⟨by simpa using harg,congrArg Sum.inl (Fin.ext hrow)⟩
    | inr d =>
      have hbad : reduceTag 2 m J - j = i := by simpa using harg
      exact False.elim (orient_separates hi' hj hbad.symm)

theorem dyadicPiece_rows_le {D m : ℕ} [NeZero m] (p : Pattern D) (J : ZMod (2*m))
    (a b : ℕ) (hi side : Bool) : (dyadicPiece p J a b hi side).rows.card ≤ m :=
  (card_le_univ (orient (blockRows m a b hi) (reduceTag 2 m J) side)).trans_eq (ZMod.card m)

theorem dyadicPiece_score {D m : ℕ} [NeZero m] (p : Pattern D) (ω : RowTape) (J : ZMod (2*m))
    (a b : ℕ) (hi s : Bool) : (dyadicPiece p J a b hi s).score ω =
      ∑ t ∈ orient (blockRows m a b hi) (reduceTag 2 m J) s, mixed p ω J (liftTag hi t) := by
  simp only [Piece.score, dyadicPiece, prod_disjSum, Sum.elim_inl, Sum.elim_inr, mixed]

private theorem sum_three {m : ℕ} [NeZero m] (T : Finset (ZMod m)) (J : ZMod m)
    (f : ZMod m → ℝ) : ∑ i ∈ T, f i = (∑ i ∈ orient T J true, f i) +
      (∑ i ∈ orient T J false, f i) + ∑ i ∈ T with i=J-i, f i := by
  simp only [orient,Bool.false_eq_true,↓reduceIte,sum_filter,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  rcases lt_trichotomy i.val (J-i).val with h|h|h
  · simp [h,h.asymm,ne_of_apply_ne ZMod.val h.ne]
  · simp only [h,lt_irrefl,if_false,if_pos (ZMod.val_injective m h),zero_add]
  · simp [h,h.asymm,ne_of_apply_ne ZMod.val h.ne']

/-- At most two discarded base diagonals in each block, even when `m` is even. -/
theorem block_bound {D m : ℕ} [NeZero m] (p : Pattern D) (ω : RowTape) (J : ZMod (2*m))
    (a b : ℕ) (hi : Bool) {ρ : ℝ} (h : ∀ s, |((dyadicPiece p J a b hi s).score ω : ℝ)| ≤ ρ) :
    |((∑ t ∈ blockRows m a b hi, mixed p ω J (liftTag hi t) : ℤ) : ℝ)| ≤ 2*ρ+2 := by
  let T := blockRows m a b hi
  let J' := reduceTag 2 m J
  let diag := T.filter fun i ↦ i=J'-i
  let f (i) : ℝ := mixed p ω J (liftTag hi i)
  have hs (s) : |∑ i ∈ orient T J' s, f i| ≤ ρ := by
    simpa only [f,T,J',dyadicPiece_score,Int.cast_sum] using h s
  have hz : |∑ i ∈ diag, f i| ≤ 2 := calc
    _ ≤ ∑ i ∈ diag, |f i| := abs_sum_le_sum_abs ..
    _ = diag.card := by simp [f,abs_mixed]
    _ ≤ _ := by exact_mod_cast card_diagonal_le_two T J'
  rw [Int.cast_sum]; change |∑ i ∈ T, f i| ≤ _
  rw [sum_three T J' f]
  change |(_ + _) + ∑ i ∈ diag, f i| ≤ _
  have e := abs_add_le (∑ i ∈ orient T J' true, f i) (∑ i ∈ orient T J' false, f i)
  exact (abs_add_le _ _).trans (by linarith [hs true,hs false])

private lemma interval_nat {A : Type*} [AddCommMonoid A] (w a b : ℕ) (f : ℕ → A) :
    ∑ n ∈ Ico (min a w) (min b w), f n = ∑ n ∈ range w, if a ≤ n ∧ n < b then f n else 0 := by
  rw [← sum_filter]; apply sum_congr _ (fun _ _ ↦ rfl)
  ext n; simp only [mem_Ico,mem_filter,mem_range]; omega

/-- Exact decomposition into the two tag halves. In particular the constant error is not
paid once for every integer carry value or every slot. -/
theorem sum_tagInterval_blocks {A : Type*} [AddCommMonoid A] (m a b : ℕ) [NeZero m]
    (f : ZMod (2*m) → A) : ∑ t ∈ tagInterval (2*m) a b, f t =
      (∑ t ∈ blockRows m a b false, f (liftTag false t)) +
       ∑ t ∈ blockRows m a b true, f (liftTag true t) := by
  simp only [blockRows, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, sum_tagInterval_Ico, interval_nat]
  rw [show range (2*m) = range (m+m) by rw [two_mul], sum_range_add]
  congr 1 <;> apply sum_congr rfl <;> intro i hi <;> have hi' := mem_range.mp hi
  · simp [liftTag,ZMod.val_natCast_of_lt hi']
  · have e : (a ≤ m+i ∧ m+i < b) ↔ a-m ≤ i ∧ i < b-m := by omega
    simp [liftTag,ZMod.val_natCast_of_lt hi',e]

theorem wide_bound {D m : ℕ} [NeZero m] (p : Pattern D) (ω : RowTape) (J : ZMod (2*m))
    (a b : ℕ) {ρ : ℝ} (h : ∀ hi s, |((dyadicPiece p J a b hi s).score ω : ℝ)| ≤ ρ) :
    |((∑ t ∈ tagInterval (2*m) a b, mixed p ω J t : ℤ) : ℝ)| ≤ 4*ρ+4 := by
  rw [sum_tagInterval_blocks m a b, Int.cast_add]
  have h₀ := block_bound p ω J a b false (h false)
  have h₁ := block_bound p ω J a b true (h true)
  exact (abs_add_le _ _).trans (by linarith)

end E66DynamicSigns
