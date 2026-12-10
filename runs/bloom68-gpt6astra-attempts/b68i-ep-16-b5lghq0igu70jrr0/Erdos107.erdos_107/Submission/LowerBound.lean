import Submission.FiniteCertificate
/-!
# Classical sharp lower witnesses for convex polygons

`Erdos107.exists_convex_ngon_lower_witness` proves that for every `n ≥ 3` there
are `2 ^ (n - 2)` points in general position in `ℝ²` with no convex `n`-gon.
This is a lower bound only: no sharp upper-bound theorem is asserted or used.
The sole import is the independent integer-to-geometry certificate module.

The construction uses finite integer point tables with distinct x-coordinates.
A separated join translates its right child rightward and sufficiently far up,
so every increasing left-left-right triple has positive determinant and every
left-right-right triple has negative determinant. Finite upper bounds on the
cross-determinant errors suffice to choose the integer translation.

For a subset containing no strict interior-triangle obstruction, meeting both
children forces its left part to be a cup and its right part to be a cap.
Thus the join's bounds are
* cup: `max (uA + 1) uB`;
* cap: `max cA (cB + 1)`;
* obstruction-free subset: `max (max rA rB) (uA + cB)`.

The blocks `exists_block a b` have binomial size `(a + b).choose a`, cup bound
`a + 1`, cap bound `b + 1`, and obstruction-free bound `max 1 (a + b)`.
A left-associated row of these blocks gives `2 ^ (r - 1)` points and
obstruction-free bound `r`. The final reindexing applies the existing
`FiniteCertificate` bridge. No convex-polygon dynamic programming or exhaustive
finite search is involved.
-/
open EuclideanGeometry
namespace Erdos107.LowerBound
open Certificate

lemma det_swap (a b c : ℤ × ℤ) : det a c b = -det a b c := by
  unfold det
  ring

lemma det_cycle (a b c : ℤ × ℤ) : det a b c = det b c a := by
  unfold det
  ring

def shift (X Y : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + X, p.2 + Y)

@[simp] lemma det_shift (X Y : ℤ) (a b c : ℤ × ℤ) :
    det (shift X Y a) (shift X Y b) (shift X Y c) = det a b c := by
  simp only [det, shift]
  ring

@[simp] lemma inside_shift (X Y : ℤ) (a b c p : ℤ × ℤ) :
    Inside (shift X Y a) (shift X Y b) (shift X Y c) (shift X Y p) ↔ Inside a b c p := by
  simp [Inside]

structure Table where
  I : Type
  finite : Fintype I
  decEq : DecidableEq I
  p : I → ℤ × ℤ
  xinj : Function.Injective (fun i => (p i).1)
  gp : ∀ a b c, (p a).1 < (p b).1 → (p b).1 < (p c).1 → det (p a) (p b) (p c) ≠ 0
attribute [instance] Table.finite Table.decEq

def Cup {α : Type} (P : α → ℤ × ℤ) (s : Finset α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
    (P a).1 < (P b).1 → (P b).1 < (P c).1 → 0 < det (P a) (P b) (P c)

def Cap {α : Type} (P : α → ℤ × ℤ) (s : Finset α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s,
    (P a).1 < (P b).1 → (P b).1 < (P c).1 → det (P a) (P b) (P c) < 0

def Free {α : Type} (P : α → ℤ × ℤ) (s : Finset α) : Prop :=
  ¬ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ p ∈ s, Inside (P a) (P b) (P c) (P p)

structure Bounds (T : Table) (u c r : ℕ) : Prop where
  cup : ∀ s, Cup T.p s → s.card ≤ u
  cap : ∀ s, Cap T.p s → s.card ≤ c
  free : ∀ s, Free T.p s → s.card ≤ r

lemma Bounds.mono {T : Table} {u c r u' c' r' : ℕ} (h : Bounds T u c r)
    (hu : u ≤ u') (hc : c ≤ c') (hr : r ≤ r') : Bounds T u' c' r' :=
  ⟨fun s hs => (h.cup s hs).trans hu,
    fun s hs => (h.cap s hs).trans hc, fun s hs => (h.free s hs).trans hr⟩

def joined (A B : Table) (X Y : ℤ) : A.I ⊕ B.I → ℤ × ℤ :=
  Sum.elim A.p (fun b => shift X Y (B.p b))

structure Separated (A B : Table) (X Y : ℤ) : Prop where
  lr : ∀ a b, (A.p a).1 < (B.p b).1 + X
  aab : ∀ a b c, (A.p a).1 < (A.p b).1 →
    0 < det (A.p a) (A.p b) (shift X Y (B.p c))
  abb : ∀ a b c, (B.p b).1 < (B.p c).1 →
    det (A.p a) (shift X Y (B.p b)) (shift X Y (B.p c)) < 0

lemma exists_separated (A B : Table) : ∃ X Y : ℤ, Separated A B X Y := by
  obtain ⟨M, hM⟩ := Finite.exists_le (fun ab : A.I × B.I => (A.p ab.1).1 - (B.p ab.2).1)
  let X := M + 1
  obtain ⟨L, hL⟩ := Finite.exists_le (fun abc : A.I × A.I × B.I =>
    -det (A.p abc.1) (A.p abc.2.1) (shift X 0 (B.p abc.2.2)))
  obtain ⟨R, hR⟩ := Finite.exists_le (fun abc : A.I × B.I × B.I =>
    det (A.p abc.1) (shift X 0 (B.p abc.2.1)) (shift X 0 (B.p abc.2.2)))
  let Y := max 0 (max L R) + 1
  have hy : 0 < Y := by dsimp [Y]; omega
  refine ⟨X, Y, ?_⟩
  constructor
  · intro a b
    have hm := hM (a, b)
    dsimp only at hm
    dsimp [X]
    omega
  · intro a b c hab
    have hl := hL (a, b, c)
    have hlY : L < Y := by dsimp [Y]; omega
    have he : det (A.p a) (A.p b) (shift X Y (B.p c)) =
        det (A.p a) (A.p b) (shift X 0 (B.p c)) + ((A.p b).1 - (A.p a).1) * Y := by
      simp only [det, shift]
      ring
    rw [he]
    have hd : 1 ≤ (A.p b).1 - (A.p a).1 := by omega
    dsimp only at hl
    nlinarith
  · intro a b c hbc
    have hr := hR (a, b, c)
    have hrY : R < Y := by dsimp [Y]; omega
    have he : det (A.p a) (shift X Y (B.p b)) (shift X Y (B.p c)) =
        det (A.p a) (shift X 0 (B.p b)) (shift X 0 (B.p c)) -
          ((B.p c).1 - (B.p b).1) * Y := by
      simp only [det, shift]
      ring
    rw [he]
    have hd : 1 ≤ (B.p c).1 - (B.p b).1 := by omega
    dsimp only at hr
    nlinarith

def joinTable (A B : Table) {X Y : ℤ} (h : Separated A B X Y) : Table where
  I := A.I ⊕ B.I
  finite := inferInstance
  decEq := inferInstance
  p := joined A B X Y
  xinj := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (A.xinj hab)
      | inr b => exact False.elim ((ne_of_lt (h.lr a b)) hab)
    | inr a =>
      cases b with
      | inl b => exact False.elim ((ne_of_lt (h.lr b a)) hab.symm)
      | inr b =>
        apply congrArg Sum.inr
        apply B.xinj
        change (B.p a).1 + X = (B.p b).1 + X at hab
        change (B.p a).1 = (B.p b).1
        omega
  gp := by
    intro a b c hab hbc
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        cases c with
        | inl c => exact A.gp a b c hab hbc
        | inr c => exact ne_of_gt (h.aab a b c hab)
      | inr b =>
        cases c with
        | inl c =>
          have := h.lr c b
          change (B.p b).1 + X < (A.p c).1 at hbc
          omega
        | inr c =>
          apply ne_of_lt (h.abb a b c ?_)
          change (B.p b).1 + X < (B.p c).1 + X at hbc
          omega
    | inr a =>
      cases b with
      | inl b =>
        have := h.lr b a
        change (B.p a).1 + X < (A.p b).1 at hab
        omega
      | inr b =>
        cases c with
        | inl c =>
          have := h.lr c b
          change (B.p b).1 + X < (A.p c).1 at hbc
          omega
        | inr c =>
          change det (shift X Y (B.p a)) (shift X Y (B.p b)) (shift X Y (B.p c)) ≠ 0
          rw [det_shift]
          apply B.gp
          · change (B.p a).1 + X < (B.p b).1 + X at hab
            omega
          · change (B.p b).1 + X < (B.p c).1 + X at hbc
            omega

lemma cup_left {A B : Table} {X Y : ℤ} {s : Finset (A.I ⊕ B.I)}
    (hs : Cup (joined A B X Y) s) : Cup A.p s.toLeft := by
  intro a ha b hb c hc hab hbc
  exact hs (.inl a) (by simpa using ha) (.inl b) (by simpa using hb)
    (.inl c) (by simpa using hc) hab hbc

lemma cap_left {A B : Table} {X Y : ℤ} {s : Finset (A.I ⊕ B.I)}
    (hs : Cap (joined A B X Y) s) : Cap A.p s.toLeft := by
  intro a ha b hb c hc hab hbc
  exact hs (.inl a) (by simpa using ha) (.inl b) (by simpa using hb)
    (.inl c) (by simpa using hc) hab hbc

lemma cup_right {A B : Table} {X Y : ℤ} {s : Finset (A.I ⊕ B.I)}
    (hs : Cup (joined A B X Y) s) : Cup B.p s.toRight := by
  intro a ha b hb c hc hab hbc
  have hh := hs (.inr a) (by simpa using ha) (.inr b) (by simpa using hb)
    (.inr c) (by simpa using hc) (by simpa [joined, shift] using hab)
    (by simpa [joined, shift] using hbc)
  simpa only [joined, Sum.elim_inr, det_shift] using hh

lemma cap_right {A B : Table} {X Y : ℤ} {s : Finset (A.I ⊕ B.I)}
    (hs : Cap (joined A B X Y) s) : Cap B.p s.toRight := by
  intro a ha b hb c hc hab hbc
  have hh := hs (.inr a) (by simpa using ha) (.inr b) (by simpa using hb)
    (.inr c) (by simpa using hc) (by simpa [joined, shift] using hab)
    (by simpa [joined, shift] using hbc)
  simpa only [joined, Sum.elim_inr, det_shift] using hh

lemma free_left {A B : Table} {X Y : ℤ} {s : Finset (A.I ⊕ B.I)}
    (hs : Free (joined A B X Y) s) : Free A.p s.toLeft := by
  rintro ⟨a, ha, b, hb, c, hc, p, hp, hi⟩
  exact hs ⟨.inl a, by simpa using ha, .inl b, by simpa using hb,
    .inl c, by simpa using hc, .inl p, by simpa using hp, hi⟩

lemma free_right {A B : Table} {X Y : ℤ} {s : Finset (A.I ⊕ B.I)}
    (hs : Free (joined A B X Y) s) : Free B.p s.toRight := by
  rintro ⟨a, ha, b, hb, c, hc, p, hp, hi⟩
  apply hs
  refine ⟨.inr a, by simpa using ha, .inr b, by simpa using hb,
    .inr c, by simpa using hc, .inr p, by simpa using hp, ?_⟩
  simpa only [joined, Sum.elim_inr, inside_shift] using hi

lemma mixed_free_left_cup {A B : Table} {X Y : ℤ} (h : Separated A B X Y)
    {s : Finset (A.I ⊕ B.I)} (hs : Free (joined A B X Y) s)
    (hr : s.toRight.Nonempty) : Cup A.p s.toLeft := by
  obtain ⟨d, hd⟩ := hr
  intro a ha b hb c hc hab hbc
  by_contra hn
  have hn' : det (A.p a) (A.p b) (A.p c) < 0 :=
    lt_of_le_of_ne (le_of_not_gt hn) (A.gp a b c hab hbc)
  have hacd := h.aab a c d (hab.trans hbc)
  have hi : Inside (A.p a) (A.p c) (shift X Y (B.p d)) (A.p b) := by
    refine ⟨mul_pos (h.aab b c d hbc) hacd, mul_pos (h.aab a b d hab) hacd, ?_⟩
    rw [det_swap]
    exact mul_pos (neg_pos.mpr hn') hacd
  exact hs ⟨.inl a, by simpa using ha, .inl c, by simpa using hc,
    .inr d, by simpa using hd, .inl b, by simpa using hb, hi⟩

lemma mixed_free_right_cap {A B : Table} {X Y : ℤ} (h : Separated A B X Y)
    {s : Finset (A.I ⊕ B.I)} (hs : Free (joined A B X Y) s)
    (hl : s.toLeft.Nonempty) : Cap B.p s.toRight := by
  obtain ⟨a, ha⟩ := hl
  intro b hb c hc d hd hbc hcd
  by_contra hn
  have hn' : 0 < det (B.p b) (B.p c) (B.p d) :=
    lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (B.gp b c d hbc hcd))
  have habd := h.abb a b d (hbc.trans hcd)
  have hi : Inside (A.p a) (shift X Y (B.p b)) (shift X Y (B.p d))
      (shift X Y (B.p c)) := by
    refine ⟨?_, mul_pos_of_neg_of_neg (h.abb a c d hcd) habd,
      mul_pos_of_neg_of_neg (h.abb a b c hbc) habd⟩
    apply mul_pos_of_neg_of_neg _ habd
    rw [det_shift, det_cycle (B.p c) (B.p b) (B.p d), det_swap]
    exact neg_neg_of_pos hn'
  exact hs ⟨.inl a, by simpa using ha, .inr b, by simpa using hb,
    .inr d, by simpa using hd, .inr c, by simpa using hc, hi⟩

lemma card_le_one_of_no_pair (T : Table) (s : Finset T.I)
    (h : ∀ a ∈ s, ∀ b ∈ s, (T.p a).1 < (T.p b).1 → False) : s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  apply T.xinj
  exact le_antisymm (le_of_not_gt (h b hb a ha)) (le_of_not_gt (h a ha b hb))

lemma mixed_cup_right_card {A B : Table} {X Y : ℤ} (h : Separated A B X Y)
    {s : Finset (A.I ⊕ B.I)} (hs : Cup (joined A B X Y) s)
    (hl : s.toLeft.Nonempty) : s.toRight.card ≤ 1 := by
  obtain ⟨a, ha⟩ := hl
  apply card_le_one_of_no_pair
  intro b hb c hc hbc
  have hpos := hs (.inl a) (by simpa using ha) (.inr b) (by simpa using hb)
    (.inr c) (by simpa using hc) (h.lr a b) (by simpa [joined, shift] using hbc)
  exact (not_lt_of_gt (h.abb a b c hbc)) hpos

lemma mixed_cap_left_card {A B : Table} {X Y : ℤ} (h : Separated A B X Y)
    {s : Finset (A.I ⊕ B.I)} (hs : Cap (joined A B X Y) s)
    (hr : s.toRight.Nonempty) : s.toLeft.card ≤ 1 := by
  obtain ⟨c, hc⟩ := hr
  apply card_le_one_of_no_pair
  intro a ha b hb hab
  have hneg := hs (.inl a) (by simpa using ha) (.inl b) (by simpa using hb)
    (.inr c) (by simpa using hc) hab (h.lr b c)
  exact (not_lt_of_gt (h.aab a b c hab)) hneg

lemma join_bounds {A B : Table} {X Y : ℤ} (h : Separated A B X Y)
    {uA cA rA uB cB rB : ℕ} (hA : Bounds A uA cA rA) (hB : Bounds B uB cB rB) :
    Bounds (joinTable A B h) (max (uA + 1) uB) (max cA (cB + 1))
      (max (max rA rB) (uA + cB)) := by
  constructor <;> dsimp only [joinTable]
  · intro s hs
    change Cup (joined A B X Y) s at hs
    have hcard := Finset.card_toLeft_add_card_toRight (u := s)
    by_cases hl : s.toLeft.Nonempty
    · have h1 := hA.cup _ (cup_left hs)
      have h2 := mixed_cup_right_card h hs hl
      omega
    · have h0 : s.toLeft.card = 0 := by simpa using hl
      have h1 := hB.cup _ (cup_right hs)
      omega
  · intro s hs
    change Cap (joined A B X Y) s at hs
    have hcard := Finset.card_toLeft_add_card_toRight (u := s)
    by_cases hr : s.toRight.Nonempty
    · have h1 := mixed_cap_left_card h hs hr
      have h2 := hB.cap _ (cap_right hs)
      omega
    · have h0 : s.toRight.card = 0 := by simpa using hr
      have h1 := hA.cap _ (cap_left hs)
      omega
  · intro s hs
    change Free (joined A B X Y) s at hs
    have hcard := Finset.card_toLeft_add_card_toRight (u := s)
    by_cases hl : s.toLeft.Nonempty
    · by_cases hr : s.toRight.Nonempty
      · have h1 := hA.cup _ (mixed_free_left_cup h hs hr)
        have h2 := hB.cap _ (mixed_free_right_cap h hs hl)
        omega
      · have h0 : s.toRight.card = 0 := by simpa using hr
        have h1 := hA.free _ (free_left hs)
        omega
    · have h0 : s.toLeft.card = 0 := by simpa using hl
      have h1 := hB.free _ (free_right hs)
      omega

def Table.size (T : Table) : ℕ := Fintype.card T.I

lemma exists_join {A B : Table} {uA cA rA uB cB rB : ℕ}
    (hA : Bounds A uA cA rA) (hB : Bounds B uB cB rB) :
    ∃ T : Table, T.size = A.size + B.size ∧
      Bounds T (max (uA + 1) uB) (max cA (cB + 1)) (max (max rA rB) (uA + cB)) := by
  obtain ⟨X, Y, h⟩ := exists_separated A B
  exact ⟨joinTable A B h, by exact Fintype.card_sum, join_bounds h hA hB⟩

def singletonTable : Table where
  I := Fin 1
  finite := inferInstance
  decEq := inferInstance
  p := fun _ => (0, 0)
  xinj := fun _ _ _ => Subsingleton.elim _ _
  gp := by intro a b c hab; simp at hab

@[simp] lemma singleton_size : singletonTable.size = 1 := Fintype.card_fin 1

lemma singleton_bounds : Bounds singletonTable 1 1 1 := by
  constructor <;> intro s _ <;> exact Finset.card_le_univ s

def emptyTable : Table where
  I := Fin 0
  finite := inferInstance
  decEq := inferInstance
  p := Fin.elim0
  xinj := by intro a; exact a.elim0
  gp := by intro a; exact a.elim0

@[simp] lemma empty_size : emptyTable.size = 0 := Fintype.card_fin 0

lemma empty_bounds : Bounds emptyTable 0 0 0 := by
  constructor <;> intro s _ <;> exact Finset.card_le_univ s

/-- The classical cup-cap block, with an additional bound on all subsets without
an interior-point obstruction. Parameters are shifted to eliminate truncated subtraction. -/
theorem exists_block (a b : ℕ) :
    ∃ T : Table, T.size = (a + b).choose a ∧ Bounds T (a + 1) (b + 1) (max 1 (a + b)) := by
  induction a generalizing b with
  | zero =>
    refine ⟨singletonTable, by simp, singleton_bounds.mono ?_ ?_ ?_⟩ <;>
      omega
  | succ a iha =>
    induction b with
    | zero =>
      refine ⟨singletonTable, by simp, singleton_bounds.mono ?_ ?_ ?_⟩ <;>
        omega
    | succ b ihb =>
      obtain ⟨A, hAc, hA⟩ := iha (b + 1)
      obtain ⟨B, hBc, hB⟩ := ihb
      obtain ⟨T, hTc, hT⟩ := exists_join hA hB
      refine ⟨T, ?_, hT.mono (by omega) (by omega) (by omega)⟩
      rw [hTc, hAc, hBc]
      simpa [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        (Nat.choose_succ_succ (a + b + 1) a).symm

/-- Left-associated joins of the first `k` blocks of a binomial row. The cap bound
is deliberately relaxed by one; only the cup and convex bounds are needed at the next join. -/
theorem exists_partial_row (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : k ≤ r) :
    ∃ T : Table, T.size = ∑ j ∈ Finset.range k, (r - 1).choose j ∧ Bounds T k (r + 1) r := by
  induction k with
  | zero =>
    refine ⟨emptyTable, by simp,
      empty_bounds.mono (by omega) (by omega) (by omega)⟩
  | succ k ih =>
    obtain ⟨A, hAc, hA⟩ := ih (by omega)
    obtain ⟨B, hBc, hB⟩ := exists_block k (r - 1 - k)
    have hsum : k + (r - 1 - k) = r - 1 := by omega
    obtain ⟨T, hTc, hT⟩ := exists_join hA hB
    refine ⟨T, ?_, hT.mono (by omega) (by omega) (by omega)⟩
    rw [hTc, hAc, hBc, hsum, Finset.sum_range_succ]

theorem exists_power_table (r : ℕ) (hr : 1 ≤ r) :
    ∃ T : Table, T.size = 2 ^ (r - 1) ∧ Bounds T r (r + 1) r := by
  obtain ⟨T, hc, hT⟩ := exists_partial_row r hr r le_rfl
  refine ⟨T, ?_, hT⟩
  rw [hc]
  have he : r - 1 + 1 = r := by omega
  simpa only [he] using Nat.sum_range_choose (r - 1)

lemma Table.det_ne (T : Table) {a b c : T.I} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    det (T.p a) (T.p b) (T.p c) ≠ 0 := by
  have hab' : (T.p a).1 ≠ (T.p b).1 := fun h => hab (T.xinj h)
  have hbc' : (T.p b).1 ≠ (T.p c).1 := fun h => hbc (T.xinj h)
  have hac' : (T.p a).1 ≠ (T.p c).1 := fun h => hac (T.xinj h)
  intro hz
  rcases lt_or_gt_of_ne hab' with hab' | hba'
  · rcases lt_or_gt_of_ne hbc' with hbc' | hcb'
    · exact T.gp a b c hab' hbc' hz
    · rcases lt_or_gt_of_ne hac' with hac' | hca'
      · apply T.gp a c b hac' hcb'
        rw [det_swap, hz, neg_zero]
      · apply T.gp c a b hca' hab'
        rw [det_cycle, hz]
  · rcases lt_or_gt_of_ne hbc' with hbc' | hcb'
    · rcases lt_or_gt_of_ne hac' with hac' | hca'
      · apply T.gp b a c hba' hac'
        rw [det_cycle, det_swap, hz, neg_zero]
      · apply T.gp b c a hbc' hca'
        rw [← det_cycle, hz]
    · apply T.gp c b a hcb' hba'
      rw [det_swap, det_cycle, hz, neg_zero]

lemma free_image {α β : Type} [DecidableEq β] (P : β → ℤ × ℤ) (f : α → β)
    {s : Finset α} (hs : Free (P ∘ f) s) : Free P (s.image f) := by
  rintro ⟨a, ha, b, hb, c, hc, p, hp, hi⟩
  obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨ib, hib, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨ic, hic, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨ip, hip, rfl⟩ := Finset.mem_image.mp hp
  exact hs ⟨ia, hia, ib, hib, ic, hic, ip, hip, hi⟩

/-- Reindex a bounded integer table and apply the existing finite-certificate geometry bridge. -/
theorem realization {T : Table} {u c r n : ℕ} (hT : Bounds T u c r) (hn : r < n) :
    ∃ pts : Finset ℝ², pts.card = T.size ∧ NonTrilinear (pts : Set ℝ²) ∧
      ¬ HasConvexNGon n (pts : Set ℝ²) := by
  classical
  let e : Fin T.size ≃ T.I := (Fintype.equivFin T.I).symm
  let P : Fin T.size → ℤ × ℤ := fun i => T.p (e i)
  have hinj : Function.Injective P := by
    intro i j hij
    apply e.injective
    apply T.xinj
    exact congrArg Prod.fst hij
  have hgp : GeneralPosition P := by
    intro i j k hij hjk hik
    exact T.det_ne (fun he => hij (e.injective he))
      (fun he => hjk (e.injective he)) (fun he => hik (e.injective he))
  have hno : ∀ s : Finset (Fin T.size), s.card = n → ¬ Allowed P s := by
    intro s hcard hs
    have hf : Free (T.p ∘ e) s := hs
    have hb := hT.free _ (free_image T.p e hf)
    rw [Finset.card_image_of_injective _ e.injective] at hb
    omega
  exact ⟨points P, card_points hinj, nonTrilinear_points hgp,
    not_hasConvexNGon_of_no_allowed hinj hno⟩

end Erdos107.LowerBound

namespace Erdos107
/-- The classical sharp lower witness. This does not assert any sharp upper bound. -/
theorem exists_convex_ngon_lower_witness (n : ℕ) (hn : 3 ≤ n) :
    ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) ∧ NonTrilinear (pts : Set ℝ²) ∧
      ¬ HasConvexNGon n (pts : Set ℝ²) := by
  obtain ⟨T, hc, hT⟩ := LowerBound.exists_power_table (n - 1) (by omega)
  obtain ⟨pts, hp, hgp, hno⟩ := LowerBound.realization hT (show n - 1 < n by omega)
  refine ⟨pts, ?_, hgp, hno⟩
  rw [hp, hc]
  congr 1

#print axioms exists_convex_ngon_lower_witness
end Erdos107
