import Submission.E66LayoutRound

/-!
# A calendar of physical layouts

Epochs count *snapshots*, not input integers or cutoff locations. Each round includes
its sorted initial layout, every promotion (including the completed interlace), and
one selection-sort pass fixing the upper partners. The sorted end of one round is
repeated as the start of the next.

* `Shape.snapshot n u` is the round-local schedule. `snapshot_merge`, `snapshot_grow`,
  `sort_merge` and `sort_grow` identify the actual constructor/permutation at each step.
* `C.layout e` is the total calendar. `C.epochs` identifies its natural indices with
  the dependent pairs of round and valid step. `layout_change` bounds both one-sided
  differences by two, `layout_half_succ` gives the exact jump, and `period_dvd` applies
  across any number of epochs. None of these require a restriction on successive rises.

There is a necessary base case: if the level stays at zero, `d = 1` has no pair to
merge. In that case the single old link is replaced by a single double-width link.
All fixed positive levels use `E66Layout.merge`; every level increase uses `grow`.
-/
namespace E66Calendar

open E66Layout

/-- At most two links are retired and at most two are introduced. A nontrivial
transposition changes two partners, hence generally *four* symmetric-difference entries. -/
structure SmallChange (L M : Layout) : Prop where
  retired : (L.links \ M.links).card ≤ 2
  born : (M.links \ L.links).card ≤ 2

protected theorem SmallChange.refl (L : Layout) : SmallChange L L := by
  constructor <;> simp

theorem SmallChange.symmDiff_le {L M : Layout} (h : SmallChange L M) :
    (symmDiff L.links M.links).card ≤ 4 := by
  rw [Finset.symmDiff_def]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add h.retired h.born)

/-- Swapping two domain positions exchanges their upper partners. This implementation
works even when the positions agree, in which case that epoch is a hold. -/
def sortPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) : ℕ → Equiv.Perm (Fin d)
  | 0 => σ
  | k+1 =>
    let τ := sortPerm σ k
    if h : k < d then
      let i : Fin d := ⟨k,h⟩
      (Equiv.swap i (τ.symm i)).trans τ
    else τ

@[simp] theorem sortPerm_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) : sortPerm σ 0 = σ := rfl

theorem sortPerm_step {d k : ℕ} (σ : Equiv.Perm (Fin d)) (hk : k < d) :
    sortPerm σ (k+1) =
      (Equiv.swap ⟨k,hk⟩ ((sortPerm σ k).symm ⟨k,hk⟩)).trans (sortPerm σ k) := by
  simp [sortPerm, hk]

theorem sortPerm_fixed {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : ℕ) :
    ∀ i : Fin d, i.val < k → sortPerm σ k i = i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    by_cases hk : k < d
    · let a : Fin d := ⟨k,hk⟩
      rw [sortPerm_step σ hk]
      change sortPerm σ k (Equiv.swap a ((sortPerm σ k).symm a) i) = i
      by_cases hia : i = a
      · subst i; simp
      · have hne : i.val ≠ k := fun h => hia (Fin.ext h)
        have hfix := ih i (by omega)
        have hpre : i ≠ (sortPerm σ k).symm a := by
          intro h
          exact hia (hfix.symm.trans (h ▸ (sortPerm σ k).apply_symm_apply a))
        rw [Equiv.swap_apply_of_ne_of_ne hia hpre, hfix]
    · rw [sortPerm, dif_neg hk]
      exact ih i (by omega)

theorem sortPerm_done {d k : ℕ} (σ : Equiv.Perm (Fin d)) (hk : d ≤ k) :
    sortPerm σ k = Equiv.refl _ := by
  apply Equiv.ext; intro i
  exact sortPerm_fixed σ k i (i.isLt.trans_le hk)

private theorem uniform_sdiff_le {d w : ℕ} (σ τ : Equiv.Perm (Fin d)) (a b : Fin d)
    (h : ∀ i, i ≠ a → i ≠ b → σ i = τ i) :
    ((uniform w d σ).links \ (uniform w d τ).links).card ≤ 2 := by
  let edge := fun i : Fin d => atom w i.val (d+(σ i).val)
  apply (Finset.card_le_card (t := {edge a, edge b}) ?_).trans Finset.card_le_two
  intro e he
  obtain ⟨ho, hn⟩ := Finset.mem_sdiff.mp he
  obtain ⟨i,rfl⟩ := mem_uniform_links.mp ho
  by_cases ha : i = a
  · subst i; exact Finset.mem_insert_self ..
  by_cases hb : i = b
  · subst i; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact (hn (mem_uniform_links.mpr ⟨i, by rw [h i ha hb]⟩)).elim

theorem uniform_swap_change {d : ℕ} (w : ℕ) (σ : Equiv.Perm (Fin d)) (a b : Fin d) :
    SmallChange (uniform w d σ) (uniform w d ((Equiv.swap a b).trans σ)) := by
  have h (i : Fin d) (ha : i ≠ a) (hb : i ≠ b) : ((Equiv.swap a b).trans σ) i = σ i := by
    simp [Equiv.swap_apply_of_ne_of_ne ha hb]
  exact ⟨uniform_sdiff_le _ _ a b (fun i ha hb => (h i ha hb).symm), uniform_sdiff_le _ _ a b h⟩

theorem sortPerm_change {d : ℕ} (w : ℕ) (σ : Equiv.Perm (Fin d)) (k : ℕ) :
    SmallChange (uniform w d (sortPerm σ k)) (uniform w d (sortPerm σ (k+1))) := by
  by_cases hk : k < d
  · rw [sortPerm_step σ hk]; apply uniform_swap_change
  · rw [sortPerm, dif_neg hk]; apply SmallChange.refl

/-- A uniform two-partner rewire (including an identity rewire). There is no change
of half, slot grid, or width hidden in this predicate. -/
def Rewire (w d : ℕ) (L M : Layout) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (i j : Fin d),
    L = uniform w d σ ∧ M = uniform w d ((Equiv.swap i j).trans σ)

/-- `merge q` has `2q` input links; `grow q` has `q`. `single` is the fixed
zero-level case, not an attempted merge of zero pairs. -/
inductive Mode where
  | merge (q : ℕ)
  | grow (q : ℕ)
  | single
  deriving DecidableEq, Repr

namespace Mode

def input : Mode → ℕ
  | .merge q => 2*q
  | .grow q => q
  | .single => 1

def output : Mode → ℕ
  | .merge q | .grow q => 2*q
  | .single => 1

/-- The number of strict promotions, not counting their initial state. -/
def promotions : Mode → ℕ
  | .merge q | .grow q => q
  | .single => 1

def outWidth : Mode → ℕ → ℕ
  | .merge _, w | .single, w => 2*w
  | .grow _, w => w

/-- Bit positions promoted to the low half in one promotion. -/
def jump : Mode → ℕ → ℕ
  | .merge _, w => 2*w
  | .grow _, w | .single, w => w

/-- The literal layout after `h` promotions (`0 ≤ h ≤ promotions`). -/
def mix : Mode → ℕ → ℕ → Layout
  | .merge q, w, h => E66Layout.merge w q h
  | .grow q, w, h => E66Layout.grow w q h
  | .single, w, h => if h = 0 then uniform w 1 (Equiv.refl _) else uniform (2*w) 1 (Equiv.refl _)

/-- Upper permutation inherited from the final promotion, *not* reset to identity. -/
def endPerm : (m : Mode) → Equiv.Perm (Fin m.output)
  | .merge q | .grow q => interlace q
  | .single => Equiv.refl _

def sortLayout (m : Mode) (w k : ℕ) : Layout :=
  uniform (m.outWidth w) m.output (sortPerm m.endPerm k)

def snapshot (m : Mode) (w u : ℕ) : Layout :=
  if u < m.promotions then m.mix w u else m.sortLayout w (u-m.promotions)

/-- Both endpoints included; a sort fixing an already-fixed position is a hold. -/
def count (m : Mode) := m.promotions + m.output + 1

@[simp] theorem mix_zero (m : Mode) (w : ℕ) : m.mix w 0 = uniform w m.input (Equiv.refl _) := by
  cases m <;> simp [mix, input]

theorem mix_done (m : Mode) (w : ℕ) : m.mix w m.promotions = m.sortLayout w 0 := by
  cases m <;> simp [mix, promotions, sortLayout, outWidth, output, endPerm, merge_done, grow_done]

theorem snapshot_sort {m : Mode} {u : ℕ} (w : ℕ) (hu : m.promotions ≤ u) :
    m.snapshot w u = m.sortLayout w (u-m.promotions) := by simp [snapshot, Nat.not_lt.mpr hu]

theorem snapshot_mix {m : Mode} {u : ℕ} (w : ℕ) (hu : u ≤ m.promotions) :
    m.snapshot w u = m.mix w u := by
  rcases hu.lt_or_eq with h | rfl
  · simp [snapshot,h]
  · simp [snapshot, mix_done]

@[simp] theorem snapshot_zero (m : Mode) (w : ℕ) : m.snapshot w 0 = uniform w m.input (Equiv.refl _) := by
  rw [snapshot_mix w (Nat.zero_le _), mix_zero]

theorem snapshot_last (m : Mode) (w : ℕ) :
    m.snapshot w (m.count-1) = uniform (m.outWidth w) m.output (Equiv.refl _) := by
  simp only [count, Nat.add_sub_cancel]
  rw [snapshot_sort w (Nat.le_add_right ..), Nat.add_sub_cancel_left, sortLayout, sortPerm_done _ le_rfl]

theorem output_le (m : Mode) : m.output ≤ 2*m.input := by
  cases m <;> simp [output,input]; omega

theorem promotions_le (m : Mode) : m.promotions ≤ m.input := by
  cases m <;> simp [promotions,input]; omega

theorem outWidth_pos (m : Mode) {w : ℕ} (hw : 0 < w) : 0 < m.outWidth w := by
  cases m <;> simp [outWidth,hw]

theorem jump_choice (m : Mode) (w : ℕ) : m.jump w = w ∨ m.jump w = 2*w := by
  cases m <;> simp [jump]

theorem total_jump (m : Mode) (w : ℕ) : m.promotions * m.jump w = m.input*w := by
  cases m <;> simp [promotions,jump,input]; ring

theorem sortLayout_half (m : Mode) (w k : ℕ) : (m.sortLayout w k).half = 2*(m.input*w) := by
  cases m <;> simp [sortLayout,uniform,input,output,outWidth] <;> ring

theorem mix_half {m : Mode} {h : ℕ} (w : ℕ) (hh : h ≤ m.promotions) :
    (m.mix w h).half = m.input*w + h*m.jump w := by
  cases m with
  | merge q => change (2*q+2*h)*w = 2*q*w + h*(2*w); ring
  | grow q => change (q+h)*w = q*w + h*w; ring
  | single =>
    change h ≤ 1 at hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl <;> simp [mix,uniform,input,jump,two_mul]

/-- A closed half formula, including the entire sort and any holds. -/
theorem snapshot_half (m : Mode) (w u : ℕ) :
    (m.snapshot w u).half = m.input*w + min u m.promotions * m.jump w := by
  by_cases hu : u ≤ m.promotions
  · rw [snapshot_mix w hu, mix_half w hu, min_eq_left hu]
  · have h := Nat.le_of_not_ge hu
    rw [snapshot_sort w h, sortLayout_half, min_eq_right h, total_jump, two_mul]

theorem snapshot_half_succ (m : Mode) (w u : ℕ) :
    (m.snapshot w (u+1)).half = (m.snapshot w u).half + if u < m.promotions then m.jump w else 0 := by
  rw [snapshot_half,snapshot_half]
  by_cases hu : u < m.promotions
  · rw [min_eq_left hu, min_eq_left hu.le, if_pos hu, Nat.succ_mul, Nat.add_assoc]
  · have h := Nat.le_of_not_gt hu
    rw [min_eq_right (by omega : m.promotions ≤ u+1), min_eq_right h, if_neg hu, Nat.add_zero]

theorem snapshot_regular (m : Mode) {w : ℕ} (hw : 0 < w) (u : ℕ) : (m.snapshot w u).Regular := by
  by_cases hu : u < m.promotions
  · rw [snapshot_mix w hu.le]
    cases m with
    | merge q => exact merge_regular hw hu.le
    | grow q => exact grow_regular hw hu.le
    | single =>
      change u < 1 at hu
      rw [show u = 0 by omega, mix_zero]; apply uniform_regular hw
  · rw [snapshot_sort w (Nat.le_of_not_gt hu)]
    exact uniform_regular (m.outWidth_pos hw) _ _

theorem snapshot_width {m : Mode} {w u : ℕ} {e : Link} (he : e ∈ (m.snapshot w u).links) :
    e.bits = w ∨ e.bits = m.outWidth w := by
  by_cases hu : u < m.promotions
  · rw [snapshot_mix w hu.le] at he
    cases m with
    | merge q => exact merge_width he
    | grow q => exact .inl (grow_width he)
    | single =>
      change u < 1 at hu; rw [show u = 0 by omega, mix_zero] at he
      exact .inl (uniform_width he)
  · rw [snapshot_sort w (Nat.le_of_not_gt hu)] at he
    exact .inr (uniform_width he)

theorem snapshot_card (m : Mode) {w : ℕ} (hw : 0 < w) (u : ℕ) :
    m.input ≤ (m.snapshot w u).links.card ∧ (m.snapshot w u).links.card ≤ m.output := by
  by_cases hu : u < m.promotions
  · rw [snapshot_mix w hu.le]
    cases m with
    | merge q => simp only [mix,input,output,merge_card hw (show u ≤ q from hu.le),le_refl,and_self]
    | grow q =>
      change u < q at hu
      simp only [mix,input,output,grow_card hw hu.le]; omega
    | single =>
      change u < 1 at hu; rw [show u = 0 by omega, mix_zero, uniform_card hw]; exact ⟨le_rfl,le_rfl⟩
  · rw [snapshot_sort w (Nat.le_of_not_gt hu), sortLayout, uniform_card (m.outWidth_pos hw)]
    cases m <;> simp [input,output]; omega

theorem snapshot_indices {m : Mode} {w u : ℕ} (hw : 0 < w) {e : Link}
    (he : e ∈ (m.snapshot w u).links) : e.xi < 2*m.input ∧ e.yi < 4*m.input := by
  by_cases hu : u < m.promotions
  · rw [snapshot_mix w hu.le] at he
    cases m with
    | merge q =>
      obtain ⟨hx,_,hy⟩ := merge_indices hw (show u ≤ q from hu.le) he
      simp only [input]; omega
    | grow q =>
      change u < q at hu
      obtain ⟨hx,_,hy⟩ := grow_indices hw hu.le he
      simp only [input]; omega
    | single =>
      change u < 1 at hu; rw [show u = 0 by omega, mix_zero] at he
      obtain ⟨hx,_,hy⟩ := uniform_indices hw he
      exact ⟨by omega,by omega⟩
  · rw [snapshot_sort w (Nat.le_of_not_gt hu)] at he
    obtain ⟨hx,_,hy⟩ := uniform_indices (m.outWidth_pos hw) he
    have := m.output_le; omega

/-- Actual sort transitions on the completed grid. The sort begins at precisely the
last mix state (the interlaced permutation), so no permutation jump is needed. -/
theorem snapshot_rewire {m : Mode} {u : ℕ} (w : ℕ) (hlo : m.promotions ≤ u) (hhi : u+1 < m.count) :
    Rewire (m.outWidth w) m.output (m.snapshot w u) (m.snapshot w (u+1)) := by
  rw [snapshot_sort w hlo, snapshot_sort w (hlo.trans (Nat.le_succ _))]
  let k := u-m.promotions
  have hk : k < m.output := by unfold count at hhi; dsimp [k]; omega
  have hs : u+1-m.promotions = k+1 := by dsimp [k]; omega
  rw [hs]; exact ⟨sortPerm m.endPerm k, ⟨k,hk⟩, _, rfl, congrArg (uniform _ _) (sortPerm_step _ hk)⟩

private theorem mix_change {m : Mode} {w h : ℕ} (hw : 0 < w) (hh : h < m.promotions) :
    SmallChange (m.mix w h) (m.mix w (h+1)) := by
  cases m with
  | merge q =>
    have p := merge_promotion hw (show h < q from hh)
    change SmallChange (E66Layout.merge w q h) (E66Layout.merge w q (h+1))
    constructor
    · rw [p.removed, retiringLinks_card _ hw]
    · rw [p.added, appendedLinks_card (by omega)]
  | grow q =>
    have p := grow_promotion hw (show h < q from hh)
    change SmallChange (E66Layout.grow w q h) (E66Layout.grow w q (h+1))
    constructor
    · rw [p.removed, retiringLinks_card _ hw]; decide
    · rw [p.added, appendedLinks_card hw]
  | single =>
    change h < 1 at hh; rw [show h = 0 by omega]; simp only [mix, ↓reduceIte, Nat.zero_add, Nat.one_ne_zero]
    constructor <;> apply (Finset.card_le_card Finset.sdiff_subset).trans
    · rw [uniform_card hw]; decide
    · rw [uniform_card (by omega : 0 < 2*w)]; decide

theorem snapshot_change (m : Mode) {w : ℕ} (hw : 0 < w) (u : ℕ) :
    SmallChange (m.snapshot w u) (m.snapshot w (u+1)) := by
  by_cases hu : u < m.promotions
  · rw [snapshot_mix w hu.le, snapshot_mix w hu]; exact mix_change hw hu
  · have h := Nat.le_of_not_gt hu
    rw [snapshot_sort w h, snapshot_sort w (h.trans (Nat.le_succ _)),
      show u+1-m.promotions = (u-m.promotions)+1 by omega]
    apply sortPerm_change

end Mode

/-- The only clock input. No growth, positivity, spacing, or physical cutoff is
silently assumed in addition to the two displayed hypotheses. -/
structure Shape where
  level : ℕ → ℕ
  le_round : ∀ n, level n ≤ n
  step : ∀ n, level (n+1) = level n ∨ level (n+1) = level n + 1

/-- Starting half in round `n`. -/
def s (n : ℕ) : ℕ := 2^n

namespace Shape

/-- Adapter for clocks supplied via inequalities instead of the two-way alternative. -/
def ofBounds (level : ℕ → ℕ) (hl : ∀ n, level n ≤ n) (hm : ∀ n, level n ≤ level (n+1))
    (hs : ∀ n, level (n+1) ≤ level n+1) : Shape :=
  ⟨level, hl, fun n => by have := hm n; have := hs n; omega⟩

def d (C : Shape) (n : ℕ) : ℕ := 2^(C.level n)

def w (C : Shape) (n : ℕ) : ℕ := 2^(n-C.level n)

theorem d_pos (C : Shape) (n : ℕ) : 0 < C.d n := pow_pos (by decide) _
theorem w_pos (C : Shape) (n : ℕ) : 0 < C.w n := pow_pos (by decide) _

theorem d_mul_w (C : Shape) (n : ℕ) : C.d n * C.w n = s n := by
  rw [d,w,s,← pow_add, Nat.add_sub_of_le (C.le_round n)]

theorem d_even (C : Shape) {n : ℕ} (hp : 1 ≤ C.level n) : 2 ∣ C.d n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C.level n ≠ 0)
  exact ⟨2^k, by simp [d,hk,pow_succ,Nat.mul_comm]⟩

theorem two_mul_half_d (C : Shape) {n : ℕ} (hp : 1 ≤ C.level n) : 2*(C.d n/2) = C.d n :=
  Nat.mul_div_cancel' (C.d_even hp)

theorem fixed_axes (C : Shape) {n : ℕ} (h : C.level (n+1) = C.level n) :
    C.d (n+1) = C.d n ∧ C.w (n+1) = 2*C.w n := by
  have := C.le_round n
  simp [d,w,h,show n+1-C.level n = (n-C.level n)+1 by omega,pow_succ,Nat.mul_comm]

theorem rising_axes (C : Shape) {n : ℕ} (h : C.level (n+1) = C.level n+1) :
    C.d (n+1) = 2*C.d n ∧ C.w (n+1) = C.w n := by
  simp [d,w,h,pow_succ,Nat.mul_comm]

/-- Determine the arithmetic operation from the actual clock. -/
def mode (C : Shape) (n : ℕ) : Mode :=
  if C.level (n+1) = C.level n then
    if C.level n = 0 then .single else .merge (C.d n/2)
  else .grow (C.d n)

theorem mode_axes (C : Shape) (n : ℕ) :
    (C.mode n).input = C.d n ∧ (C.mode n).output = C.d (n+1) ∧
      (C.mode n).outWidth (C.w n) = C.w (n+1) := by
  rcases C.step n with h | h
  · obtain ⟨hd,hw⟩ := C.fixed_axes h
    by_cases hz : C.level n = 0
    · simp [mode,h,hz,Mode.input,Mode.output,Mode.outWidth,hw,d]
    · simp [mode,h,hz,Mode.input,Mode.output,Mode.outWidth,hd,hw,C.two_mul_half_d (by omega : 1 ≤ C.level n)]
  · obtain ⟨hd,hw⟩ := C.rising_axes h
    have hn : C.level (n+1) ≠ C.level n := by omega
    simp [mode,hn,Mode.input,Mode.output,Mode.outWidth,hd,hw]

def promotions (C : Shape) (n : ℕ) := (C.mode n).promotions

def jump (C : Shape) (n : ℕ) := (C.mode n).jump (C.w n)

def count (C : Shape) (n : ℕ) := (C.mode n).count

def snapshot (C : Shape) (n u : ℕ) : Layout := (C.mode n).snapshot (C.w n) u

/-- First absolute epoch of a round; the represented interval is `[first n,first (n+1))`. -/
def first (C : Shape) : ℕ → ℕ
  | 0 => 0
  | n+1 => C.first n + C.count n

/-- Compute the round/local step at *every* epoch by carrying at the end of a round. -/
def locate (C : Shape) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | e+1 =>
    let (n,u) := C.locate e
    if u+1 < C.count n then (n,u+1) else (n+1,0)

def roundOf (C : Shape) (e : ℕ) := (C.locate e).1

def stepOf (C : Shape) (e : ℕ) := (C.locate e).2

/-- The total physical layout calendar. It is independent of any subsequent assignment
of integer sites to epochs. -/
def layout (C : Shape) (e : ℕ) : Layout := C.snapshot (C.roundOf e) (C.stepOf e)

@[simp] theorem count_pos (C : Shape) (n : ℕ) : 0 < C.count n := Nat.succ_pos _

@[simp] theorem first_zero (C : Shape) : C.first 0 = 0 := rfl

@[simp] theorem first_succ (C : Shape) (n : ℕ) : C.first (n+1) = C.first n + C.count n := rfl

theorem first_eq_sum (C : Shape) (n : ℕ) : C.first n = ∑ i ∈ Finset.range n, C.count i := by
  induction n with
  | zero => simp
  | succ n ih => rw [first_succ,Finset.sum_range_succ,ih]

theorem first_strictMono (C : Shape) : StrictMono C.first := by
  apply strictMono_nat_of_lt_succ
  intro n; rw [first_succ]; exact Nat.lt_add_of_pos_right (C.count_pos n)

@[simp] theorem roundOf_zero (C : Shape) : C.roundOf 0 = 0 := rfl
@[simp] theorem stepOf_zero (C : Shape) : C.stepOf 0 = 0 := rfl

theorem locate_succ (C : Shape) (e : ℕ) : C.locate (e+1) =
    if C.stepOf e + 1 < C.count (C.roundOf e) then (C.roundOf e, C.stepOf e + 1)
    else (C.roundOf e + 1, 0) := by
  rw [locate]; rfl

theorem next_within (C : Shape) {e : ℕ} (h : C.stepOf e + 1 < C.count (C.roundOf e)) :
    C.roundOf (e+1) = C.roundOf e ∧ C.stepOf (e+1) = C.stepOf e + 1 := by
  have hx := C.locate_succ e; rw [if_pos h] at hx
  constructor
  · change (C.locate (e+1)).1 = _; rw [hx]
  · change (C.locate (e+1)).2 = _; rw [hx]

theorem next_round (C : Shape) {e : ℕ} (h : C.count (C.roundOf e) ≤ C.stepOf e + 1) :
    C.roundOf (e+1) = C.roundOf e + 1 ∧ C.stepOf (e+1) = 0 := by
  have hx := C.locate_succ e; rw [if_neg (Nat.not_lt.mpr h)] at hx
  constructor
  · change (C.locate (e+1)).1 = _; rw [hx]
  · change (C.locate (e+1)).2 = _; rw [hx]

/-- The decoder lands in range, with no omitted or fictitious epochs. -/
theorem coordinates (C : Shape) (e : ℕ) :
    C.stepOf e < C.count (C.roundOf e) ∧ C.first (C.roundOf e) + C.stepOf e = e := by
  induction e with
  | zero => simp
  | succ e ih =>
    by_cases h : C.stepOf e + 1 < C.count (C.roundOf e)
    · obtain ⟨hn,hu⟩ := C.next_within h
      rw [hn,hu]; exact ⟨h,by omega⟩
    · obtain ⟨hn,hu⟩ := C.next_round (Nat.le_of_not_gt h)
      rw [hn,hu,first_succ]; exact ⟨C.count_pos _,by omega⟩

theorem roundOf_eq_iff (C : Shape) (e n : ℕ) :
    C.roundOf e = n ↔ C.first n ≤ e ∧ e < C.first (n+1) := by
  obtain ⟨hu,he⟩ := C.coordinates e
  constructor
  · rintro rfl; rw [first_succ]; omega
  · rintro ⟨hlo,hhi⟩
    apply le_antisymm
    · by_contra! h
      have hh : C.first (n+1) ≤ C.first (C.roundOf e) := C.first_strictMono.monotone h
      omega
    · by_contra! h
      have hh := C.first_strictMono.monotone (Nat.succ_le_of_lt h); rw [first_succ] at hh; omega

theorem roundOf_flat (C : Shape) {n u : ℕ} (hu : u < C.count n) :
    C.roundOf (C.first n + u) = n :=
  (C.roundOf_eq_iff _ _).2 ⟨Nat.le_add_right .., Nat.add_lt_add_left hu _⟩

theorem stepOf_flat (C : Shape) {n u : ℕ} (hu : u < C.count n) :
    C.stepOf (C.first n + u) = u := by
  have he := (C.coordinates (C.first n + u)).2
  rw [C.roundOf_flat hu] at he; omega

theorem layout_flat (C : Shape) {n u : ℕ} (hu : u < C.count n) :
    C.layout (C.first n + u) = C.snapshot n u := by rw [layout, C.roundOf_flat hu, C.stepOf_flat hu]

/-- The dyadic grid doubles on a rise and stays fixed otherwise; no power-of-two
case needs to be inferred from an inequality on an unknown layout. -/
theorem d_fixed_iff (C : Shape) (n : ℕ) : C.d (n+1) = C.d n ↔ C.level (n+1) = C.level n := by
  refine ⟨fun hd => ?_,fun h => (C.fixed_axes h).1⟩
  rcases C.step n with h | h
  · exact h
  · have := (C.rising_axes h).1; have := C.d_pos n; omega

theorem d_double_iff (C : Shape) (n : ℕ) : C.d (n+1) = 2*C.d n ↔ C.level (n+1) = C.level n+1 := by
  refine ⟨fun hd => ?_,fun h => (C.rising_axes h).1⟩
  rcases C.step n with h | h
  · have := (C.fixed_axes h).1; have := C.d_pos n; omega
  · exact h

theorem mode_merge (C : Shape) {n : ℕ} (hf : C.d (n+1) = C.d n) (hp : 1 ≤ C.level n) :
    C.mode n = .merge (C.d n/2) := by simp [mode, (C.d_fixed_iff n).1 hf, show C.level n ≠ 0 by omega]

theorem mode_grow (C : Shape) {n : ℕ} (hr : C.d (n+1) = 2*C.d n) : C.mode n = .grow (C.d n) := by
  have := (C.d_double_iff n).1 hr
  simp [mode, show C.level (n+1) ≠ C.level n by omega]

theorem mode_single (C : Shape) {n : ℕ} (hf : C.d (n+1) = C.d n) (hz : C.level n = 0) :
    C.mode n = .single := by simp [mode, (C.d_fixed_iff n).1 hf, hz]

/-- No interpretation of `merge w (1/2)` can implement a fixed-singleton round:
its purported start already has the wrong half. -/
theorem singleton_not_merge {w : ℕ} (hw : 0 < w) :
    (merge w (1/2) 0).half ≠ (uniform w 1 (Equiv.refl _)).half := by simp [merge,uniform]; omega

theorem merge_parameters (C : Shape) {n : ℕ} (hf : C.d (n+1) = C.d n) (hp : 1 ≤ C.level n) :
    C.promotions n = C.d n/2 ∧ C.jump n = 2*C.w n := by simp [promotions,jump,C.mode_merge hf hp,Mode.promotions,Mode.jump]

theorem grow_parameters (C : Shape) {n : ℕ} (hr : C.d (n+1) = 2*C.d n) :
    C.promotions n = C.d n ∧ C.jump n = C.w n := by simp [promotions,jump,C.mode_grow hr,Mode.promotions,Mode.jump]

/-- Inclusive promotion paths, in the *fixed* `E66LayoutBase` constructors. -/
theorem snapshot_merge (C : Shape) {n g : ℕ} (hf : C.d (n+1) = C.d n) (hp : 1 ≤ C.level n)
    (hg : g ≤ C.d n/2) : C.snapshot n g = merge (C.w n) (C.d n/2) g := by
  rw [snapshot,C.mode_merge hf hp]; exact Mode.snapshot_mix (m := .merge (C.d n/2)) _ hg

theorem snapshot_grow (C : Shape) {n g : ℕ} (hr : C.d (n+1) = 2*C.d n) (hg : g ≤ C.d n) :
    C.snapshot n g = grow (C.w n) (C.d n) g := by
  rw [snapshot,C.mode_grow hr]; exact Mode.snapshot_mix (m := .grow (C.d n)) _ hg

theorem snapshot_single (C : Shape) {n : ℕ} (hf : C.d (n+1) = C.d n) (hz : C.level n = 0) :
    C.promotions n = 1 ∧ C.jump n = C.w n ∧
    C.snapshot n 0 = uniform (C.w n) 1 (Equiv.refl _) ∧
    C.snapshot n 1 = uniform (2*C.w n) 1 (Equiv.refl _) := by
  simp [promotions,jump,snapshot,C.mode_single hf hz,Mode.promotions,Mode.jump,Mode.input,
    Mode.snapshot_sort _ (show Mode.single.promotions ≤ 1 by decide),Mode.sortLayout,
    Mode.outWidth,Mode.output,Mode.endPerm]

theorem count_eq (C : Shape) (n : ℕ) : C.count n = C.promotions n + C.d (n+1) + 1 := by
  rw [count,Mode.count,(C.mode_axes n).2.1]; rfl

theorem promotions_le_d (C : Shape) (n : ℕ) : C.promotions n ≤ C.d n := by
  rw [← (C.mode_axes n).1]; exact (C.mode n).promotions_le

theorem d_next_le (C : Shape) (n : ℕ) : C.d (n+1) ≤ 2*C.d n := by
  obtain ⟨hi,ho,_⟩ := C.mode_axes n; rw [← hi,← ho]; exact (C.mode n).output_le

/-- Linear operation bound, including all the identity swaps. The snapshot count is
one larger; the extra edge in the infinite calendar is an unchanged round seam. -/
theorem steps_le (C : Shape) (n : ℕ) : C.count n - 1 ≤ 3*C.d n := by
  rw [count_eq]; have := C.promotions_le_d n; have := C.d_next_le n; omega

theorem count_le (C : Shape) (n : ℕ) : C.count n ≤ 4*C.d n := by
  have := C.steps_le n; have := C.d_pos n; omega

@[simp] theorem snapshot_zero (C : Shape) (n : ℕ) : C.snapshot n 0 = uniform (C.w n) (C.d n) (Equiv.refl _) := by
  rw [snapshot,Mode.snapshot_zero]; exact congrArg (fun d => uniform (C.w n) d (Equiv.refl _)) (C.mode_axes n).1

theorem snapshot_last (C : Shape) (n : ℕ) :
    C.snapshot n (C.count n-1) = uniform (C.w (n+1)) (C.d (n+1)) (Equiv.refl _) := by
  rw [snapshot,count,Mode.snapshot_last,(C.mode_axes n).2.2,(C.mode_axes n).2.1]

theorem seam (C : Shape) (n : ℕ) : C.snapshot n (C.count n-1) = C.snapshot (n+1) 0 := by
  rw [snapshot_last,snapshot_zero]

theorem snapshot_regular (C : Shape) (n u : ℕ) : (C.snapshot n u).Regular :=
  Mode.snapshot_regular _ (C.w_pos n) u

theorem snapshot_width (C : Shape) {n u : ℕ} {e : Link} (he : e ∈ (C.snapshot n u).links) :
    e.bits = C.w n ∨ e.bits = C.w (n+1) := by
  rw [← (C.mode_axes n).2.2]; exact Mode.snapshot_width he

theorem snapshot_indices (C : Shape) {n u : ℕ} {e : Link} (he : e ∈ (C.snapshot n u).links) :
    e.xi < 2*C.d n ∧ e.yi < 4*C.d n := by
  rw [← (C.mode_axes n).1]; exact Mode.snapshot_indices (C.w_pos n) he

theorem snapshot_card (C : Shape) (n u : ℕ) :
    C.d n ≤ (C.snapshot n u).links.card ∧ (C.snapshot n u).links.card ≤ C.d (n+1) := by
  rw [← (C.mode_axes n).1,← (C.mode_axes n).2.1]; exact Mode.snapshot_card _ (C.w_pos n) u

theorem snapshot_change (C : Shape) (n u : ℕ) : SmallChange (C.snapshot n u) (C.snapshot n (u+1)) :=
  Mode.snapshot_change _ (C.w_pos n) u

theorem jump_choice (C : Shape) (n : ℕ) : C.jump n = C.w n ∨ C.jump n = 2*C.w n :=
  Mode.jump_choice _ _

theorem promotions_mul_jump (C : Shape) (n : ℕ) : C.promotions n * C.jump n = s n := by
  rw [promotions,jump,Mode.total_jump,(C.mode_axes n).1,C.d_mul_w]

theorem snapshot_half (C : Shape) (n u : ℕ) :
    (C.snapshot n u).half = s n + min u (C.promotions n) * C.jump n := by
  rw [snapshot,Mode.snapshot_half,(C.mode_axes n).1,C.d_mul_w]; rfl

theorem snapshot_half_bounds (C : Shape) (n u : ℕ) :
    s n ≤ (C.snapshot n u).half ∧ (C.snapshot n u).half ≤ 2*s n := by
  rw [snapshot_half]
  have ht := C.promotions_mul_jump n
  have hh := Nat.mul_le_mul_right (C.jump n) (min_le_right u (C.promotions n))
  omega

theorem snapshot_half_succ (C : Shape) (n u : ℕ) :
    (C.snapshot n (u+1)).half = (C.snapshot n u).half + if u < C.promotions n then C.jump n else 0 :=
  Mode.snapshot_half_succ _ _ _

/-- The end of mixing and the entire sort are at the next half, not between halves. -/
theorem sort_half (C : Shape) {n u : ℕ} (hu : C.promotions n ≤ u) : (C.snapshot n u).half = 2*s n := by
  rw [snapshot_half,min_eq_right hu,C.promotions_mul_jump,two_mul]

theorem sort_uniform (C : Shape) {n u : ℕ} (hu : C.promotions n ≤ u) :
    ∃ σ : Equiv.Perm (Fin (C.d (n+1))), C.snapshot n u = uniform (C.w (n+1)) (C.d (n+1)) σ := by
  rw [← (C.mode_axes n).2.1,← (C.mode_axes n).2.2]; exact ⟨_,Mode.snapshot_sort _ hu⟩

theorem sort_step (C : Shape) {n u : ℕ} (hlo : C.promotions n ≤ u) (hhi : u+1 < C.count n) :
    Rewire (C.w (n+1)) (C.d (n+1)) (C.snapshot n u) (C.snapshot n (u+1)) := by
  rw [← (C.mode_axes n).2.1,← (C.mode_axes n).2.2]; exact Mode.snapshot_rewire _ hlo hhi

/-- The actual permutation after `k` sorting positions (the case `k = 0` is the last merge). -/
theorem sort_merge (C : Shape) {n : ℕ} (hf : C.d (n+1) = C.d n) (hp : 1 ≤ C.level n) (k : ℕ) :
    C.snapshot n (C.d n/2+k) =
      uniform (2*C.w n) (2*(C.d n/2)) (sortPerm (interlace (C.d n/2)) k) := by
  rw [snapshot,C.mode_merge hf hp,Mode.snapshot_sort _ (Nat.le_add_right (C.d n/2) k)]
  simp [Mode.sortLayout,Mode.promotions,Mode.outWidth,Mode.output,Mode.endPerm]

theorem sort_grow (C : Shape) {n : ℕ} (hr : C.d (n+1) = 2*C.d n) (k : ℕ) :
    C.snapshot n (C.d n+k) = uniform (C.w n) (2*C.d n) (sortPerm (interlace (C.d n)) k) := by
  rw [snapshot,C.mode_grow hr,Mode.snapshot_sort _ (Nat.le_add_right (C.d n) k)]
  simp [Mode.sortLayout,Mode.promotions,Mode.outWidth,Mode.output,Mode.endPerm]

/-- The existing exact `Promotion` certificates transport to the scheduled states. -/
theorem promotion_merge (C : Shape) {n g : ℕ} (hf : C.d (n+1) = C.d n) (hp : 1 ≤ C.level n)
    (hg : g < C.d n/2) : Layout.Promotion (C.snapshot n g) (C.snapshot n (g+1))
      (retiringLinks 2 (C.w n) (C.d n/2) g) (appendedLinks (2*C.w n) (C.d n/2) g) := by
  rw [C.snapshot_merge hf hp hg.le,C.snapshot_merge hf hp hg]; exact merge_promotion (C.w_pos n) hg

theorem promotion_grow (C : Shape) {n g : ℕ} (hr : C.d (n+1) = 2*C.d n) (hg : g < C.d n) :
    Layout.Promotion (C.snapshot n g) (C.snapshot n (g+1))
      (retiringLinks 1 (C.w n) (C.d n) g) (appendedLinks (C.w n) (C.d n) g) := by
  rw [C.snapshot_grow hr hg.le,C.snapshot_grow hr hg]; exact grow_promotion (C.w_pos n) hg

private theorem one_links (w : ℕ) : (uniform w 1 (Equiv.refl _)).links = {atom w 0 1} := by
  ext e; rw [mem_uniform_links, Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩; rw [Subsingleton.elim i (0 : Fin 1)]; rfl
  · rintro rfl; exact ⟨0,rfl⟩

/-- Even the singleton replacement only retires at the bottom and appends at the top. -/
theorem promotion_single (C : Shape) {n : ℕ} (hf : C.d (n+1) = C.d n) (hz : C.level n = 0) :
    Layout.Promotion (C.snapshot n 0) (C.snapshot n 1) {atom (C.w n) 0 1} {atom (2*C.w n) 0 1} := by
  obtain ⟨_,_,h0,h1⟩ := C.snapshot_single hf hz; rw [h0,h1]
  have hw := C.w_pos n
  have hne : atom (C.w n) 0 1 ≠ atom (2*C.w n) 0 1 := by
    intro hh; have h := congrArg Link.bits hh; change C.w n = 2*C.w n at h; omega
  have hd : Disjoint ({atom (C.w n) 0 1} : Finset Link) {atom (2*C.w n) 0 1} := by simpa using hne
  constructor <;> simp only [one_links]
  · exact hd.sdiff_eq_left
  · exact hd.sdiff_eq_right
  · rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.filter_singleton]
    change ∅ = if 1*(2*C.w n) ≤ 1*C.w n then _ else _
    rw [if_neg (by omega)]
  · rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.filter_singleton]
    change ∅ = if 1*(2*C.w n) < 2*(1*C.w n) then _ else _
    rw [if_neg (by omega)]

theorem snapshot_promotion (C : Shape) {n u : ℕ} (hu : u < C.promotions n) :
    ∃ r b, Layout.Promotion (C.snapshot n u) (C.snapshot n (u+1)) r b := by
  rcases C.step n with hf | hr
  · have hd := (C.fixed_axes hf).1
    by_cases hz : C.level n = 0
    · have hq := (C.snapshot_single hd hz).1
      rw [show u = 0 by omega]; exact ⟨_,_,C.promotion_single hd hz⟩
    · have hp : 1 ≤ C.level n := by omega
      rw [(C.merge_parameters hd hp).1] at hu; exact ⟨_,_,C.promotion_merge hd hp hu⟩
  · have hd := (C.rising_axes hr).1
    rw [(C.grow_parameters hd).1] at hu; exact ⟨_,_,C.promotion_grow hd hu⟩

/-- The two descriptions of epoch indices are equivalent, with the actual computable
decoder `roundOf`, `stepOf` as inverse, not just a cardinal equivalence. -/
def epochs (C : Shape) : (Σ n, Fin (C.count n)) ≃ ℕ where
  toFun p := C.first p.1 + p.2.val
  invFun e := ⟨C.roundOf e, ⟨C.stepOf e,(C.coordinates e).1⟩⟩
  left_inv := by
    rintro ⟨n,⟨u,hu⟩⟩
    exact Sigma.ext (C.roundOf_flat hu) ((Fin.heq_ext_iff (congrArg C.count (C.roundOf_flat hu))).2 (C.stepOf_flat hu))
  right_inv e := (C.coordinates e).2

/-- Sorted initial and final snapshots of the round as *absolute* epochs. -/
theorem layout_first (C : Shape) (n : ℕ) : C.layout (C.first n) = uniform (C.w n) (C.d n) (Equiv.refl _) := by
  simpa only [Nat.add_zero,snapshot_zero] using C.layout_flat (C.count_pos n)

theorem layout_last (C : Shape) (n : ℕ) :
    C.layout (C.first (n+1)-1) = uniform (C.w (n+1)) (C.d (n+1)) (Equiv.refl _) := by
  have hp := C.count_pos n
  rw [first_succ,show C.first n + C.count n - 1 = C.first n + (C.count n-1) by omega,
    C.layout_flat (by omega : C.count n-1 < C.count n),snapshot_last]

theorem layout_next_within (C : Shape) {e : ℕ} (h : C.stepOf e + 1 < C.count (C.roundOf e)) :
    C.layout (e+1) = C.snapshot (C.roundOf e) (C.stepOf e+1) := by
  rw [layout,(C.next_within h).1,(C.next_within h).2]

theorem layout_seam (C : Shape) {e : ℕ} (h : C.count (C.roundOf e) ≤ C.stepOf e + 1) :
    C.layout e = C.layout (e+1) := by
  obtain ⟨hn,hu⟩ := C.next_round h
  have := (C.coordinates e).1
  calc C.layout e = C.snapshot (C.roundOf e) (C.count (C.roundOf e)-1) :=
         congrArg (C.snapshot (C.roundOf e)) (by omega : C.stepOf e = _)
       _ = C.snapshot (C.roundOf e+1) 0 := C.seam _
       _ = C.layout (e+1) := by rw [layout,hn,hu]

theorem layout_regular (C : Shape) (e : ℕ) : (C.layout e).Regular := C.snapshot_regular _ _

theorem layout_width (C : Shape) {e : ℕ} {l : Link} (hl : l ∈ (C.layout e).links) :
    l.bits = C.w (C.roundOf e) ∨ l.bits = C.w (C.roundOf e+1) := C.snapshot_width hl

theorem layout_indices (C : Shape) {e : ℕ} {l : Link} (hl : l ∈ (C.layout e).links) :
    l.xi < 2*C.d (C.roundOf e) ∧ l.yi < 4*C.d (C.roundOf e) := C.snapshot_indices hl

theorem layout_card (C : Shape) (e : ℕ) : C.d (C.roundOf e) ≤ (C.layout e).links.card ∧
    (C.layout e).links.card ≤ C.d (C.roundOf e+1) := C.snapshot_card _ _

theorem layout_half_bounds (C : Shape) (e : ℕ) :
    s (C.roundOf e) ≤ (C.layout e).half ∧ (C.layout e).half ≤ 2*s (C.roundOf e) := C.snapshot_half_bounds _ _

theorem layout_promotion (C : Shape) {e : ℕ} (h : C.stepOf e < C.promotions (C.roundOf e)) :
    ∃ r b, Layout.Promotion (C.layout e) (C.layout (e+1)) r b := by
  have hc := C.count_eq (C.roundOf e)
  rw [C.layout_next_within (by omega : C.stepOf e + 1 < C.count (C.roundOf e))]
  exact C.snapshot_promotion h

theorem layout_rewire (C : Shape) {e : ℕ} (hs : C.promotions (C.roundOf e) ≤ C.stepOf e)
    (hi : C.stepOf e + 1 < C.count (C.roundOf e)) :
    Rewire (C.w (C.roundOf e+1)) (C.d (C.roundOf e+1)) (C.layout e) (C.layout (e+1)) := by
  rw [C.layout_next_within hi]; exact C.sort_step hs hi

/-- Uniform change bound on *unrestricted consecutive natural epochs*, including seams. -/
theorem layout_change (C : Shape) (e : ℕ) : SmallChange (C.layout e) (C.layout (e+1)) := by
  by_cases h : C.stepOf e + 1 < C.count (C.roundOf e)
  · rw [C.layout_next_within h]; exact C.snapshot_change _ _
  · rw [← C.layout_seam (Nat.le_of_not_gt h)]; apply SmallChange.refl

theorem layout_symmDiff_le (C : Shape) (e : ℕ) :
    (symmDiff (C.layout e).links (C.layout (e+1)).links).card ≤ 4 := (C.layout_change e).symmDiff_le

/-- Zero increment on every sort and seam, and precisely the prescribed jump on every promotion. -/
theorem layout_half_succ (C : Shape) (e : ℕ) : (C.layout (e+1)).half = (C.layout e).half +
    if C.stepOf e < C.promotions (C.roundOf e) then C.jump (C.roundOf e) else 0 := by
  by_cases h : C.stepOf e + 1 < C.count (C.roundOf e)
  · rw [C.layout_next_within h]; exact C.snapshot_half_succ _ _
  · rw [← C.layout_seam (Nat.le_of_not_gt h)]
    have hc := C.count_eq (C.roundOf e)
    rw [if_neg (by omega : ¬ C.stepOf e < C.promotions (C.roundOf e)),Nat.add_zero]

theorem snapshot_half_step_bounds (C : Shape) (n u : ℕ) :
    (C.snapshot n u).half ≤ (C.snapshot n (u+1)).half ∧
    (C.snapshot n (u+1)).half ≤ (C.snapshot n u).half + 2*C.w n := by
  rw [snapshot_half_succ]; have := C.jump_choice n; split <;> omega

theorem half_monotone (C : Shape) : Monotone fun e => (C.layout e).half := by
  apply monotone_nat_of_le_succ
  intro e; rw [C.layout_half_succ]; exact Nat.le_add_right ..

theorem period_dvd (C : Shape) {a b : ℕ} (hab : a ≤ b) : (C.layout a).period ∣ (C.layout b).period :=
  pow_dvd_pow 2 (Nat.mul_le_mul_left 2 (C.half_monotone hab))

theorem period_monotone (C : Shape) : Monotone fun e => (C.layout e).period :=
  fun _ b h => Nat.le_of_dvd (C.layout b).period_pos (C.period_dvd h)

theorem w_monotone (C : Shape) : Monotone C.w := by
  apply monotone_nat_of_le_succ
  intro n; rcases C.step n with hf | hr
  · rw [(C.fixed_axes hf).2]; omega
  · rw [(C.rising_axes hr).2]

/-- Optional f54 cohort bound on *actual link widths*. No bound on a cohort's lifetime
is true for arbitrary consecutive rises, so spacing is explicit and local to this result. -/
theorem width_span (C : Shape) (space : ∀ t, C.level (t+2) ≤ C.level t+1)
    {n m u v : ℕ} {a b : Link} (ha : a ∈ (C.snapshot n u).links) (hb : b ∈ (C.snapshot m v).links)
    (hab : a.bits = b.bits) : m ≤ n+2 := by
  have wa := C.snapshot_width ha; have wb := C.snapshot_width hb
  have wn : C.w n ≤ C.w (n+1) := C.w_monotone (Nat.le_succ n)
  have wm : C.w m ≤ C.w (m+1) := C.w_monotone (Nat.le_succ m)
  by_contra! h
  have hstep := space (n+1); have hle := C.le_round (n+1)
  have hs : C.w (n+1) < C.w ((n+1)+2) :=
    Nat.pow_lt_pow_right (by decide) (by omega : n+1-C.level (n+1) < (n+1)+2-C.level ((n+1)+2))
  have hh := C.w_monotone (by omega : (n+1)+2 ≤ m)
  omega

end Shape
end E66Calendar
