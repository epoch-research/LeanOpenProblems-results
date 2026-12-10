import Submission.PinCore

/-!
# Rows of the rooted pinned-subdivision transform

The typed vertices are an old vertex, a pole indexed by its *old* color class,
or the privately indexed middle of one edge. Only the old roots and the two
poles are roots. Rows are either a consecutive pair on a subdivision chain or
the spoke from one pole to an old nonroot. The row is ultimately oriented by
the *new* color, independently of which direction it was constructed in.
-/

namespace Erdos571.PinCore.Rows

open LowerTemplate SimpleGraph
open scoped Sym2

variable {r a b s h : ℕ}

/-- Vertex before assigning the two blocks of `Fin` indices. -/
inductive Site (r a b s : ℕ) where
  | old (x : Fin r ⊕ Fin a)
  | pole (c : Bool)
  | mid (t : Fin b) (j : Fin s)

/-- Chain rows and spoke rows, still typed. -/
abbrev Row (a b s : ℕ) := (Fin b × Fin (s+1)) ⊕ Fin a

noncomputable def roots (r : ℕ) : (Fin r ⊕ Bool) ≃ Fin (r+2) :=
  Fintype.equivFinOfCardEq (by simp)

noncomputable def vars (a b s : ℕ) : (Fin a ⊕ (Fin b × Fin s)) ≃ Fin (a+s*b) :=
  Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])

noncomputable def rows (a b s : ℕ) : Row a b s ≃ Fin ((s+1)*b+a) :=
  Fintype.equivFinOfCardEq (by simp [Row, Nat.mul_comm])

private def split : Site r a b s ≃ (Fin r ⊕ Bool) ⊕ (Fin a ⊕ (Fin b × Fin s)) where
  toFun
    | .old (.inl v) => .inl (.inl v)
    | .old (.inr w) => .inr (.inl w)
    | .pole c => .inl (.inr c)
    | .mid t j => .inr (.inr (t,j))
  invFun
    | .inl (.inl v) => .old (.inl v)
    | .inl (.inr c) => .pole c
    | .inr (.inl w) => .old (.inr w)
    | .inr (.inr (t,j)) => .mid t j
  left_inv := by rintro ((v | w) | c | ⟨t,j⟩) <;> rfl
  right_inv := by rintro ((v | c) | (w | ⟨t,j⟩)) <;> rfl

noncomputable def pack (r a b s : ℕ) : Site r a b s ≃ Fin (r+2) ⊕ Fin (a+s*b) :=
  split.trans <| (roots r).sumCongr (vars a b s)

/-- Ordered chain of typed vertices for a single template edge. -/
def line (T : Template r a b) (s : ℕ) (t : Fin b) : Fin (s+2) → Site r a b s :=
  Fin.cases (.old (T.left t)) <| Fin.lastCases (.old (T.right t)) (Site.mid t)

@[simp] theorem line_zero (T : Template r a b) (s : ℕ) (t : Fin b) :
    line T s t 0 = .old (T.left t) := by simp [line]

@[simp] theorem line_last (T : Template r a b) (s : ℕ) (t : Fin b) :
    line T s t (Fin.last (s+1)) = .old (T.right t) := by
  change line T s t (Fin.last s).succ = _
  rw [line, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem line_mid (T : Template r a b) (s : ℕ) (t : Fin b) (j : Fin s) :
    line T s t j.castSucc.succ = .mid t j := by simp [line]

theorem pos_cases (p : Fin (s+2)) :
    p = 0 ∨ p = Fin.last (s+1) ∨ ∃ j : Fin s, p = j.castSucc.succ := by
  refine Fin.cases (.inl rfl) (fun q ↦ ?_) p
  exact Fin.lastCases (.inr (.inl rfl)) (fun j ↦ .inr (.inr ⟨j,rfl⟩)) q

private theorem line_injective (T : Template r a b) (s : ℕ) (t : Fin b) :
    Function.Injective (line T s t) := by
  let index : Site r a b s → Fin (s+2)
    | .old x => if x = T.left t then 0 else Fin.last (s+1)
    | .pole _ => 0
    | .mid _ j => j.castSucc.succ
  apply Function.LeftInverse.injective (g := index)
  intro p
  rcases pos_cases p with rfl | rfl | ⟨j,rfl⟩ <;> simp [index, (T.nonLoop t).symm]

private theorem pole_ne_line (T : Template r a b) (s : ℕ) (c : Bool) (t : Fin b)
    (p : Fin (s+2)) : Site.pole c ≠ line T s t p := by
  rcases pos_cases p with rfl | rfl | ⟨j,rfl⟩ <;> simp

private theorem mid_tag (T : Template r a b) {t u : Fin b} {j : Fin s} {p : Fin (s+2)}
    (he : Site.mid t j = line T s u p) : t = u := by
  rcases pos_cases p with rfl | rfl | ⟨i,rfl⟩ <;> simp_all

private def segment (T : Template r a b) (s : ℕ) (t : Fin b) (j : Fin (s+1)) :=
  s(line T s t j.castSucc, line T s t j.succ)

/-- Even the two end segments have a private midpoint when the path is subdivided. -/
private theorem mid_mem_segment (T : Template r a b) (s : ℕ) (t : Fin b) (j : Fin ((s+1)+1)) :
    ∃ m : Fin (s+1), Site.mid t m ∈ segment T (s+1) t j := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact ⟨0, Sym2.mem_iff.mpr <| .inr (line_mid T (s+1) t 0).symm⟩
  · exact ⟨i, Sym2.mem_iff.mpr <| .inl (line_mid T (s+1) t i).symm⟩

private theorem segment_injective (T : Template r a b) (s : ℕ) :
    Function.Injective (fun x : Fin b × Fin (s+1) ↦ segment T s x.1 x.2) := by
  rintro ⟨t,j⟩ ⟨u,k⟩ he
  change segment T s t j = segment T s u k at he
  have htu : t = u := by
    cases s with
    | zero =>
      have hj : j = 0 := Fin.eq_zero j
      have hk : k = 0 := Fin.eq_zero k
      subst j k
      change s(line T 0 t 0, line T 0 t (Fin.last 1)) =
        s(line T 0 u 0, line T 0 u (Fin.last 1)) at he
      simp only [line_zero, line_last] at he
      exact T.uniqueEdge ((Sym2.map.injective (f := Site.old (b := b) (s := 0)) (fun _ _ ↦ Site.old.inj)) he)
    | succ s =>
      obtain ⟨m, hm⟩ := mid_mem_segment T s t j
      rw [he] at hm
      exact (Sym2.mem_iff.mp hm).elim (mid_tag T) (mid_tag T)
  subst u
  congr 1
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Fin.castSucc_injective _ (line_injective T s t h₁)
  · have e₁ := congrArg Fin.val (line_injective T s t h₁)
    have e₂ := congrArg Fin.val (line_injective T s t h₂)
    simp only [Fin.val_castSucc, Fin.val_succ] at e₁ e₂
    omega

/-- Unoriented endpoint pair. The pole of an old nonroot is chosen by its original color. -/
def ends (I : Pattern r a b) (s : ℕ) : Row a b s → Site r a b s × Site r a b s
  | .inl (t,j) => (line I.T s t j.castSucc, line I.T s t j.succ)
  | .inr w => (.pole (I.color (.inr w)), .old (.inr w))

private theorem segment_ne_spoke (I : Pattern r a b) (s : ℕ) (t : Fin b) (j : Fin (s+1))
    (w : Fin a) : segment I.T s t j ≠ s(.pole (I.color (.inr w)), .old (.inr w)) := by
  intro he
  have hm : Site.pole (I.color (.inr w)) ∈ segment I.T s t j := by
    rw [he]; exact Sym2.mem_iff.mpr (.inl rfl)
  exact (Sym2.mem_iff.mp hm).elim (pole_ne_line I.T s _ t _) (pole_ne_line I.T s _ t _)

private theorem ends_injective (I : Pattern r a b) (s : ℕ) : Function.Injective
    (fun x ↦ s((ends I s x).1, (ends I s x).2)) := by
  rintro (⟨t,j⟩ | w) (⟨u,k⟩ | z) he
  · exact congrArg Sum.inl (segment_injective I.T s he)
  · exact (segment_ne_spoke I s t j z he).elim
  · exact (segment_ne_spoke I s u k w he.symm).elim
  · rcases Sym2.eq_iff.mp he with ⟨_,h⟩ | ⟨h,_⟩
    · exact congrArg Sum.inr (Sum.inr.inj (Site.old.inj h))
    · cases h

/-- Alternating color of a position counted from the left. -/
def bit : ℕ → Bool
  | 0 => false
  | n+1 => !(bit n)

/-- An even-length subdivision puts both ends in the same class. -/
def shade (I : Pattern r a b) (s : ℕ) : Site r a b s → Bool
  | .old x => I.color x && bit (s+1)
  | .mid _ j => bit (j.val+1)
  | .pole c => !(c && bit (s+1))

private theorem shade_line (I : Pattern r a b) (s : ℕ) (t : Fin b) (p : Fin (s+2)) :
    shade I s (line I.T s t p) = bit p.val := by
  rcases pos_cases p with rfl | rfl | ⟨j,rfl⟩ <;> simp [shade, I.left_false, I.right_true, bit]

/-- The two colors on every row differ before it is oriented. -/
theorem shade_ne (I : Pattern r a b) (s : ℕ) (e : Row a b s) :
    shade I s (ends I s e).1 ≠ shade I s (ends I s e).2 := by
  rcases e with ⟨t,j⟩ | w
  · change shade I s (line I.T s t j.castSucc) ≠ shade I s (line I.T s t j.succ)
    rw [shade_line, shade_line, Fin.val_castSucc, Fin.val_succ, bit]
    exact (Bool.not_ne_self _).symm
  · exact Bool.not_ne_self _

/-- Orient each row from its newly false end to its newly true end. -/
def ordered (I : Pattern r a b) (s : ℕ) (e : Row a b s) : Site r a b s × Site r a b s :=
  if shade I s (ends I s e).1 then (ends I s e).swap else ends I s e

theorem ordered_cases (I : Pattern r a b) (s : ℕ) (e : Row a b s) :
    ordered I s e = ends I s e ∨ ordered I s e = (ends I s e).swap := by
  unfold ordered
  split <;> simp

private theorem ordered_colors (I : Pattern r a b) (s : ℕ) (e : Row a b s) :
    shade I s (ordered I s e).1 = false ∧ shade I s (ordered I s e).2 = true := by
  have hn := shade_ne I s e
  cases h₁ : shade I s (ends I s e).1 <;> cases h₂ : shade I s (ends I s e).2 <;>
    simp_all [ordered]

private theorem ordered_pair (I : Pattern r a b) (s : ℕ) (e : Row a b s) :
    s((ordered I s e).1, (ordered I s e).2) = s((ends I s e).1, (ends I s e).2) := by
  rcases ordered_cases I s e with he | he <;> rw [he]
  exact Sym2.eq_swap

private def internal (x : Site r a b s) := ∃ w, pack r a b s x = Sum.inr w

private theorem old_internal (w : Fin a) : internal (Site.old (r := r) (b := b) (s := s) (.inr w)) :=
  ⟨vars a b s (.inl w), rfl⟩

private theorem mid_internal (t : Fin b) (j : Fin s) : internal (Site.mid (r := r) (a := a) t j) :=
  ⟨vars a b s (.inr (t,j)), rfl⟩

private theorem ends_internal (I : Pattern r a b) (s : ℕ) (e : Row a b s) :
    internal (ends I s e).1 ∨ internal (ends I s e).2 := by
  rcases e with ⟨t,j⟩ | w
  · change internal (line I.T s t j.castSucc) ∨ internal (line I.T s t j.succ)
    cases s with
    | zero =>
      have hj : j = 0 := Fin.eq_zero j
      subst j
      change internal (line I.T 0 t 0) ∨ internal (line I.T 0 t (Fin.last 1))
      rw [line_zero, line_last]
      rcases I.T.touchesInternal t with ⟨w,hw⟩ | ⟨w,hw⟩ <;> rw [hw]
      · exact .inl (old_internal _)
      · exact .inr (old_internal _)
    | succ s =>
      obtain ⟨m, hm⟩ := mid_mem_segment I.T s t j
      rcases Sym2.mem_iff.mp hm with h | h <;> rw [← h]
      · exact .inl (mid_internal _ _)
      · exact .inr (mid_internal _ _)
  · exact .inr (old_internal _)

/-- The numbered successor rows, as a rooted simple template. -/
noncomputable def rowTemplate (I : Pattern r a b) (s : ℕ) : Template (r+2) (a+s*b) ((s+1)*b+a) where
  left i := pack r a b s (ordered I s ((rows a b s).symm i)).1
  right i := pack r a b s (ordered I s ((rows a b s).symm i)).2
  nonLoop i he := by
    let e := (rows a b s).symm i
    have hc := congrArg (shade I s) ((pack r a b s).injective he)
    rw [(ordered_colors I s e).1, (ordered_colors I s e).2] at hc
    contradiction
  uniqueEdge := by
    intro i j hij
    apply (rows a b s).symm.injective
    apply ends_injective I s
    change s((ends I s _).1, (ends I s _).2) = s((ends I s _).1, (ends I s _).2)
    rw [← ordered_pair, ← ordered_pair I s ((rows a b s).symm j)]
    exact (Sym2.map.injective (pack r a b s).injective) hij
  touchesInternal i := by
    let e := (rows a b s).symm i
    change internal (ordered I s e).1 ∨ internal (ordered I s e).2
    rcases ordered_cases I s e with he | he <;> rw [he]
    · exact ends_internal I s e
    · exact (ends_internal I s e).symm

/-- Color pulled through the numbering of roots and variables. -/
noncomputable def rowColor (I : Pattern r a b) (s : ℕ) (x : Fin (r+2) ⊕ Fin (a+s*b)) : Bool :=
  shade I s ((pack r a b s).symm x)

@[simp] theorem rowColor_pack (I : Pattern r a b) (s : ℕ) (x : Site r a b s) :
    rowColor I s (pack r a b s x) = shade I s x := by simp [rowColor]

theorem row_left_false (I : Pattern r a b) (s : ℕ) (i) :
    rowColor I s ((rowTemplate I s).left i) = false := by
  rw [rowTemplate, rowColor_pack]; exact (ordered_colors I s _).1

theorem row_right_true (I : Pattern r a b) (s : ℕ) (i) :
    rowColor I s ((rowTemplate I s).right i) = true := by
  rw [rowTemplate, rowColor_pack]; exact (ordered_colors I s _).2

/-- There is always a false old variable. For the true class, a first midpoint
works on a subdivided edge; without subdivision use a true old variable. -/
theorem row_both (I : Pattern r a b) (s : ℕ) (hb : 0 < b) (c : Bool) :
    ∃ w, rowColor I s (.inr w) = c := by
  cases c with
  | false =>
    obtain ⟨w,hw⟩ := I.both false
    refine ⟨vars a b s (.inl w), ?_⟩
    change rowColor I s (pack r a b s (.old (.inr w))) = false
    simp [shade, hw]
  | true =>
    cases s with
    | zero =>
      obtain ⟨w,hw⟩ := I.both true
      refine ⟨vars a b 0 (.inl w), ?_⟩
      change rowColor I 0 (pack r a b 0 (.old (.inr w))) = true
      simp [shade, hw, bit]
    | succ s =>
      let t : Fin b := ⟨0,hb⟩
      refine ⟨vars a b (s+1) (.inr (t,0)), ?_⟩
      change rowColor I (s+1) (pack r a b (s+1) (.mid t 0)) = true
      rw [rowColor_pack]; rfl

end Erdos571.PinCore.Rows
