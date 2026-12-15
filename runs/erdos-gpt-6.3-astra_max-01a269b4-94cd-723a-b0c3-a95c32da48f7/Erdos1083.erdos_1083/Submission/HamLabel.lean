import Submission.HamCochain

/-!
# Parity cochains on signed colors

The cochains `fan I n` live on lists of signed colors. On coherent lists
(no opposite pairs), `fan I (n+1)` plus its antipodal image is the
coboundary of `fan I n`. Symmetry under permutation and vanishing on
repeated labels imply the cochains vanish in degrees above the color count.
-/

namespace Erdos1083.Ham

noncomputable section

variable {X I : Type}

private def Symmetric (f : Co X) : Prop := ∀ l k, l.Perm k → f l = f k

private lemma d_symm {f : Co X} (hf : Symmetric f) : Symmetric (d f) := by
  intro l k h
  induction h generalizing f with
  | nil => rfl
  | cons x p ih =>
    simp only [d, hf _ _ p]
    congr 1
    exact ih (fun l k h => hf _ _ (h.cons x))
  | swap x y l =>
    have e : (fun k => f (y :: x :: k)) = (fun k => f (x :: y :: k)) :=
      funext fun k => hf _ _ (List.Perm.swap x y k)
    simp only [d, e]
    exact add_left_comm _ _ _
  | trans _ _ ih₁ ih₂ => exact (ih₁ hf).trans (ih₂ hf)

private lemma d_repeats {f : Co X} (hf : Symmetric f)
    (hz : ∀ l, ¬l.Nodup → f l = 0) (l : List X) (hn : ¬l.Nodup) : d f l = 0 := by
  classical
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x ∈ l
    · have e : (fun k => f (x :: x :: k)) = 0 := by
        funext k
        apply hz
        simp
      rw [d_symm hf _ _ ((List.perm_cons_erase hx).cons x), d, d, e,
        d_zero, add_zero, CharTwo.add_self_eq_zero]
    · have hn' : ¬l.Nodup := fun h => hn (List.nodup_cons.mpr ⟨hx, h⟩)
      rw [d, hz l hn', zero_add]
      apply ih _ _ hn'
      · exact fun k t h => hf _ _ (h.cons x)
      · exact fun k h => hz _ (fun hh => h hh.of_cons)

/-- Flip the sign of a label, preserving its color. -/
def opp (a : I × Bool) : I × Bool := (a.1, !a.2)

lemma opp_inv : Function.Involutive (opp (I := I)) := by
  intro a
  simp [opp]

/-- A coherent list of labels contains no complementary pair. -/
def Coherent (l : List (I × Bool)) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x = y

/-- Pick one of a pair of antipodal sets of labels. The well-order is
arbitrary; the choice must be invariant under permuting the list. -/
private def cut (l : List (I × Bool)) : ZMod 2 := by
  classical
  exact if WellOrderingRel l.toFinset (l.map opp).toFinset then 1 else 0

private lemma cut_symm : Symmetric (cut (I := I)) := by
  classical
  intro l k h
  have e : l.toFinset = k.toFinset := by ext; simp only [List.mem_toFinset, h.mem_iff]
  have e' : (l.map opp).toFinset = (k.map opp).toFinset := by
    ext
    simp only [List.mem_toFinset, (h.map opp).mem_iff]
  unfold cut
  rw [e, e']

private lemma cut_split (l : List (I × Bool)) (h : Coherent l) (hl : l ≠ []) :
    cut l + cut (l.map opp) = 1 := by
  classical
  have hne : l.toFinset ≠ (l.map opp).toFinset := by
    intro e
    obtain ⟨a, ha⟩ := l.exists_mem_of_ne_nil hl
    have hmem : opp a ∈ l.toFinset := by
      rw [e, List.mem_toFinset]
      exact List.mem_map_of_mem ha
    have hbad := congrArg Prod.snd (h _ (List.mem_toFinset.mp hmem) _ ha rfl)
    simp [opp] at hbad
  unfold cut
  rw [map_twice opp opp_inv]
  rcases trichotomous (r := WellOrderingRel) l.toFinset (l.map opp).toFinset with he | he | he
  · rw [if_pos he, if_neg (asymm he), add_zero]
  · contradiction
  · rw [if_neg (asymm he), if_pos he, zero_add]

/-- Start with one on the empty simplex, then split the coboundary. -/
def fan (I : Type) : ℕ → Co (I × Bool)
  | 0 => fun l => if l.isEmpty then 1 else 0
  | n + 1 => fun l => cut l * d (fan I n) l

private lemma fan_succ (n : ℕ) (l : List (I × Bool)) :
    fan I (n + 1) l = cut l * d (fan I n) l := rfl

private lemma fan_symm (n : ℕ) : Symmetric (fan I n) := by
  induction n with
  | zero =>
    intro l k h
    simp only [fan, List.isEmpty_iff, ← List.length_eq_zero_iff, h.length_eq]
  | succ n ih =>
    intro l k h
    rw [fan_succ, fan_succ, cut_symm _ _ h, d_symm ih _ _ h]

private lemma fan_repeats (n : ℕ) (l : List (I × Bool)) (hn : ¬l.Nodup) : fan I n l = 0 := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => exact (hn List.nodup_nil).elim
    | cons _ _ => rfl
  | succ n ih => rw [fan_succ, d_repeats (fan_symm n) ih _ hn, mul_zero]

private lemma fan_short (n : ℕ) (l : List (I × Bool)) (hl : l.length < n) : fan I n l = 0 := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    have e : d (fan I n) l = d 0 l := by
      apply d_congr
      intro k _ hk
      exact ih k (by omega)
    rw [fan_succ, e, d_zero, mul_zero]

theorem fan_vanish [Fintype I] {n : ℕ} (hn : Fintype.card I < n)
    (l : List (I × Bool)) (h : Coherent l) : fan I n l = 0 := by
  by_cases hl : l.Nodup
  · have hc := (hl.map_on (f := Prod.fst) h).length_le_card
    rw [List.length_map] at hc
    exact fan_short _ _ (lt_of_le_of_lt hc hn)
  · exact fan_repeats _ _ hl

private lemma fan_split_step (n : ℕ) (l : List (I × Bool)) (h : Coherent l)
    (e : d (fan I n) l = d (fan I n) (l.map opp)) :
    fan I (n + 1) l + fan I (n + 1) (l.map opp) = d (fan I n) l := by
  by_cases hl : l = []
  · subst l
    simp [fan, d]
  rw [fan_succ, fan_succ, ← e, ← add_mul, cut_split _ h hl, one_mul]

theorem fan_split (n : ℕ) (l : List (I × Bool)) (h : Coherent l) :
    fan I (n + 1) l + fan I (n + 1) (l.map opp) = d (fan I n) l := by
  induction n generalizing l with
  | zero =>
    apply fan_split_step _ _ h
    have e : pull opp (fan I 0) = fan I 0 := by
      funext k
      cases k <;> rfl
    rw [← d_pull, e]
  | succ n ih =>
    apply fan_split_step _ _ h
    apply CharTwo.add_eq_zero.mp
    rw [← d_pull, ← d_add]
    refine (d_congr _ (d (fan I n)) _ ?_).trans (d_d _ _)
    intro k hk _
    exact ih k (fun x hx y hy => h x (hk hx) y (hk hy))

end

end Erdos1083.Ham
