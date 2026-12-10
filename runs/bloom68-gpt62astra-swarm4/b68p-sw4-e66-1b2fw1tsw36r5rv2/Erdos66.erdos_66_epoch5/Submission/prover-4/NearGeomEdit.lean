import Submission.NearGeomBase

/-! Change one digit, keeping both outside pieces unchanged. -/
noncomputable section
namespace Erdos66.Geom

structure Outside (q : ℕ → ℕ) (f x y : ℕ) : Prop where
  bot : x % P q f = y % P q f
  top : x / P q (f+1) = y / P q (f+1)

namespace Outside
variable {q : ℕ → ℕ} {f g x y z : ℕ}
lemma symm (h : Outside q f x y) : Outside q f y x := ⟨h.bot.symm,h.top.symm⟩
lemma trans (h : Outside q f x y) (k : Outside q f y z) : Outside q f x z :=
  ⟨h.bot.trans k.bot,h.top.trans k.top⟩
lemma mod_down (h : Outside q f x y) (hg : g ≤ f) : x % P q g = y % P q g :=
  Nat.ModEq.of_dvd (P_dvd hg) h.bot
lemma div_up (h : Outside q f x y) (hg : f < g) : x / P q g = y / P q g :=
  div_eq_of_dvd (P_dvd hg) h.top
lemma digit_ne (h : Outside q f x y) (hg : g ≠ f) : digit q g x = digit q g y := by
  rcases lt_or_gt_of_ne hg with hgf | hfg
  · exact digit_eq_of_mod (P_dvd hgf) h.bot
  · exact digit_eq_of_div hfg h.top
lemma eq_of_digit (h : Outside q f x y) (hd : digit q f x = digit q f y) : x=y := by
  have eb : x % P q (f+1) = y % P q (f+1) := by simp only [mod_P_succ,h.bot,hd]
  simpa only [Nat.mod_add_div] using congrArg₂ (fun a b => a+P q (f+1)*b) eb h.top
end Outside

/-- Insert `d` into position `f` in the mixed radix representation of `a`. -/
def putDigit (q : ℕ → ℕ) (f a d : ℕ) := a % P q f + P q f * (d + q f * (a / P q (f+1)))

lemma putDigit_div {q : ℕ → ℕ} (hq : ∀ i, 0 < q i) (f a d : ℕ) :
    putDigit q f a d / P q f = d + q f*(a/P q (f+1)) := by
  simp only [putDigit, Nat.add_mul_div_left _ _ (P_pos hq _), Nat.div_eq_of_lt (Nat.mod_lt _ (P_pos hq _)), zero_add]

lemma outside_putDigit {q : ℕ → ℕ} (hq : ∀ i, 0 < q i) {f a d : ℕ} (hd : d < q f) :
    Outside q f a (putDigit q f a d) := by
  constructor
  · simp [putDigit]
  · conv_rhs => rw [P_succ,←Nat.div_div_eq_div_mul,putDigit_div hq]
    rw [Nat.add_mul_div_left _ _ (hq _),Nat.div_eq_of_lt hd,zero_add]

lemma digit_putDigit {q : ℕ → ℕ} (hq : ∀ i, 0 < q i) {f a d : ℕ} (hd : d < q f) :
    digit q f (putDigit q f a d) = d := by simp [digit,putDigit_div hq,Nat.mod_eq_of_lt hd]

/-- Equal actual incoming carry from known low pieces. -/
lemma carry_of_bottom {q : ℕ → ℕ} {f : ℕ} {z w : ℕ × ℕ}
    (ha : z.1 % P q f = w.1 % P q f) (hb : z.2 % P q f = w.2 % P q f) :
    carry q f z = carry q f w := by simp only [carry,ha,hb]

/-- Equal incoming carry also follows from equal high quotients of the two endpoints AND sum. -/
lemma carry_of_top {q : ℕ → ℕ} (hq : ∀ i, 0<q i) {f n n' : ℕ} {z w : ℕ × ℕ}
    (hs : z.1+z.2=n) (hs' : w.1+w.2=n') (en : n / P q f = n' / P q f)
    (ha : z.1 / P q f = w.1 / P q f) (hb : z.2 / P q f = w.2 / P q f) :
    carry q f z = carry q f w := by
  rw [←hs,←hs',sum_div z.1 z.2 _ (P_pos hq f),sum_div w.1 w.2 _ (P_pos hq f),ha,hb] at en
  exact Nat.add_left_cancel en

/-- All entering carries (including the one at the re-edited position) agree
once sums agree outside the edited position. -/
lemma carries_outside {q : ℕ → ℕ} (hq : ∀ i, 0<q i) {f n n' : ℕ} {z w : ℕ × ℕ}
    (hs : z.1+z.2=n) (hs' : w.1+w.2=n') (en : Outside q f n n')
    (ha : Outside q f z.1 w.1) (hb : Outside q f z.2 w.2) (g : ℕ) : carry q g z = carry q g w := by
  rcases le_or_gt g f with h|h
  · exact carry_of_bottom (ha.mod_down h) (hb.mod_down h)
  · exact carry_of_top hq hs hs' (en.div_up h) (ha.div_up h) (hb.div_up h)

/-- Joining a valid edited row, with **the original physical exit**, certifies
that the edited endpoints really do sum to the new integer target. -/
lemma sum_of_edit {q : ℕ → ℕ} (hq : ∀ i, 0<q i) {f n n' : ℕ} {z w : ℕ × ℕ}
    (hs : z.1+z.2=n) (en : Outside q f n n') (ha : Outside q f z.1 w.1) (hb : Outside q f z.2 w.2)
    (hd : (digit q f w.1 + digit q f w.2 + carry q f z) % q f = digit q f n')
    (ho : (digit q f w.1 + digit q f w.2 + carry q f z) / q f = carry q (f+1) z) : w.1+w.2=n' := by
  have hc := carry_of_bottom ha.bot hb.bot
  rw [hc] at hd ho
  have eo := (digit_out hq (a:=w.1) (b:=w.2) rfl).symm.trans ho
  have hsum : Outside q f (w.1+w.2) n' := by
    constructor
    · rw [←en.bot,←hs,Nat.add_mod,Nat.add_mod z.1,ha.bot,hb.bot]
    · rw [←en.top,←hs,sum_div _ _ _ (P_pos hq _),sum_div z.1 z.2 _ (P_pos hq _),ha.top,hb.top]
      exact congrArg (_ + ·) eo
  exact hsum.eq_of_digit ((digit_mod hq (a:=w.1) (b:=w.2) rfl).symm.trans hd)

/-- The interpolation between two targets uses the new target below `g`, the old above. -/
def mix (q : ℕ → ℕ) (g a b : ℕ) := b % P q g + P q g * (a / P q g)
lemma mix_mod (q : ℕ → ℕ) (g a b : ℕ) : mix q g a b % P q g = b % P q g := by simp [mix]
lemma mix_div {q : ℕ → ℕ} (hq : ∀ i, 0<q i) (g a b : ℕ) : mix q g a b / P q g = a / P q g := by
  simp [mix,Nat.add_mul_div_left _ _ (P_pos hq _)]
lemma outside_mix {q : ℕ → ℕ} (hq : ∀ i, 0<q i) (f a b : ℕ) : Outside q f (mix q f a b) (mix q (f+1) a b) := by
  constructor
  · rw [mix_mod]; exact Nat.ModEq.of_dvd (P_dvd (Nat.le_succ f)) (mix_mod _ _ _ _).symm
  · rw [mix_div hq]; exact div_eq_of_dvd (P_dvd (Nat.le_succ f)) (mix_div hq _ _ _)
end Erdos66.Geom
