import Submission.RadixTransfer

/-! # Joint keys of tagged, padded field slots

Along the true antidiagonal both keys determine the tag, guard, and every
carry. Therefore a repeated key-pair implies that the field-plane roots
collide under their prescribed hue. Such slots have small total weight.
-/

namespace Erdos66.Radix
open Finset Fin.NatCast
open scoped Classical

variable {K p H : ℕ} [NeZero p] {C : Type*}

abbrev Point (K p H : ℕ) := Fin K × Fin p × Fin H
abbrev Hue (K p : ℕ) (C : Type*) := Fin K → Fin p → C

/-- The partner abscissa in this definition is uniquely determined by `X`. -/
def root (f : Fin K → Fin p → Fin p) (t u : Fin K) (X Y x : Fin p) : Prop :=
  f t x + f u (X-x) = Y

lemma sliceRep_card (f : Fin K → Fin p → Fin p) (t u : Fin K) (X Y : Fin p) :
    sliceRep f t u X Y = ((univ.filter (fun x : Fin p => f t x + f u (X-x) = Y)).card : ℝ) := by
  rw [card_filter]; simp [sliceRep]

/-- Marked plane target for the given pair of graph coefficients: two
solutions, even with the same ordered pair of individual hues. -/
def amb (f : Fin K → Fin p → Fin p) (hue : Hue K p C)
    (t u : Fin K) (X Y : Fin p) : Prop :=
  ∃ x x' : Fin p, x ≠ x' ∧ root f t u X Y x ∧ root f t u X Y x' ∧
    hue t x = hue t x' ∧ hue u (X-x) = hue u (X-x')

/-- The two `ℕ`'s in the key are in `[0,4)`. Recording both costs a factor 16. -/
def slotKey (f : Fin K → Fin p → Fin p) (hue : Hue K p C) (a : Point K p H) :
    Fin K × Fin H × ℕ × ℕ × C :=
  (a.1, a.2.2, bin p a.2.1.val, bin p (f a.1 a.2.1).val, hue a.1 a.2.1)

lemma bin_lt_four {a n : ℕ} (ha : a<n) : bin n a < 4 := by
  unfold bin; rw [Nat.div_lt_iff_lt_mul (by omega)]
  omega

/-- Input to the per-slot test with both tags and both guards still varying. -/
def sol (f : Fin K → Fin p → Fin p) (T : Fin K) (X : Fin p) (J : Fin H) (Y : Fin p)
    (c : ℕ) (a b : Point K p H) : Prop :=
  (chartEmb f a).val + (chartEmb f b).val + c ≡ pack T X J Y [MOD K*(p*(H*p))]

section Local
variable (f : Fin K → Fin p → Fin p) (hue : Hue K p C)
variable (T : Fin K) (X : Fin p) (J : Fin H) (Y : Fin p)
variable {c : ℕ} (hc : c ≤ 1)

def marked (a : Point K p H) : Prop :=
  let bt := borrow T.val a.1.val c
  let bx := borrow X.val a.2.1.val bt
  let bg := borrow J.val a.2.2.val bx
  amb f hue a.1 (mate T a.1 c hc) (X-bt) (Y-bg)

lemma sol_iff (a b : Point K p H) :
    sol f T X J Y c a b ↔
    let bt := borrow T.val a.1.val c
    let bx := borrow X.val a.2.1.val bt
    let bg := borrow J.val a.2.2.val bx
    b.1 = mate T a.1 c hc ∧ b.2.1 = mate X a.2.1 bt borrow_le_one ∧
    b.2.2 = mate J a.2.2 bx borrow_le_one ∧ f a.1 a.2.1 + f b.1 b.2.1 + (bg:Fin p) = Y :=
  pack_modEq_iff hc

include hc in
lemma sol_partner_unique {a b b' : Point K p H} (h : sol f T X J Y c a b)
    (h' : sol f T X J Y c a b') : b = b' := by
  rcases (sol_iff f T X J Y hc _ _).1 h with ⟨h1,h2,h3,_⟩
  rcases (sol_iff f T X J Y hc _ _).1 h' with ⟨h1',h2',h3',_⟩
  exact Prod.ext (h1.trans h1'.symm) (Prod.ext (h2.trans h2'.symm) (h3.trans h3'.symm))

include hc in
/-- Two solutions with the same ordered keys share all their internal
carries. This lemma records the carry from the abscissa: the earlier tag
carry and the later guard carry then agree by the exact tag and guard keys. -/
lemma same_x_carry {a b a' b' : Point K p H}
    (h : sol f T X J Y c a b) (h' : sol f T X J Y c a' b')
    (hl : slotKey f hue a = slotKey f hue a') (hr : slotKey f hue b = slotKey f hue b') :
    borrow X.val a.2.1.val (borrow T.val a.1.val c) =
      borrow X.val a'.2.1.val (borrow T.val a'.1.val c) := by
  rcases (sol_iff f T X J Y hc _ _).1 h with ⟨_,hz,_,_⟩
  rcases (sol_iff f T X J Y hc _ _).1 h' with ⟨_,hz',_,_⟩
  have ht := congrArg (fun k => k.1) hl
  have hb := congrArg (fun k => k.2.2.1) hl
  have hb' := congrArg (fun k => k.2.2.1) hr
  change a.1 = a'.1 at ht
  let ci := borrow T.val a.1.val c
  have hh : a.2.1.val + b.2.1.val + ci = X.val + p * borrow X.val a.2.1.val ci := by
    rw [hz]; exact mate_sum X a.2.1 borrow_le_one
  have hh' : a'.2.1.val + b'.2.1.val + ci = X.val + p * borrow X.val a'.2.1.val ci := by
    rw [hz', ← ht]; exact mate_sum X a'.2.1 borrow_le_one
  rw [← ht]
  exact same_carry_of_bins (NeZero.pos p) hb hb' hh hh'

/-- A repeated ordered pair of keys must be marked. -/
theorem duplicate_marked {a b a' b' : Point K p H}
    (h : sol f T X J Y c a b) (h' : sol f T X J Y c a' b') (hne : a ≠ a')
    (hl : slotKey f hue a = slotKey f hue a') (hr : slotKey f hue b = slotKey f hue b') :
    marked f hue T X J Y hc a := by
  obtain ⟨t,x,g⟩ := a
  obtain ⟨u,z,e⟩ := b
  obtain ⟨t',x',g'⟩ := a'
  obtain ⟨u',z',e'⟩ := b'
  have hcarry := same_x_carry f hue T X J Y hc h h' hl hr
  rcases Prod.mk.inj hl with ⟨h1, hl⟩
  rcases Prod.mk.inj hl with ⟨h2, hl⟩
  rcases Prod.mk.inj hr with ⟨h3, hr⟩
  rcases Prod.mk.inj hr with ⟨h4, hr⟩
  change t=t' at h1; change g=g' at h2
  change u=u' at h3; change e=e' at h4
  subst t'; subst g'; subst u'; subst e'
  have hxh := congrArg (fun k => k.2.2) hl
  have hzh := congrArg (fun k => k.2.2) hr
  rcases (sol_iff f T X J Y hc _ _).1 h with ⟨hu,hz,hg,hy⟩
  rcases (sol_iff f T X J Y hc _ _).1 h' with ⟨_,hz',_,hy'⟩
  change borrow X.val x.val (borrow T.val t.val c) = borrow X.val x'.val (borrow T.val t.val c) at hcarry
  dsimp only at hu hz hz' hy hy'
  rw [← hcarry] at hy'
  rw [mate_mod] at hz hz'
  subst u; subst z; subst z'
  refine ⟨x,x', ?_, ?_, ?_, hxh, hzh⟩
  · intro heq; exact hne (by rw [heq])
  · apply (eq_sub_iff_add_eq).2 hy
  · apply (eq_sub_iff_add_eq).2 hy'

/-- Repeated splits with only two possible carry values. -/
lemma sum_two_carries {ι M : Type*} [AddCommMonoid M] (s : Finset ι)
    (E : ι → ℕ) (hE : ∀ a ∈ s, E a ≤ 1) (g : ℕ → ι → M) :
    ∑ a ∈ s, g (E a) a = (∑ a ∈ s with E a=0, g 0 a) + ∑ a ∈ s with E a=1, g 1 a := by
  classical
  rw [← sum_filter_add_sum_filter_not s (fun a => E a = 0) (fun a => g (E a) a)]
  apply congrArg₂ (·+·)
  · refine sum_congr rfl fun a ha => ?_
    rw [(mem_filter.mp ha).2]
  · refine sum_congr ?_ fun a ha => ?_
    · ext a; simp only [mem_filter]; by_cases h : a ∈ s <;> simp [h]
      have := hE a h; omega
    · rw [(mem_filter.mp ha).2]

lemma sum_sparse_slices {m : Fin K → Fin K → Fin p → Fin p → Prop}
    {B D : ℝ} (hb : ∀ t u X' Y', sliceRep f t u X' Y' ≤ B) (hB : 0 ≤ B)
    (hm : ∀ e ≤ 1, ∀ U : Fin p, 
      ((univ.filter fun t : Fin K => borrow T.val t.val c=e ∧ m t (mate T t c hc) U Y).card : ℝ) ≤ D) :
    (∑ t : Fin K,
      if m t (mate T t c hc) (X-(borrow T.val t.val c : ℕ)) Y then
        sliceRep f t (mate T t c hc) (X-(borrow T.val t.val c : ℕ)) Y else 0) ≤ 2*D*B := by
  classical
  let E (t : Fin K) := borrow T.val t.val c
  let R (e : ℕ) (t : Fin K) := sliceRep f t (mate T t c hc) (X-e) Y
  let C (e : ℕ) (t : Fin K) := m t (mate T t c hc) (X-e) Y
  change (∑ t : Fin K, if C (E t) t then R (E t) t else 0) ≤ _
  rw [sum_two_carries univ E (fun t _ => borrow_le_one) (fun e t => if C e t then R e t else 0)]
  have one (e : ℕ) (he : e ≤ 1) :
      (∑ t : Fin K with E t=e, if C e t then R e t else 0) ≤ D*B := by
    rw [← sum_filter]
    have on : (univ.filter fun t => E t=e).filter (C e) = univ.filter (fun t => E t=e ∧ C e t) := by
      ext; simp only [mem_filter, mem_univ, true_and]
    rw [on]
    calc ∑ t : Fin K with E t=e ∧ C e t, R e t ≤ ∑ t : Fin K with E t=e ∧ C e t, B :=
          sum_le_sum fun t _ => hb ..
      _ ≤ D*B := by simp only [sum_const, nsmul_eq_mul]; gcongr; exact hm e he _
  linarith [one 0 (by omega),one 1 (by omega)]

/-- Number of actual, marked integer representations in the slot. -/
noncomputable def markedCount : ℝ :=
  ∑ a : Point K p H, ∑ b : Point K p H,
    if sol f T X J Y c a b ∧ marked f hue T X J Y hc a then (1:ℝ) else 0

lemma markedCount_eq : markedCount f hue T X J Y hc =
    (∑ t : Fin K, ∑ x : Fin p, ∑ g : Fin H,
      let bt := borrow T.val t.val c
      let bx := borrow X.val x.val bt
      let bg := borrow J.val g.val bx
      let u := mate T t c hc
      let X' := X-bt
      let Y' := Y-bg
      if amb f hue t u X' Y' ∧ root f t u X' Y' x then (1:ℝ) else 0) := by
  classical
  unfold markedCount
  simp_rw [Fintype.sum_prod_type, sol_iff f T X J Y hc]
  apply Fintype.sum_congr; intro t; apply Fintype.sum_congr; intro x; apply Fintype.sum_congr; intro g
  simp only [and_assoc, ite_and]
  simp [sum_ite_irrel, marked, root]
  rw [mate_mod X x]
  split <;> split <;> simp_all [eq_sub_iff_add_eq]

/-- The cost of marking at most `D` coefficient pairs per unwrapped
antidiagonal and plane target. Four target combinations (two tag carries,
two guard carries) account for the constant. -/
theorem markedCount_le {B D : ℝ} (hb : ∀ t u X' Y', sliceRep f t u X' Y' ≤ B) (hB : 0 ≤ B)
    (hm : ∀ e ≤ 1, ∀ U V : Fin p, 
      ((univ.filter fun t : Fin K => borrow T.val t.val c=e ∧
          amb f hue t (mate T t c hc) U V).card : ℝ) ≤ D) :
    markedCount f hue T X J Y hc ≤ 4*D*B*H := by
  classical
  rw [markedCount_eq]
  let u (t : Fin K) := mate T t c hc
  let X' (t : Fin K) := X - (borrow T.val t.val c : ℕ)
  let A (v : ℕ) (t : Fin K) (x : Fin p) : ℝ :=
    if amb f hue t (u t) (X' t) (Y-v) ∧ root f t (u t) (X' t) (Y-v) x then 1 else 0
  let bg (t : Fin K) (x : Fin p) (g : Fin H) :=
    borrow J.val g.val (borrow X.val x.val (borrow T.val t.val c))
  change (∑ t : Fin K, ∑ x : Fin p, ∑ g : Fin H, A (bg t x g) t x) ≤ _
  have split (t : Fin K) (x : Fin p) (g : Fin H) : A (bg t x g) t x ≤ A 0 t x + A 1 t x := by
    have h : bg t x g ≤ 1 := borrow_le_one
    have hA (v : ℕ) : 0 ≤ A v t x := by dsimp [A]; positivity
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hh|hh <;> rw [hh] <;> linarith [hA 0,hA 1]
  have sum_one (v : ℕ) : (∑ t : Fin K, ∑ x : Fin p, A v t x) ≤ 2*D*B := by
    have he (t : Fin K) : (∑ x : Fin p, A v t x) =
        if amb f hue t (u t) (X' t) (Y-v) then sliceRep f t (u t) (X' t) (Y-v) else 0 := by
      by_cases h : amb f hue t (u t) (X' t) (Y-v) <;> simp [A, h, sliceRep, root]
    simp_rw [he]
    exact sum_sparse_slices f T X (Y-v) hc hb hB (fun e he U => hm e he U _)
  calc _ ≤ ∑ t : Fin K, ∑ x : Fin p, ∑ _g : Fin H, (A 0 t x + A 1 t x) := by
            exact sum_le_sum fun t _ => sum_le_sum fun x _ => sum_le_sum fun g _ => split t x g
       _ = (H:ℝ)*((∑ t : Fin K, ∑ x : Fin p, A 0 t x) + (∑ t : Fin K, ∑ x : Fin p, A 1 t x)) := by
            simp [Finset.mul_sum, mul_add, Finset.sum_add_distrib, nsmul_eq_mul]
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (add_le_add (sum_one 0) (sum_one 1)) (show 0≤(H:ℝ) by positivity)]

/-- Per-representation effective targets in the field. -/
def abscissaTgt (a : Point K p H) : Fin p := X - (borrow T.val a.1.val c : ℕ)
def guardBorrow (a : Point K p H) : ℕ :=
  borrow J.val a.2.2.val (borrow X.val a.2.1.val (borrow T.val a.1.val c))
def ordinateTgt (a : Point K p H) : Fin p := Y - (guardBorrow T X J (c:=c) a : ℕ)
def nextCarry (a : Point K p H) : ℕ :=
  borrow Y.val (f a.1 a.2.1).val (guardBorrow T X J (c:=c) a)

include hc in
lemma sol_root {a b : Point K p H} (hs : sol f T X J Y c a b) :
    root f a.1 b.1 (abscissaTgt T X (c:=c) a) (ordinateTgt T X J Y (c:=c) a) a.2.1 := by
  have ⟨_,hz,_,hy⟩ := (sol_iff f T X J Y hc a b).1 hs
  rw [mate_mod] at hz
  change _ = (abscissaTgt T X (c:=c) a)-a.2.1 at hz
  change f _ _ + f _ _ = Y-_
  rw [← hz,eq_sub_iff_add_eq]; exact hy

include hc in
lemma guardBorrow_eq_of_keys {a b a' b' : Point K p H}
    (h : sol f T X J Y c a b) (h' : sol f T X J Y c a' b')
    (hl : slotKey f hue a = slotKey f hue a') (hr : slotKey f hue b = slotKey f hue b') :
    guardBorrow T X J (c:=c) a = guardBorrow T X J (c:=c) a' := by
  have hg : a.2.2 = a'.2.2 := congrArg (fun k => k.2.1) hl
  unfold guardBorrow
  rw [hg, same_x_carry f hue T X J Y hc h h' hl hr]

include hc in
theorem nextCarry_eq_of_keys {a b a' b' : Point K p H}
    (h : sol f T X J Y c a b) (h' : sol f T X J Y c a' b')
    (hl : slotKey f hue a = slotKey f hue a') (hr : slotKey f hue b = slotKey f hue b') :
    nextCarry f T X J Y (c:=c) a = nextCarry f T X J Y (c:=c) a' := by
  have keyBin (v w : Point K p H) (he : slotKey f hue v = slotKey f hue w) :
      bin p (f v.1 v.2.1).val = bin p (f w.1 w.2.1).val := congrArg (fun k => k.2.2.2.1) he
  have eqn (v w : Point K p H) (hs : sol f T X J Y c v w) :
      (f v.1 v.2.1).val + (f w.1 w.2.1).val + guardBorrow T X J (c:=c) v =
        Y.val + p * nextCarry f T X J Y (c:=c) v := by
    have hfin := ((sol_iff f T X J Y hc _ _).1 hs).2.2.2
    have hmat := (modEq_digit _ _ _ (@borrow_le_one J.val v.2.2.val _)).mp
      ((modEq_fin_iff (f v.1 v.2.1) (f w.1 w.2.1) Y _).mpr hfin)
    rw [hmat]; apply mate_sum
  have hbor := guardBorrow_eq_of_keys f hue T X J Y hc h h' hl hr
  have ha := eqn a b h
  have ha' := eqn a' b' h'
  rw [← hbor] at ha'
  exact same_carry_of_bins (NeZero.pos p) (keyBin _ _ hl) (keyBin _ _ hr) ha ha'

private lemma cons_eq {a b t c n U V M m e o : ℕ} (hd : a+b+c=t+n*e)
    (hh : U+V+e=M+m*o) : (a+n*U)+(b+n*V)+c = (t+n*M) + (n*m)*o := by
  calc (a+n*U)+(b+n*V)+c = (a+b+c)+n*(U+V) := by ring
       _ = t+n*(U+V+e) := by rw [hd]; ring
       _ = _ := by rw [hh]; ring

include hc in
theorem sol_sum {a b : Point K p H} (hs : sol f T X J Y c a b) :
    (chartEmb f a).val + (chartEmb f b).val + c =
      pack T X J Y + (K*(p*(H*p))) * nextCarry f T X J Y (c:=c) a := by
  rcases (sol_iff f T X J Y hc _ _).1 hs with ⟨ht,hx,hg,hy⟩
  obtain ht' := mate_sum T a.1 hc
  obtain hx' := mate_sum X a.2.1 (@borrow_le_one T.val a.1.val c)
  obtain hg' := mate_sum J a.2.2 (@borrow_le_one X.val a.2.1.val _)
  rw [← ht] at ht'; rw [← hx] at hx'; rw [← hg] at hg'
  have hmat := (modEq_digit _ _ _ (@borrow_le_one J.val a.2.2.val _)).mp
    ((modEq_fin_iff (f a.1 a.2.1) (f b.1 b.2.1) Y _).mpr hy)
  obtain hy' := mate_sum Y (f a.1 a.2.1) (@borrow_le_one J.val a.2.2.val _)
  rw [← hmat] at hy'
  exact cons_eq ht' (cons_eq hx' (cons_eq hg' hy'))

include hc in
/-- At a fixed target and with fixed endpoint keys the multiplicity is at
most the maximal unweighted field slice size (two for parabolas). -/
theorem key_fiber_le (S : Finset (Point K p H × Point K p H))
    (hs : ∀ e ∈ S, sol f T X J Y c e.1 e.2)
    (hkeys : ∀ e ∈ S, ∀ e' ∈ S, slotKey f hue e.1 = slotKey f hue e'.1 ∧
      slotKey f hue e.2 = slotKey f hue e'.2) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t u X' Y', sliceRep f t u X' Y' ≤ B) : (S.card : ℝ) ≤ B := by
  classical
  by_cases hn : S.Nonempty
  · rcases hn with ⟨⟨a,b⟩,hmem⟩
    let U := abscissaTgt T X (c:=c) a
    let V := ordinateTgt T X J Y (c:=c) a
    let Z := univ.filter (fun x : Fin p => f a.1 x + f b.1 (U-x) = V)
    have keyTag (v w : Point K p H) (h : slotKey f hue v=slotKey f hue w) : v.1 = w.1 :=
      congrArg (fun k => k.1) h
    have keyGd (v w : Point K p H) (h : slotKey f hue v=slotKey f hue w) : v.2.2 = w.2.2 :=
      congrArg (fun k => k.2.1) h
    have hn : S.card ≤ Z.card := by
      apply card_le_card_of_injOn (fun e : Point K p H × Point K p H => e.1.2.1)
      · intro e he
        obtain ⟨hl,hr⟩ := hkeys _ he (a,b) hmem
        have hz := sol_root f T X J Y hc (hs e he)
        have hv := guardBorrow_eq_of_keys f hue T X J Y hc (hs e he) (hs (a,b) hmem) hl hr
        apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
        dsimp [root,abscissaTgt,ordinateTgt] at hz
        rw [keyTag _ _ hl,keyTag _ _ hr,hv] at hz
        exact hz
      · intro e he e' he' hh
        obtain ⟨hl,_⟩ := hkeys e he e' he'
        have he1 : e.1=e'.1 := Prod.ext (keyTag _ _ hl) (Prod.ext hh (keyGd _ _ hl))
        refine Prod.ext he1 ?_
        exact sol_partner_unique f T X J Y hc (he1 ▸ hs e he) (hs e' he')
    calc (S.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hn
         _ = _ := (sliceRep_card f a.1 b.1 U V).symm
         _ ≤ _ := hb ..
  · rw [not_nonempty_iff_eq_empty.mp hn]; simpa using hB

end Local
end Erdos66.Radix
