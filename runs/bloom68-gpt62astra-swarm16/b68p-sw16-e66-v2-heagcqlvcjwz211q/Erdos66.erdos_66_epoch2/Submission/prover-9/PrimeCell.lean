import Submission.Curve
import Submission.RootTag

/-! # Parity-tagged parabola cells in ordinary two-digit radix -/

namespace Erdos66.PrimeCell

open Finset

variable {p : ℕ} [Fact p.Prime] {C : Type*}

/-- A single digit block's data, once a context has been fixed. -/
structure Data (p : ℕ) (C : Type*) where
  a : ZMod p
  dx : ZMod p
  dy : ZMod p
  hue : C
  px : Fin 2
  py : Fin 2

/-- Translate the two coordinates on the field torus, then encode their
canonical residues as an integer. -/
def code (D : Data p C) (x : ZMod p) : ℕ :=
    (x+D.dx).val + p * (x^2 / D.a+D.dy).val

lemma code_low (D : Data p C) (x : ZMod p) : code D x % p = (x+D.dx).val := by
  simp [code, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)]

lemma code_high (D : Data p C) (x : ZMod p) : code D x / p = (x^2/D.a+D.dy).val := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  simp [code, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (ZMod.val_lt _)]

lemma code_lt (D : Data p C) (x : ZMod p) : code D x < p^2 := by
  calc
    _ < p + p * (x^2/D.a+D.dy).val := Nat.add_lt_add_right (ZMod.val_lt _) _
    _ = p * ((x^2/D.a+D.dy).val + 1) := by ring
    _ ≤ p^2 := by rw [pow_two p]; exact Nat.mul_le_mul_left p (ZMod.val_lt (x^2/D.a+D.dy))

/-- Recover the unshifted field abscissa from an encoded ordinary digit. -/
def recover (D : Data p C) (t : ℕ) : ZMod p := ↑(t%p) - D.dx

lemma recover_code (D : Data p C) (x : ZMod p) : recover D (code D x) = x := by
  simp [recover,code_low]

/-- Membership filters: color of the normalized abscissa and the two actual
post-translation digit parities. -/
def Ok (H : ZMod p → C) (D : Data p C) (x : ZMod p) : Prop :=
  H (x/D.a) = D.hue ∧ (x+D.dx).val%2 = D.px ∧ (x^2/D.a+D.dy).val%2 = D.py

noncomputable def cell (H : ZMod p → C) (D : Data p C) : Finset ℕ := by
  classical
  exact (univ.filter (Ok H D)).image (code D)

lemma mem_cell {H : ZMod p → C} {D : Data p C} {t : ℕ} :
    t ∈ cell H D ↔ code D (recover D t)=t ∧ Ok H D (recover D t) := by
  classical
  constructor
  · rintro ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    simpa [recover_code] using And.intro (rfl : code D x = code D x) (mem_filter.mp hx).2
  · rintro ⟨ht,hx⟩
    exact mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _,hx⟩, ht⟩

def carry (x y : Fin 2) (c n : ℕ) : ℕ := (x.val + y.val + c + n)%2

private lemma computed_carry {p a b c n q : ℕ} (hp : p%2=1) (hq : q<2)
    (e : a+b+c=n+p*q) : (a%2+b%2+c+n)%2=q := by
  have hmul : (p*q)%2=q := by rw [Nat.mul_mod,hp,Nat.mod_eq_of_lt hq,one_mul,Nat.mod_eq_of_lt hq]
  omega

private lemma split_sum {p x y z w u v c e : ℕ} (hp : 0<p) (hx : x<p) (hz : z<p)
    (hu : u<p) (hc : c<2) (heq : (x+p*y)+(z+p*w)+c=(u+p*v)+p^2*e) :
    ∃ q < 2, x+z+c=u+p*q ∧ y+w+q=v+p*e := by
  let q := (x+z+c)/p
  have hsmall : x+z+c<p*2 := by omega
  have hsum : x+z+c + p*(y+w) = u+p*(v+p*e) := by linear_combination heq
  have hmod := congrArg (·%p) hsum
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu] at hmod
  have hl : x+z+c=u+p*q := by rw [←hmod, Nat.mod_add_div]
  refine ⟨q, Nat.div_lt_of_lt_mul hsmall, hl, Nat.eq_of_mul_eq_mul_left hp ?_⟩
  linear_combination (norm := ring_nf) hsum - hl

/-- The unshifted field target `(u,v)`. Incoming and outgoing low-digit carries
are subtracted in field arithmetic. -/
def U (D E : Data p C) (n c : ℕ) : ZMod p := ↑(n%p) - c -D.dx-E.dx

def V (D E : Data p C) (n c : ℕ) : ZMod p :=
    ↑(n/p) - (carry D.px E.px c (n%p)) - D.dy - E.dy

/-- The possible outgoing carry, determined by parities and the target. -/
def nextCarry (D E : Data p C) (n c : ℕ) : ℕ :=
  carry D.py E.py (carry D.px E.px c (n%p)) (n/p)

/-- Sum-pair filter, identical to `Carry.kernel_eq_card`'s right side. -/
noncomputable def pairs (H : ZMod p → C) (D E : Data p C) (n : ℕ) (c e : Fin 2) :=
    ((cell H D ×ˢ cell H E).filter (fun ij ↦ ij.1+ij.2+(c:ℕ)=n+p^2*(e:ℕ)))

/-- Every integer solution contributes a root of the single field equation
fixed by the parities. -/
theorem root_of_pair {H : ZMod p → C} {D E : Data p C} {n : ℕ} {c e : Fin 2}
    (hp : p%2=1) {ij : ℕ × ℕ} (h : ij ∈ pairs H D E n c e) :
    let x := recover D ij.1
    let y := recover E ij.2
    x+y = U D E n c ∧ x^2/D.a + y^2/E.a = V D E n c ∧ e.val = nextCarry D E n c := by
  obtain ⟨hij,heq⟩ := mem_filter.mp h
  obtain ⟨hD,hE⟩ := mem_product.mp hij
  obtain ⟨hi, hx⟩ := mem_cell.mp hD
  obtain ⟨hj, hy⟩ := mem_cell.mp hE
  let x := recover D ij.1
  let y := recover E ij.2
  have heq' : code D x + code E y + c.val = n+p^2*e.val := by rw [hi,hj]; exact heq
  rw [←Nat.mod_add_div n p] at heq'
  have hpos : 0<p := (Fact.out : Nat.Prime p).pos
  obtain ⟨q,hq,h₁,h₂⟩ := split_sum hpos (ZMod.val_lt _) (ZMod.val_lt _)
      (Nat.mod_lt n hpos) c.isLt heq'
  rcases hx with ⟨_,hxp,hxq⟩
  rcases hy with ⟨_,hyp,hyq⟩
  have hin := computed_carry hp hq h₁
  have hout := computed_carry hp e.isLt h₂
  change ((x+D.dx).val%2+ (y+E.dx).val%2+_+_)%2 = q at hin
  change ((x^2/D.a+D.dy).val%2 + (y^2/E.a+E.dy).val%2+_+_)%2=e.val at hout
  rw [hxp,hyp] at hin
  rw [hxq,hyq,←hin] at hout
  change carry D.px E.px c.val (n%p) = q at hin
  change _ ∧ _ ∧ e.val = nextCarry D E n c.val
  refine ⟨?_,?_,hout.symm⟩
  · have he := congrArg (Nat.cast : ℕ → ZMod p) h₁
    push_cast at he
    simp only [ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero] at he
    change x+y=U D E n _
    unfold U
    linear_combination he
  · have he := congrArg (Nat.cast : ℕ → ZMod p) h₂
    push_cast at he
    simp only [ZMod.natCast_zmod_val, ZMod.natCast_self,zero_mul,add_zero] at he
    change x^2/D.a+y^2/E.a=V D E n _
    unfold V
    rw [hin]
    linear_combination he

/-- The abscissa uniquely identifies the first operand and hence its partner. -/
lemma inj_pairs {H : ZMod p → C} {D E : Data p C} (n : ℕ) (c e : Fin 2) :
    Set.InjOn (fun ij : ℕ × ℕ ↦ recover D ij.1) (pairs H D E n c e) := by
  rintro ⟨i,j⟩ h ⟨i',j'⟩ h' he
  rcases mem_filter.mp h with ⟨hij,h⟩
  rcases mem_filter.mp h' with ⟨hi'j',h'⟩
  obtain ⟨hi,_⟩ := mem_cell.mp (mem_product.mp hij).1
  obtain ⟨hi',_⟩ := mem_cell.mp (mem_product.mp hi'j').1
  dsimp only at h h' hi hi' he
  have e₁ := hi.symm.trans ((congrArg (code D) he).trans hi')
  exact Prod.ext e₁ (by omega)

/-- The graph restriction to a single first bucket bounds the local count. -/
theorem card_le_tagged [DecidableEq C] {H : ZMod p → C} {D E : Data p C} (hp : p%2=1)
    (n : ℕ) (c e : Fin 2) :
    (pairs H D E n c e).card ≤ (univ.filter (fun x : ZMod p ↦
        x^2/D.a + (U D E n c - x)^2/E.a = V D E n c ∧ H (x/D.a) = D.hue)).card := by
  classical
  apply card_le_card_of_injOn (fun ij ↦ recover D ij.1) _ (inj_pairs n c e)
  intro ij hij
  obtain ⟨hu,hv,_⟩ := root_of_pair hp hij
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  dsimp only
  rw [←hu,add_sub_cancel_left]
  exact ⟨hv,(mem_cell.mp (mem_product.mp (mem_filter.mp hij).1).1).2.1⟩

theorem pairs_collision {H : ZMod p → C} {D E : Data p C} (hp : p%2=1)
    (ha : D.a ≠ 0) (n : ℕ) (c e : Fin 2) (h : 1 < (pairs H D E n c e).card) :
    RootTag.Collision H D.a E.a (U D E n c) (V D E n c) := by
  classical
  exact RootTag.collision_of_many D.hue ha _ (fun _ hx ↦ hx) (h.trans_le (card_le_tagged hp n c e))

theorem card_le_two {H : ZMod p → C} {D E : Data p C} (hp : p%2=1)
    (ha : D.a ≠ 0) (hb : E.a ≠ 0) (hs : D.a+E.a ≠ 0) (n : ℕ) (c e : Fin 2) :
    (pairs H D E n c e).card ≤ 2 := by
  classical
  have hle := card_le_tagged (D:=D) (E:=E) (H:=H) hp n c e
  apply hle.trans
  apply le_trans (b := Aux.curveCount D.a E.a (U D E n c) (V D E n c))
  · exact card_le_card (fun x hx ↦ mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩)
  · have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hcnt := Aux.curveCount_eq hc ha hb hs (U D E n c) (V D E n c)
    set z := (D.a + E.a) * V D E n (c:ℕ) - U D E n (c:ℕ)^2
    by_cases hz : z = 0
    · rw [hz, MulChar.map_zero, mul_zero] at hcnt
      omega
    · change _ = 1 + _ * quadraticChar _ z at hcnt
      rcases quadraticChar_dichotomy ha with h|h <;> rw [h] at hcnt
        <;> rcases quadraticChar_dichotomy hb with h|h <;> rw [h] at hcnt
        <;> rcases quadraticChar_dichotomy hz with h|h <;> rw [h] at hcnt <;> omega

theorem pairs_empty_of_wrong_out {H : ZMod p → C} {D E : Data p C} (hp : p%2=1)
    (n : ℕ) (c e : Fin 2) (h : (e:ℕ) ≠ nextCarry D E n c) : pairs H D E n c e = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ij hij
  exact h (root_of_pair hp hij).2.2

theorem row_le_two {H : ZMod p → C} {D E : Data p C} (hp : p%2=1)
    (ha : D.a ≠ 0) (hb : E.a ≠ 0) (hs : D.a+E.a ≠ 0) (n : ℕ) (c : Fin 2) :
    ∑ e : Fin 2, (pairs H D E n c e).card ≤ 2 := by
  let out : Fin 2 := ⟨nextCarry D E n c,Nat.mod_lt _ (by decide)⟩
  rw [sum_eq_single out]
  · exact card_le_two hp ha hb hs n c out
  · intro b _ hne
    rw [pairs_empty_of_wrong_out hp n c b (fun he ↦ hne (Fin.ext he)), card_empty]
  · simp

end Erdos66.PrimeCell
