import Submission.OrderRoundMatch

/-! ## The finite group of rounded length-two words -/

namespace Cap713.OrderRound
open Equiv Finset
open scoped Classical
noncomputable section

variable {w : ℕ} {D : RoundData w}

/-- Two permutations are within `n` units of the rounding tolerance. -/
def Near (n : ℕ) (a b : P w) : Prop := d a b ≤ n*w

protected theorem Near.symm {n : ℕ} {a b : P w} (h : Near n a b) : Near n b a := by
  simpa only [Near, d_sym b a] using h

protected theorem Near.trans {n m : ℕ} {a b c : P w} (h : Near n a b) (k : Near m b c) :
    Near (n+m) a c := by
  simpa only [Near, add_mul] using (d_tri a b c).trans (add_le_add h k)

protected theorem Near.mul {n m : ℕ} {a b c e : P w} (h : Near n a c) (k : Near m b e) :
    Near (n+m) (a*b) (c*e) := by
  simpa only [Near, add_mul] using (d_mul a b c e).trans (add_le_add h k)

protected theorem Near.left {n : ℕ} {a b : P w} (h : Near n a b) (c : P w) :
    Near n (c*a) (c*b) := by simpa only [Near, d_left] using h

protected theorem Near.right {n : ℕ} {a b : P w} (h : Near n a b) (c : P w) :
    Near n (a*c) (b*c) := by simpa only [Near, d_right] using h

/-- The gap on pairs ensures that the small-distance relation is transitive. -/
def wordSetoid (hw : 0 < w) (D : RoundData w) : Setoid (Pair D) where
  r a b := Near 4 (val a) (val b)
  iseqv := {
    refl := fun a => by simp [Near, d_self]
    symm := fun h => h.symm
    trans := fun {a _ c} h k => pair_gap hw a c
      (le_trans (h.trans k) (Nat.mul_le_mul_right w (by decide : 4+4 ≤ 500))) }

/-- Classes are represented by pairs in `B × B`, evaluating to `a*b⁻¹`. -/
def K (hw : 0 < w) (D : RoundData w) := Quotient (wordSetoid hw D)

variable {hw : 0 < w}

instance (hw : 0 < w) (D : RoundData w) : Fintype (K hw D) :=
  Fintype.ofFinite (Quotient (wordSetoid hw D))

/-- Class of a given length-two word. -/
def cls (hw : 0 < w) (a : Pair D) : K hw D := Quotient.mk (wordSetoid hw D) a

/-- An actual ambient permutation representing a class. -/
def rep (x : K hw D) : P w := val (Quotient.out (s := wordSetoid hw D) x)

theorem rep_cls (hw : 0 < w) (a : Pair D) : Near 4 (rep (cls hw a)) (val a) :=
  Quotient.mk_out (s := wordSetoid hw D) a

theorem eq_of_near {x y : K hw D} {n : ℕ} (hn : n ≤ 500) (h : Near n (rep x) (rep y)) :
    x = y :=
  (@Quotient.out_equiv_out _ (wordSetoid hw D) x y).mp
    (pair_gap hw _ _ (le_trans h (Nat.mul_le_mul_right w hn)))

theorem matches_rep (x : K hw D) : Matches D 2 (rep x) :=
  matches_pair hw (Quotient.out (s := wordSetoid hw D) x)

theorem exists_near_class (hw : 0 < w) {n : ℕ} (hn : n ≤ 4) {g : P w}
    (hg : Matches D n g) : ∃ x : K hw D, Near (4+n) (rep x) g := by
  obtain ⟨a, ha⟩ := exists_pair_near hw hn hg
  exact ⟨cls hw a, (rep_cls hw a).trans (Near.symm ha)⟩

theorem exists_prod (x y : K hw D) : ∃ z : K hw D, Near 8 (rep z) (rep x * rep y) :=
  exists_near_class hw (n := 4) (by decide) ((matches_rep x).mul (matches_rep y))

instance : Mul (K hw D) := ⟨fun x y => (exists_prod x y).choose⟩

theorem rep_mul (x y : K hw D) : Near 8 (rep (x*y)) (rep x * rep y) :=
  (exists_prod x y).choose_spec

theorem exists_one_rep (hw : 0 < w) (D : RoundData w) : ∃ x : K hw D, Near 4 (rep x) 1 := by
  have hb := D.big
  obtain ⟨b, hb⟩ := D.B.card_pos.mp (by omega)
  let a : ↥D.B := ⟨b, hb⟩
  exact ⟨cls hw (a,a), by simpa only [val, mul_inv_cancel] using rep_cls hw (a,a)⟩

instance : One (K hw D) := ⟨(exists_one_rep hw D).choose⟩

theorem rep_one : Near 4 (rep (1 : K hw D)) 1 := (exists_one_rep hw D).choose_spec

def reverseWord (x : K hw D) : Pair D := (Quotient.out (s := wordSetoid hw D) x).swap

instance : Inv (K hw D) := ⟨fun x => cls hw (reverseWord x)⟩

theorem rep_inv (x : K hw D) : Near 4 (rep x⁻¹) (rep x)⁻¹ := by
  change Near 4 (rep (cls hw (reverseWord x))) (rep x)⁻¹
  simpa only [rep, val, reverseWord, Prod.fst_swap, Prod.snd_swap, mul_inv_rev, inv_inv] using
    rep_cls hw (reverseWord x)

/-- Group laws are checked by measuring both bracketings against the same exact word. -/
instance : Group (K hw D) where
  mul_assoc x y z := by
    have hl := (rep_mul (x*y) z).trans ((rep_mul x y).right (rep z))
    have hr := (rep_mul x (y*z)).trans ((rep_mul y z).left (rep x))
    rw [mul_assoc (rep x)] at hl
    exact eq_of_near (by decide) (hl.trans hr.symm)
  one_mul x := by
    have h := (rep_mul 1 x).trans (rep_one.right (rep x))
    rw [one_mul] at h
    exact eq_of_near (by decide) h
  mul_one x := by
    have h := (rep_mul x 1).trans (rep_one.left (rep x))
    rw [mul_one] at h
    exact eq_of_near (by decide) h
  inv_mul_cancel x := by
    have h := (rep_mul x⁻¹ x).trans ((rep_inv x).right (rep x))
    rw [inv_mul_cancel] at h
    exact eq_of_near (by decide) (h.trans rep_one.symm)

/-- Each generator rounds to a class with representative within `5` tolerances. -/
def ofB (hw : 0 < w) (b : ↥D.B) : K hw D :=
  (exists_near_class hw (by decide : 1 ≤ 4) (matches_B hw b.property)).choose

theorem rep_ofB (hw : 0 < w) (b : ↥D.B) : Near 5 (rep (ofB hw b)) b.val :=
  (exists_near_class hw (by decide : 1 ≤ 4) (matches_B hw b.property)).choose_spec

theorem ofB_injective (hw : 0 < w) (D : RoundData w) : Function.Injective (ofB hw (D := D)) := by
  intro b c h
  apply Subtype.ext
  by_contra hne
  have hs := scaled_sep D (D.sub b.property) (D.sub c.property) hne
  have hb := (rep_ofB hw b).symm
  rw [h] at hb
  have hc : d b.val c.val ≤ (5+5)*w := hb.trans (rep_ofB hw c)
  omega

theorem ofB_sq (hw : 0 < w) (b : ↥D.B) : ofB hw b * ofB hw b = 1 := by
  have h := rep_ofB hw b
  have hb : Near 1 (b.val*b.val) 1 := by simpa only [Near, one_mul, d] using D.invtest b b.property
  exact eq_of_near (by decide) ((((rep_mul _ _).trans (h.mul h)).trans hb).trans rep_one.symm)

/-- The images of `B` give distinct self-inverse elements. -/
theorem card_B_le_invol (hw : 0 < w) (D : RoundData w) :
    D.B.card ≤ cnt (fun x : K hw D => x⁻¹ = x) := by
  let f (b : ↥D.B) : {x : K hw D // x⁻¹ = x} := ⟨ofB hw b, inv_eq_of_mul_eq_one_right (ofB_sq hw b)⟩
  have hi : Function.Injective f := fun _ _ h => ofB_injective hw D (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe, Fintype.card_subtype] at h
  exact le_trans h (card_le_card (filter_subset_filter _ (by rfl)))


theorem sum_cnt_comm {α β : Type*} [Fintype α] [Fintype β] (p : α → β → Prop) :
    ∑ a, cnt (p a) = ∑ b, cnt (fun a => p a b) := by
  simp only [cnt, card_filter]
  exact sum_comm

/-- Count good class-input incidences in two ways. For a fixed input, two
classes with the same good output would have representatives within `4` and
hence would already be equal. -/
theorem card_K_upper (hw : 0 < w) (D : RoundData w) :
    997 * Fintype.card (K hw D) ≤ 1000 * w := by
  choose σ hσ using (fun x : K hw D => matches_rep x)
  let good (x : K hw D) (s : ↥D.S) := ¬2*w < d (rep x * s.val) (σ x s).val
  have hg (x : K hw D) : 997*w ≤ 1000 * cnt (good x) := by
    have ht := cnt_add_not (fun s : ↥D.S => 2*w < d (rep x * s.val) (σ x s).val)
    change _ + cnt (good x) = _ at ht
    rw [Fintype.card_coe] at ht
    have := hσ x
    have := card_S_big D
    omega
  have hf (s : ↥D.S) : cnt (fun x => good x s) ≤ D.S.card := by
    rw [← Fintype.card_coe D.S, ← card_univ]
    unfold cnt
    refine card_le_card_of_injOn (fun x => σ x s) (fun _ _ => mem_univ _) ?_
    intro x hx y hy e
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx hy
    change σ x s = σ y s at e
    have ha : Near 2 (rep x * s.val) (σ x s).val := le_of_not_gt hx
    have hb : Near 2 (rep y * s.val) (σ y s).val := le_of_not_gt hy
    rw [e] at ha
    apply eq_of_near (n := 2+2) (by decide)
    simpa only [Near, d_right] using ha.trans hb.symm
  have hsum : (∑ x, cnt (good x)) ≤ w*w := calc
    _ = ∑ s : ↥D.S, cnt (fun x => good x s) := sum_cnt_comm good
    _ ≤ ∑ _s : ↥D.S, D.S.card := sum_le_sum (fun s _ => hf s)
    _ = D.S.card * D.S.card := by simp
    _ ≤ w*w := Nat.mul_le_mul D.small D.small
  have haux : Fintype.card (K hw D) * (997*w) ≤ 1000*(w*w) := calc
    _ = ∑ _x : K hw D, 997*w := by simp
    _ ≤ ∑ x, 1000 * cnt (good x) := sum_le_sum (fun x _ => hg x)
    _ = 1000 * ∑ x, cnt (good x) := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hsum
  exact Nat.le_of_mul_le_mul_left (c := w)
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using haux) hw

end
end Cap713.OrderRound
