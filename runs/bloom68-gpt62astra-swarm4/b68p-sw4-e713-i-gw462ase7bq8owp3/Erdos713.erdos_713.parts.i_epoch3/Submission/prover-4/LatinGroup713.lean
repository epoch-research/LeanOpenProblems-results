import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Rounding short signed words in almost-Boolean permutations

The distance `D` is the **number** of disagreements (as a real), not the fraction.
Accordingly `Gap p a` uses cutoffs `a` and `Fintype.card X - a`. `W p L` is the
ball of signed words of length at most `L`, including the empty word.

## Interfaces

* `mem_W_iff_exists_list` describes the word balls without identity padding.
* `g : Gap p a` packages `3*a < card X` and the dichotomy on `W p 5`.
  `g.Classes L` is the quotient of the radius-`L` ball by `D ≤ a` (`L ≤ 5`).
* Given `hs : RowsSeparated p a` and `hf : card (g.Classes 5) < 2 * card R`,
  set `s := g.shortening hs hf`. Then `s.Carrier` is `g.Classes 2`, equipped
  with `Fintype` and `Group` instances. `s.mul_eq_ofWord_iff` specifies its multiplication.
  `s.closure_rows`, `s.isMulCommutative`, and `s.sq_eq_one` describe the generators and relators.
* With `D (p i ^ 2) 1 ≤ a` and `D (p i * p j) (p j * p i) ≤ a` for all rows,
  `g.exists_card_eq_two_pow` gives `card (g.Classes 2) = 2^k` and
  `card R ≤ 2^k ≤ card (g.Classes 5)`. `exists_pow_two_of_card_bound` instead
  takes `card (g.Classes 5) ≤ N < 2 * card R`; `exists_pow_two_of_packing` takes
  a bound directly on separated finsets. `g.class_count_of_packing` transfers arbitrary
  cardinality estimates, including real-valued ones, from such finsets.

All cardinalities above are `Fintype.card`. No Latin-square definitions are imported.
The input may contain a designated identity row, but that is not necessary here:
the empty word supplies the group identity, and `s.row_eq_one_of_eq_one` applies to such a row.

The argument never asks for a gap on `W p 6`. In particular, in the proof of
associativity the unrounded triple product is only a midpoint for the triangle
inequality, not an element to which we apply the gap.
-/

namespace Erdos713.LatinGroup

open Finset
open scoped Classical Pointwise

noncomputable section

section Words

variable {R P : Type*} [Fintype R] [Group P] (p : R → P)

/-- The signed alphabet with identity padding. -/
def letters : Finset P := insert 1 ((univ.image p) ∪ (univ.image fun i => (p i)⁻¹))

theorem mem_letters {x : P} : x ∈ letters p ↔
    x = 1 ∨ (∃ i, p i = x) ∨ ∃ i, (p i)⁻¹ = x := by simp [letters]

/-- Pointwise finset power. Padding with `1` makes this the ball of radius `L`,
not just the sphere of radius `L`. -/
def W (L : ℕ) : Finset P := (letters p) ^ L

abbrev Word (L : ℕ) := ↥(W p L)

@[simp] theorem W_one : W p 1 = letters p := pow_one _

@[simp] theorem one_mem_W (L : ℕ) : (1 : P) ∈ W p L :=
  one_mem_pow ((mem_letters p).2 (Or.inl rfl))

theorem W_mono {I J : ℕ} (h : I ≤ J) : W p I ⊆ W p J :=
  pow_subset_pow_right ((mem_letters p).2 (Or.inl rfl)) h

theorem row_mem_W (i : R) {L : ℕ} (hL : 1 ≤ L) : p i ∈ W p L :=
  W_mono p hL (by rw [W_one]; exact (mem_letters p).2 (.inr (.inl ⟨i, rfl⟩)))

theorem W_add (I J : ℕ) : W p (I + J) = W p I * W p J := pow_add _ _ _

theorem mem_W_add {I J : ℕ} {z : P} : z ∈ W p (I + J) ↔
    ∃ u ∈ W p I, ∃ v ∈ W p J, u * v = z := by rw [W_add]; exact mem_mul

theorem mul_mem_W {I J : ℕ} {u v : P} (hu : u ∈ W p I) (hv : v ∈ W p J) :
    u * v ∈ W p (I + J) := W_add p I J ▸ mul_mem_mul hu hv

theorem inv_mem_W {L : ℕ} {u : P} (hu : u ∈ W p L) : u⁻¹ ∈ W p L := by
  induction L generalizing u with
  | zero => simpa [W] using hu
  | succ L ih =>
    rw [W_add p L 1] at hu
    obtain ⟨v, hv, z, hz, rfl⟩ := mem_mul.1 hu
    have hz' : z⁻¹ ∈ W p 1 := by
      rw [W_one, mem_letters] at hz ⊢
      rcases hz with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp
      · exact .inr (.inr ⟨i, rfl⟩)
      · exact .inr (.inl ⟨i, (inv_inv _).symm⟩)
    simpa [Nat.add_comm] using mul_mem_W p hz' (ih hv)

/-- Decode a signed row, with `true` denoting its inverse. -/
def signedLetter (c : R × Bool) : P := if c.2 then (p c.1)⁻¹ else p c.1

theorem signedLetter_mem (c : R × Bool) : signedLetter p c ∈ W p 1 := by
  rcases c with ⟨i, _ | _⟩
  · exact row_mem_W p i le_rfl
  · exact inv_mem_W p (row_mem_W p i le_rfl)

theorem list_prod_mem_W (l : List (R × Bool)) : (l.map (signedLetter p)).prod ∈ W p l.length := by
  induction l with
  | nil => exact one_mem_W p 0
  | cons c l ih => simpa [Nat.add_comm] using mul_mem_W p (signedLetter_mem p c) ih

/-- Intrinsic word-ball characterization: no padding or assumption that a row is `1`. -/
theorem mem_W_iff_exists_list {L : ℕ} {x : P} : x ∈ W p L ↔
    ∃ l : List (R × Bool), l.length ≤ L ∧ (l.map (signedLetter p)).prod = x := by
  refine ⟨?_, fun ⟨l, hl, he⟩ => he ▸ W_mono p hl (list_prod_mem_W p l)⟩
  induction L generalizing x with
  | zero => intro hx; exact ⟨[], by simp, by simpa [W, eq_comm] using hx⟩
  | succ L ih =>
    intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := (mem_W_add p (I := L) (J := 1)).1 hx
    obtain ⟨l, hl, rfl⟩ := ih hu
    rcases (mem_letters p).1 ((W_one p).le hv) with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨l, hl.trans (Nat.le_succ _), (mul_one _).symm⟩
    · exact ⟨l ++ [(i, false)], by simpa using hl, by simp [signedLetter]⟩
    · exact ⟨l ++ [(i, true)], by simpa using hl, by simp [signedLetter]⟩

namespace Word

variable {p} {I J : ℕ}

/-- Enlarge a word's allowed length without changing its value. -/
def weaken (u : Word p I) (h : I ≤ J) : Word p J := ⟨u.1, W_mono p h u.2⟩

theorem mem_five (u : Word p I) (h : I ≤ 5 := by decide) : u.1 ∈ W p 5 := W_mono p h u.2

def mul (u : Word p I) (v : Word p J) : Word p (I + J) :=
  ⟨u.1 * v.1, mul_mem_W p u.2 v.2⟩

def inv (u : Word p I) : Word p I := ⟨u.1⁻¹, inv_mem_W p u.2⟩

def one (p : R → P) (L : ℕ) : Word p L := ⟨1, one_mem_W p L⟩

def row (p : R → P) (i : R) : Word p 1 := ⟨p i, row_mem_W p i le_rfl⟩

end Word
end Words

section Distance

variable {X : Type*} [Fintype X]

/-- Unnormalized bi-invariant Hamming distance. -/
def D (u v : Equiv.Perm X) : ℝ := hammingDist (β := fun _ : X => X) u v

@[simp] theorem D_self (u : Equiv.Perm X) : D u u = 0 := by simp [D]

theorem D_comm (u v : Equiv.Perm X) : D u v = D v u := by
  unfold D; rw [hammingDist_comm]

theorem D_triangle (u v w : Equiv.Perm X) : D u w ≤ D u v + D v w := by
  unfold D
  exact_mod_cast hammingDist_triangle (β := fun _ : X => X) u v w

@[simp] theorem D_mul_left (s u v : Equiv.Perm X) : D (s * u) (s * v) = D u v := by
  unfold D
  exact_mod_cast hammingDist_comp (β := fun _ : X => X) (γ := fun _ : X => X)
    (fun _ => s) (x := u) (y := v) (fun _ => s.injective)

@[simp] theorem D_mul_right (u v s : Equiv.Perm X) : D (u * s) (v * s) = D u v := by
  unfold D
  apply congrArg Nat.cast
  unfold hammingDist
  apply Finset.card_equiv s
  intro x
  rw [mem_filter, mem_filter]
  simp [Equiv.Perm.mul_apply]

@[simp] theorem D_inv (u v : Equiv.Perm X) : D u⁻¹ v⁻¹ = D u v := calc
  _ = D (u * u⁻¹) (u * v⁻¹) := (D_mul_left ..).symm
  _ = D ((u * u⁻¹) * v) ((u * v⁻¹) * v) := (D_mul_right ..).symm
  _ = D u v := by simp [D_comm v u]

/-- Equivalent form of the row-square error, useful if estimates compare a row to its inverse. -/
theorem D_sq_one (u : Equiv.Perm X) : D (u ^ 2) 1 = D u u⁻¹ := by
  simpa only [pow_two, inv_mul_cancel] using D_mul_right u u⁻¹ u

/-- Interface to packing estimates formulated in terms of *agreements*. -/
theorem agreements_add_D (u v : Equiv.Perm X) :
    ((univ.filter fun x => u x = v x).card : ℝ) + D u v = Fintype.card X := by
  unfold D hammingDist
  exact_mod_cast card_filter_add_card_filter_not (s := univ) (fun x : X => u x = v x)

theorem D_mul_le (u v u' v' : Equiv.Perm X) :
    D (u * v) (u' * v') ≤ D u u' + D v v' := by
  simpa only [D_mul_left, D_mul_right] using D_triangle (u * v) (u' * v) (u' * v')

end Distance

variable {X R : Type*} [Fintype X] [Fintype R] {p : R → Equiv.Perm X} {a : ℝ}

/-- The only Hamming dichotomy needed: its two endpoints must be in the five-ball. -/
structure Gap (p : R → Equiv.Perm X) (a : ℝ) : Prop where
  small : 3 * a < Fintype.card X
  dichotomy : ∀ u ∈ W p 5, ∀ v ∈ W p 5,
    D u v ≤ a ∨ (Fintype.card X : ℝ) - a ≤ D u v

namespace Gap

variable (g : Gap p a)
include g

theorem nonneg : 0 ≤ a := by
  have h := g.dichotomy 1 (one_mem_W p 5) 1 (one_mem_W p 5)
  rw [D_self] at h
  rcases h with h | h
  · exact h
  · linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card X)]

/-- Collapse a two-error bound to a one-error bound. -/
theorem tighten {u v : Equiv.Perm X} (hu : u ∈ W p 5) (hv : v ∈ W p 5)
    (h : D u v ≤ a + a) : D u v ≤ a :=
  (g.dichotomy u hu v hv).resolve_right (by linarith [g.small])

/-- The midpoint `t` need not belong to the five-ball. -/
theorem chain {u t v : Equiv.Perm X} (hu : u ∈ W p 5) (hv : v ∈ W p 5)
    (hut : D u t ≤ a) (htv : D t v ≤ a) : D u v ≤ a :=
  g.tighten hu hv ((D_triangle _ _ _).trans (add_le_add hut htv))

/-- Nearness on any ball of radius at most five is an equivalence relation. -/
def wordSetoid (L : ℕ) (hL : L ≤ 5) : Setoid (Word p L) where
  r u v := D u.1 v.1 ≤ a
  iseqv := {
    refl := fun u => by simpa only [D_self] using g.nonneg
    symm := fun {u v} huv => by rwa [D_comm]
    trans := fun {u _ v} => g.chain (W_mono p hL u.2) (W_mono p hL v.2) }

/-- `W p L / (D ≤ a)`, with its finite cardinality available as `Fintype.card`. -/
def Classes (L : ℕ) (hL : L ≤ 5 := by decide) := Quotient (g.wordSetoid L hL)

instance (L : ℕ) (hL : L ≤ 5) : Fintype (g.Classes L hL) :=
  inferInstanceAs (Fintype (Quotient (g.wordSetoid L hL)))

def proj {L : ℕ} (u : Word p L) (hL : L ≤ 5 := by decide) : g.Classes L hL :=
  Quotient.mk _ u

theorem proj_eq {L : ℕ} {u v : Word p L} {hL : L ≤ 5} :
    g.proj u hL = g.proj v hL ↔ D u.1 v.1 ≤ a := Quotient.eq

/-- The inclusions of balls induce embeddings of the class spaces. -/
def embed {I J : ℕ} (h : I ≤ J) (hJ : J ≤ 5 := by decide) :
    g.Classes I (h.trans hJ) ↪ g.Classes J hJ where
  toFun := Quotient.map' (fun u => Word.weaken u h) fun _ _ h' => h'
  inj' := fun x y => Quotient.inductionOn₂ x y fun u v h' => Quotient.sound
    ((g.proj_eq (u := u.weaken h) (v := v.weaken h) (hL := hJ)).1 h')

/-- Label any short word by its class in the common five-ball. -/
def label {L : ℕ} (w : Word p L) (hL : L ≤ 5 := by decide) : g.Classes 5 :=
  g.proj (w.weaken hL)

theorem label_eq {I J : ℕ} (u : Word p I) (v : Word p J) (hI : I ≤ 5 := by decide)
    (hJ : J ≤ 5 := by decide) :
    g.label u hI = g.label v hJ ↔ D u.1 v.1 ≤ a := g.proj_eq

end Gap

/-- Strict separation of the good rows. -/
def RowsSeparated (p : R → Equiv.Perm X) (a : ℝ) : Prop :=
  ∀ i j, i ≠ j → a < D (p i) (p j)

/-- A separated family in the packing hypothesis is a finset of permutations, not a
family of formal strings: distinct permutations must have distance strictly above `a`. -/
def Separated (a : ℝ) (s : Finset (Equiv.Perm X)) : Prop :=
  (s : Set (Equiv.Perm X)).Pairwise fun u v => a < D u v

/-- In the five-ball, strict separation means few agreements, as in random-column packing. -/
theorem Gap.separated_iff_agreements (g : Gap p a) {s : Finset (Equiv.Perm X)} (hs : s ⊆ W p 5) :
    Separated a s ↔ (s : Set (Equiv.Perm X)).Pairwise
      fun u v => ((univ.filter fun x => u x = v x).card : ℝ) ≤ a := by
  constructor
  · intro h u hu v hv hne
    have hfar := (g.dichotomy u (hs hu) v (hs hv)).resolve_left (h hu hv hne).not_ge
    linarith [agreements_add_D u v]
  · intro h u hu v hv hne
    have hagr := h hu hv hne
    linarith [agreements_add_D u v, g.small, g.nonneg]

/-- Every five-ball class has a representative, and the representatives are separated.
Thus **any** finset packing estimate transfers to `Fintype.card (g.Classes 5)`. -/
theorem Gap.exists_representatives (g : Gap p a) :
    ∃ s ⊆ W p 5, Separated a s ∧ s.card = Fintype.card (g.Classes 5) := by
  let rep (q : g.Classes 5) : Word p 5 := Quotient.out q
  have he (q : g.Classes 5) : g.proj (rep q) = q := Quotient.out_eq _
  let f (q : g.Classes 5) := (rep q).1
  have hinj : Function.Injective f := fun q r h => by
    rw [← he q, ← he r]; exact congrArg (g.proj ·) (Subtype.ext h)
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨q, _, rfl⟩ := mem_image.1 hu
    exact (rep q).2
  · intro u hu v hv huv
    obtain ⟨q, _, rfl⟩ := mem_image.1 hu
    obtain ⟨r, _, rfl⟩ := mem_image.1 hv
    apply lt_of_not_ge
    intro h
    have heq : g.proj (rep q) = g.proj (rep r) := g.proj_eq.2 h
    rw [he q, he r] at heq
    exact huv (congrArg f heq)
  · exact (card_image_of_injective _ hinj).trans card_univ

/-- Apply a packing estimate to the number of classes. The predicate `P` can, for
example, bound the natural cardinality after coercion to `ℝ`. -/
theorem Gap.class_count_of_packing (g : Gap p a) {P : ℕ → Prop}
    (hpack : ∀ s ⊆ W p 5, Separated a s → P s.card) : P (Fintype.card (g.Classes 5)) := by
  obtain ⟨s, hs, hsep, he⟩ := g.exists_representatives
  exact he ▸ hpack s hs hsep

/-- Rounding data, before imposing *any* commutation or involution assumptions. -/
structure Shortening (p : R → Equiv.Perm X) (a : ℝ) : Prop extends Gap p a where
  short : ∀ w : Word p 4, ∃ v : Word p 2, D w.1 v.1 ≤ a

/-- Each of `wT` and `T` occupies `card R` classes. Since they cannot be disjoint,
right-cancelling a row shortens `w` to a positive letter times a negative letter. -/
theorem Gap.exists_row_fraction (g : Gap p a) (hsep : RowsSeparated p a)
    (hfull : Fintype.card (g.Classes 5) < 2 * Fintype.card R) (w : Word p 4) :
    ∃ i j, D w.1 (p j * (p i)⁻¹) ≤ a := by
  let r := Word.row p
  let f (i : R) := g.label (w.mul (r i))
  let t (i : R) := g.label (r i)
  have hf : Function.Injective f := fun i j h => by
    by_contra hne
    have h' : D (w.1 * p i) (w.1 * p j) ≤ a := (g.label_eq (w.mul (r i)) (w.mul (r j))).1 h
    exact (hsep i j hne).not_ge (by simpa using h')
  have ht : Function.Injective t := fun i j h => by
    by_contra hne
    exact (hsep i j hne).not_ge ((g.label_eq (r i) (r j)).1 h)
  have hit : ∃ i j, f i = t j := by
    by_contra! hmiss
    have hle := Fintype.card_le_of_injective (Sum.elim f t) (hf.sumElim ht hmiss)
    rw [Fintype.card_sum] at hle
    omega
  obtain ⟨i, j, hij⟩ := hit
  refine ⟨i, j, ?_⟩
  have h : D (w.1 * p i) (p j) ≤ a := (g.label_eq (w.mul (r i)) (r j)).1 hij
  simpa using
    (show D ((w.1 * p i) * (p i)⁻¹) (p j * (p i)⁻¹) ≤ a by rwa [D_mul_right])

/-- Construct the rounding data from a five-ball class count. -/
theorem Gap.shortening (g : Gap p a) (hsep : RowsSeparated p a)
    (hfull : Fintype.card (g.Classes 5) < 2 * Fintype.card R) : Shortening p a := by
  refine ⟨g, fun w => ?_⟩
  obtain ⟨i, j, h⟩ := g.exists_row_fraction hsep hfull w
  exact ⟨(Word.row p j).mul (Word.row p i).inv, h⟩

namespace Shortening

variable (s : Shortening p a)

/-- The actual quotient `W₂ / (D ≤ a)`. The `Shortening` parameter lets its
canonical (noncomputable) rounded group law be found by typeclass search. -/
def Carrier := s.toGap.Classes 2

instance : Fintype s.Carrier := inferInstanceAs (Fintype (s.toGap.Classes 2))

/-- Project a length-at-most-two word to the group. -/
def ofWord (u : Word p 2) : s.Carrier := s.toGap.proj u

theorem ofWord_eq_iff (u v : Word p 2) : s.ofWord u = s.ofWord v ↔ D u.1 v.1 ≤ a := s.toGap.proj_eq

/-- Inclusion of the two-ball classes into the five-ball classes. -/
def intoFive : s.Carrier ↪ s.toGap.Classes 5 := s.toGap.embed (by decide : 2 ≤ 5)

@[simp] theorem intoFive_ofWord (u : Word p 2) : s.intoFive (s.ofWord u) = s.toGap.label u := rfl

/-- A chosen representative. Its *class* does not depend on the choice. -/
def rep (w : Word p 4) : Word p 2 := (s.short w).choose

theorem rep_spec (w : Word p 4) : D w.1 (s.rep w).1 ≤ a := (s.short w).choose_spec

/-- Round a word in the four-ball to a class in the two-ball. -/
def round (w : Word p 4) : s.Carrier := s.ofWord (s.rep w)

@[simp] theorem intoFive_round (w : Word p 4) : s.intoFive (s.round w) = s.toGap.label w :=
  ((s.toGap.label_eq w (s.rep w)).2 (s.rep_spec w)).symm

theorem round_eq_round_iff (u v : Word p 4) : s.round u = s.round v ↔ D u.1 v.1 ≤ a := calc
  _ ↔ s.intoFive (s.round u) = s.intoFive (s.round v) := s.intoFive.injective.eq_iff.symm
  _ ↔ _ := by rw [s.intoFive_round, s.intoFive_round]; exact s.toGap.label_eq u v

theorem round_eq_ofWord_iff (u : Word p 4) (v : Word p 2) :
    s.round u = s.ofWord v ↔ D u.1 v.1 ≤ a := calc
  _ ↔ s.intoFive (s.round u) = s.intoFive (s.ofWord v) := s.intoFive.injective.eq_iff.symm
  _ ↔ _ := by rw [s.intoFive_round, s.intoFive_ofWord]; exact s.toGap.label_eq u v

private def mulOp (x y : s.Carrier) : s.Carrier :=
  Quotient.liftOn₂ x y (fun u v => s.round (u.mul v)) fun u v u' v' hu hv =>
    (s.round_eq_round_iff _ _).2 <| s.toGap.tighten (u.mul v).mem_five (u'.mul v').mem_five
      ((D_mul_le u.1 v.1 u'.1 v'.1).trans (add_le_add hu hv))

private def invOp : s.Carrier → s.Carrier := Quotient.map' Word.inv fun u v h => by
  change D u.1⁻¹ v.1⁻¹ ≤ a
  rwa [D_inv]

private theorem mulOp_assoc (x y z : s.Carrier) :
    s.mulOp (s.mulOp x y) z = s.mulOp x (s.mulOp y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro u v w
  change s.round ((s.rep (u.mul v)).mul w) = s.round (u.mul (s.rep (v.mul w)))
  apply (s.round_eq_round_iff _ _).2
  -- The endpoints have length ≤ 4. The midpoint may have length 6.
  apply s.toGap.chain ((s.rep (u.mul v)).mul w).mem_five (u.mul (s.rep (v.mul w))).mem_five
    (t := u.1 * v.1 * w.1)
  · change D ((s.rep (u.mul v)).1 * w.1) ((u.1 * v.1) * w.1) ≤ a
    rw [D_mul_right, D_comm]
    exact s.rep_spec (u.mul v)
  · change D ((u.1 * v.1) * w.1) (u.1 * (s.rep (v.mul w)).1) ≤ a
    rw [mul_assoc, D_mul_left]
    exact s.rep_spec (v.mul w)

/-- Multiplication rounds a product; inverse takes the class of the signed inverse.
The group axioms only depend on `Shortening`, not on the row relators. -/
instance instGroup : Group s.Carrier :=
  letI : Mul s.Carrier := ⟨s.mulOp⟩
  letI : One s.Carrier := ⟨s.ofWord (Word.one p 2)⟩
  letI : Inv s.Carrier := ⟨s.invOp⟩
  Group.ofLeftAxioms s.mulOp_assoc
    (fun x => Quotient.inductionOn x fun u => (s.round_eq_ofWord_iff ((Word.one p 2).mul u) u).2
      (by simpa [Word.one, Word.mul] using s.toGap.nonneg))
    (fun x => Quotient.inductionOn x fun u => (s.round_eq_ofWord_iff (u.inv.mul u) (Word.one p 2)).2
      (by simpa [Word.one, Word.mul, Word.inv] using s.toGap.nonneg))

theorem ofWord_mul_ofWord (u v : Word p 2) : s.ofWord u * s.ofWord v = s.round (u.mul v) := rfl

theorem ofWord_inv (u : Word p 2) : (s.ofWord u)⁻¹ = s.ofWord u.inv := rfl

theorem ofWord_one : s.ofWord (Word.one p 2) = 1 := rfl

/-- Product test with arbitrary two-ball representatives on both sides. -/
theorem mul_eq_ofWord_iff (u v w : Word p 2) :
    s.ofWord u * s.ofWord v = s.ofWord w ↔ D (u.1 * v.1) w.1 ≤ a := s.round_eq_ofWord_iff _ _

/-- Class of a (padded, signed) letter. -/
def letter (u : Word p 1) : s.Carrier := s.ofWord (u.weaken (by decide))

/-- The image of the original good rows in the rounded group. -/
def row (i : R) : s.Carrier := s.letter (Word.row p i)

theorem row_eq_one_of_eq_one {i : R} (hi : p i = 1) : s.row i = 1 :=
  congrArg s.ofWord (Subtype.ext hi)

theorem row_injective (hsep : RowsSeparated p a) : Function.Injective s.row := by
  intro i j h
  by_contra hne
  exact (hsep i j hne).not_ge ((s.ofWord_eq_iff ((Word.row p i).weaken (by decide))
    ((Word.row p j).weaken (by decide))).1 h)

theorem row_sq (hsq : ∀ i, D (p i ^ 2) 1 ≤ a) (i : R) : s.row i ^ 2 = 1 := by
  rw [pow_two]
  let u := (Word.row p i).weaken (by decide : 1 ≤ 2)
  apply (s.mul_eq_ofWord_iff u u (Word.one p 2)).2
  simpa only [u, Word.weaken, Word.row, Word.one, pow_two] using hsq i

theorem row_commute (hc : ∀ i j, D (p i * p j) (p j * p i) ≤ a) (i j : R) :
    Commute (s.row i) (s.row j) := by
  let r (i : R) := (Word.row p i).weaken (by decide : 1 ≤ 2)
  exact (s.round_eq_round_iff ((r i).mul (r j)) ((r j).mul (r i))).2 (hc i j)

/-- Multiplying two letters entails no rounding ambiguity. -/
theorem letter_mul (u v : Word p 1) : s.letter u * s.letter v = s.ofWord (u.mul v) :=
  (s.mul_eq_ofWord_iff (u.weaken (by decide)) (v.weaken (by decide)) (u.mul v)).2
    (by simpa only [Word.weaken, Word.mul, D_self] using s.toGap.nonneg)

theorem letter_cases (u : Word p 1) :
    s.letter u = 1 ∨ (∃ i, s.letter u = s.row i) ∨ ∃ i, s.letter u = (s.row i)⁻¹ := by
  have hu := (mem_letters p).1 ((W_one p).le u.2)
  rcases hu with h | ⟨i, h⟩ | ⟨i, h⟩
  · exact .inl (congrArg s.ofWord (Subtype.ext h))
  · exact .inr (.inl ⟨i, congrArg s.ofWord (Subtype.ext h.symm)⟩)
  · exact .inr (.inr ⟨i, congrArg s.ofWord (Subtype.ext h.symm)⟩)

theorem exists_letter_mul (x : s.Carrier) : ∃ u v : Word p 1, x = s.letter u * s.letter v := by
  refine Quotient.inductionOn x fun w => ?_
  obtain ⟨u, hu, v, hv, huv⟩ := (mem_W_add p (I := 1) (J := 1)).1 w.2
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, ?_⟩
  rw [s.letter_mul]
  exact congrArg s.ofWord (Subtype.ext huv.symm)

/-- The good row classes generate the entire group, even without the relators. -/
theorem closure_rows : Subgroup.closure (Set.range s.row) = ⊤ := by
  let H := Subgroup.closure (Set.range s.row)
  have hr (i : R) : s.row i ∈ H := Subgroup.subset_closure ⟨i, rfl⟩
  have hl (u : Word p 1) : s.letter u ∈ H := by
    rcases s.letter_cases u with h | ⟨i, h⟩ | ⟨i, h⟩ <;> rw [h]
    · exact H.one_mem
    · exact hr i
    · exact H.inv_mem (hr i)
  apply (Subgroup.eq_top_iff' _).2
  intro x
  obtain ⟨u, v, rfl⟩ := s.exists_letter_mul x
  exact H.mul_mem (hl u) (hl v)

/-- The row commutation bounds give a commutative rounded group. -/
theorem isMulCommutative (hc : ∀ i j, D (p i * p j) (p j * p i) ≤ a) :
    IsMulCommutative s.Carrier := by
  let H := Subgroup.closure (Set.range s.row)
  have : IsMulCommutative H := Subgroup.isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact s.row_commute hc i j)
  have hH (x : s.Carrier) : x ∈ H := (Subgroup.eq_top_iff' _).1 s.closure_rows x
  exact ⟨⟨fun x y => setLike_mul_comm (hH x) (hH y)⟩⟩

open scoped IsMulCommutative in
/-- The commutative-group structure with the same rounded multiplication. -/
abbrev commGroup (hc : ∀ i j, D (p i * p j) (p j * p i) ≤ a) : CommGroup s.Carrier :=
  letI := s.isMulCommutative hc
  inferInstance

/-- Both row relators together make the exponent divide two, including the trivial group. -/
theorem sq_eq_one (hsq : ∀ i, D (p i ^ 2) 1 ≤ a)
    (hc : ∀ i j, D (p i * p j) (p j * p i) ≤ a) (x : s.Carrier) : x ^ 2 = 1 := by
  have hx := (Subgroup.eq_top_iff' _).1 s.closure_rows x
  induction hx using Subgroup.closure_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact s.row_sq hsq i
  | one => simp
  | mul x y _ _ hx hy =>
    have hxy : Commute x y := (s.isMulCommutative hc).is_comm.comm _ _
    rw [hxy.mul_pow, hx, hy, one_mul]
  | inv x _ hx => rw [inv_pow, hx, inv_one]

/-- The row injection gives the lower bound; `intoFive` gives the upper bound. -/
theorem card_bounds (hsep : RowsSeparated p a) : Fintype.card R ≤ Fintype.card s.Carrier ∧
    Fintype.card s.Carrier ≤ Fintype.card (s.toGap.Classes 5) :=
  ⟨Fintype.card_le_of_injective _ (s.row_injective hsep),
    Fintype.card_le_of_injective _ s.intoFive.injective⟩

/-- A finite group in which every square is `1` is a 2-group. -/
theorem card_eq_two_pow (hsq : ∀ i, D (p i ^ 2) 1 ≤ a)
    (hc : ∀ i j, D (p i * p j) (p j * p i) ≤ a) :
    ∃ k : ℕ, Fintype.card s.Carrier = 2 ^ k := by
  have h : IsPGroup 2 s.Carrier := fun x =>
    ⟨1, by simpa only [pow_one] using s.sq_eq_one hsq hc x⟩
  simpa only [Nat.card_eq_fintype_card] using h.exists_card_eq

end Shortening

/-- Main class-count version. The power is the cardinality of the *specific*
quotient `W₂ / (D ≤ a)`, and is between the row count and the five-ball class count. -/
theorem Gap.exists_card_eq_two_pow (g : Gap p a) (hsep : RowsSeparated p a)
    (hfull : Fintype.card (g.Classes 5) < 2 * Fintype.card R)
    (hsq : ∀ i, D (p i ^ 2) 1 ≤ a) (hc : ∀ i j, D (p i * p j) (p j * p i) ≤ a) :
    ∃ k : ℕ, Fintype.card (g.Classes 2) = 2 ^ k ∧
      Fintype.card R ≤ 2 ^ k ∧ 2 ^ k ≤ Fintype.card (g.Classes 5) := by
  let s := g.shortening hsep hfull
  obtain ⟨k, hk⟩ := s.card_eq_two_pow hsq hc
  obtain ⟨hl, hu⟩ := s.card_bounds hsep
  exact ⟨k, hk, hl.trans hk.le, hk.ge.trans hu⟩

/-- Version with an external bound `N` on the number of five-ball classes. -/
theorem exists_pow_two_of_card_bound (g : Gap p a) (hsep : RowsSeparated p a) {N : ℕ}
    (hN : Fintype.card (g.Classes 5) ≤ N) (hfull : N < 2 * Fintype.card R)
    (hsq : ∀ i, D (p i ^ 2) 1 ≤ a) (hc : ∀ i j, D (p i * p j) (p j * p i) ≤ a) :
    ∃ k : ℕ, Fintype.card R ≤ 2 ^ k ∧ 2 ^ k ≤ N := by
  obtain ⟨k, _, hl, hu⟩ := g.exists_card_eq_two_pow hsep (hN.trans_lt hfull) hsq hc
  exact ⟨k, hl, hu.trans hN⟩

/-- Version taking a packing bound directly on separated finsets. `U` need not
itself be strictly below twice the number of rows. -/
theorem exists_pow_two_of_packing (g : Gap p a) (hsep : RowsSeparated p a) {U : ℕ}
    (hpack : ∀ s ⊆ W p 5, Separated a s → s.card < 2 * Fintype.card R ∧ s.card ≤ U)
    (hsq : ∀ i, D (p i ^ 2) 1 ≤ a) (hc : ∀ i j, D (p i * p j) (p j * p i) ≤ a) :
    ∃ k : ℕ, Fintype.card R ≤ 2 ^ k ∧ 2 ^ k ≤ U := by
  have hb := g.class_count_of_packing (P := fun n => n < 2 * Fintype.card R ∧ n ≤ U) hpack
  obtain ⟨k, _, hl, hu⟩ := g.exists_card_eq_two_pow hsep hb.1 hsq hc
  exact ⟨k, hl, hu.trans hb.2⟩

end
end Erdos713.LatinGroup
