import Submission.RouteDef

/-!
# Varying the first two primes

We pass to a subtree common to a whole rectangle of first primes `r,s`.
Its `Y = width X R S` is a *lower* bound on the length remaining after these
two primes. Thus all the live edges in this tree are also live in each member
of the rectangle. At a deeper vertex with residual modulus `d`, we first pull
back the progression modulo `d`, so that the local gain applies to `r,s,p`.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

def width (X R S : ℝ) := X / (4*R*S)

structure Layout (X R S : ℝ) : Prop where
  hx : 0 < X
  hs : 1 < S
  hr : 2*S < R
  hrl : 0.35 * log X ≤ log R
  hsl : 0.16 * log X ≤ log S
  hy : 0 < width X R S
  hlo : 0.4 * log X ≤ log (width X R S)
  hhi : log (width X R S) ≤ log X
  hlive : Live true (log (width X R S)) ⌊S⌋₊
  hcut : log (width X R S) / 10 ≤ log ⌊S⌋₊
  hsmax : 2 * log (2*S) ≤ log (width X R S)

def LayoutLaw : Prop := ∀ᶠ X : ℝ in atTop, ∀ R S : ℝ, 0 < R → 0 < S →
    0.35*log X ≤ log R → log R ≤ 0.36*log X → 0.16*log X ≤ log S → log S ≤ 0.17*log X →
    Layout X R S

/-- The cutoff at the very first vertex is the actual prime `s`; thereafter it is
common across the rectangle. -/
def rectangle (G : Fund) (R S : ℝ) : Fund := fun b d z ↦
  ∑ r ∈ block R, ∑ s ∈ block S, G b (r*s*d) (if d = 1 then s else z)

lemma rect_value {d : ℕ} (hd : d ≠ 1) (G : Fund) (R S : ℝ) (b : Bool) (z : ℕ) :
    rectangle G R S b d z = ∑ r ∈ block R, ∑ s ∈ block S, G b (r*s*d) z := by
  simp only [rectangle, if_neg hd]

@[simp] lemma rect_root (G : Fund) (R S : ℝ) (b : Bool) (z : ℕ) :
    rectangle G R S b 1 z = ∑ r ∈ block R, ∑ s ∈ block S, G b (r*s) s := by
  simp [rectangle]

lemma rect_child {d p : ℕ} (hp : p.Prime) (G : Fund) (R S : ℝ) (b : Bool) :
    rectangle G R S b (d*p) p = ∑ r ∈ block R, ∑ s ∈ block S, G b (r*s*(d*p)) p := by
  exact rect_value (fun h ↦ hp.ne_one (Nat.eq_one_of_mul_eq_one_left h)) _ _ _ _ _

def Common : Prop := ∀ (X R S K L : ℝ) (a : ℤ) (G : Fund),
  Layout X R S → Bank X a K G → 2*K ≤ L →
    Carry (width X R S) ⌊S⌋₊ (rectangle G R S) L

/-- Interval after pulling back the factors other than the first two and last prime. -/
def pulled (X : ℝ) (a : ℤ) (d : ℕ) := (X - rem a d)/d

lemma pulled_bounds (X : ℝ) (a : ℤ) {d : ℕ} (hd : 0 < d) :
    X/d ≤ pulled X a d ∧ pulled X a d ≤ X/d + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : (rem a d : ℝ) ≤ 0 := by exact_mod_cast rem_le a d hd
  have h1 : -(d:ℝ) < (rem a d : ℝ) := by exact_mod_cast neg_lt_rem a d hd
  unfold pulled
  rw [div_le_div_iff_of_pos_right hd', div_le_iff₀ hd', add_mul, div_mul_cancel₀ _ hd'.ne']
  constructor <;> linarith

/-- Dyadic box at a terminal even vertex. `W` is its common residual length. -/
structure Box (X R S W P : ℝ) (d z : ℕ) : Prop where
  layout : Layout X R S
  hd : 0 < d
  rough : Rough d z
  hz : z ≤ ⌊S⌋₊
  hw : 0 < W
  he : W = width X R S / d
  ht : 1000 ≤ log W
  htip : log W ≤ 2.04 * log z
  hp : 0 < P
  hlo : 0.465 * log W ≤ log P
  hhi : log P ≤ 0.475 * log W

lemma Box.pbig {X R S W P : ℝ} {d z : ℕ} (h : Box X R S W P d z) : 1 < P :=
  (log_pos_iff h.hp.le).mp (by linarith only [h.ht, h.hlo])

lemma Box.psmall {X R S W P : ℝ} {d z : ℕ} (h : Box X R S W P d z) : 2*P < z := by
  have hz : z ≠ 0 := by
    rintro rfl
    have := h.htip
    simp at this
    linarith only [this,h.ht]
  apply (log_lt_log_iff (mul_pos (by norm_num) h.hp) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))).mp
  rw [log_mul (by norm_num) h.hp.ne']
  linarith only [h.ht, h.hhi, h.htip, log_two_lt_d9]

lemma Box.zle {X R S W P : ℝ} {d z : ℕ} (h : Box X R S W P d z) : (z:ℝ) ≤ S :=
  (Nat.le_floor_iff (by linarith only [h.layout.hs] : 0 ≤ S)).mp h.hz

lemma Box.identity {X R S W P : ℝ} {d z : ℕ} (h : Box X R S W P d z) :
    X/d = 4*R*S*W := by
  have hs : 0 < S := by linarith only [h.layout.hs]
  have hr : 0 < R := by linarith only [hs,h.layout.hr]
  have hd := h.hd
  rw [h.he, width]
  field_simp

/-- Conditions to invoke the local theorem after factoring `d`. -/
def Pullback : Prop := ∀ D B M : ℝ, 2 ≤ D → 1 ≤ B → ∀ᶠ X : ℝ in atTop,
  ∀ (R S W P x : ℝ) (d z : ℕ), Box X R S W P d z →
    2*B*log (log X) ≤ log W → log W ≤ D*(2*B*log (log X)) →
    X/d ≤ x → x ≤ X/d + 1 →
    M ≤ x ∧ log x / 10 ≤ log S ∧ log (log X)/2 ≤ log (log x) ∧
    B*log (log x) ≤ log (x/(R*S)) ∧ log (x/(R*S)) ≤ 8*D*B*log (log x) ∧
    0.46 * log (x/(R*S)) ≤ log P ∧ log P ≤ 0.48 * log (x/(R*S))

/-- The values of `y,y'` before and after pulling back differ by at most 1. -/
structure Leaf (X R S W P : ℝ) (a : ℤ) (d r s p : ℕ) (y y' : ℝ) : Prop where
  node : Node X false (r*s*(d*p)) p
  factor : col X a (r*s*(d*p)) p = col (pulled X a d) (shift a d) (r*s*p) p
  hy : 0 < y
  hylo : W / (2*P) ≤ y
  hl : log W / 2 ≤ log y
  hu : log y ≤ log W
  hp1 : 0.7 * log y ≤ log p
  hp2 : log p ≤ 0.95 * log y
  hyy : y ≤ y'
  hyy' : y' ≤ y+1

def LeafGeometry : Prop := ∀ (X R S W P : ℝ) (a : ℤ) (d z : ℕ), Box X R S W P d z →
  ∀ r ∈ block R, ∀ s ∈ block S, ∀ p ∈ block P,
    Leaf X R S W P a d r s p (X / ((r*s*(d*p):ℕ):ℝ)) (pulled X a d / ((r*s*p:ℕ):ℝ))

/-- The local improvement over the model with two copies of each prime. -/
def LeafGap : Prop := ∀ᶠ y : ℝ in atTop, ∀ p : ℕ, 2 ≤ p →
  0.7 * log y ≤ log p → log p ≤ 0.95 * log y →
  ∀ h j y' : ℝ, 100 ≤ h → h ≤ log y → h/2 ≤ j → y ≤ y' → y' ≤ y+1 →
    h/2 * y / (log y)^2 ≤ ref y false p - y' / (log y'/2 + j)

/-- The gain summed over one terminal prime block. -/
def Pocket : Prop := ∀ A D K : ℝ, 1 ≤ A → 2 ≤ D → 10 ≤ K →
  ∀ᶠ B : ℝ in atTop, ∀ᶠ X : ℝ in atTop,
  ∀ (R S W P : ℝ) (d z : ℕ), Box X R S W P d z →
    2*B*log (log X) ≤ log W → log W ≤ D*(2*B*log (log X)) →
  ∀ (a : ℤ) (G : Fund), Bank X a K G →
    (A/400 * log (log X) * (block R).card * (block S).card * W / (log W)^2) *
      (block P).card / P ≤ ∑ p ∈ block P, rectangle G R S false (d*p) p

/-- A gain on the whole terminal sector. -/
def Shell : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ A D K : ℝ, 1 ≤ A → 2 ≤ D → 10 ≤ K →
  ∀ᶠ B : ℝ in atTop, ∀ᶠ X : ℝ in atTop, ∀ R S : ℝ, Layout X R S →
  ∀ (a : ℤ) (G : Fund), Bank X a K G →
    AtBand (width X R S) ⌊S⌋₊ (rectangle G R S) true 2.04
      (2*B*log (log X)) (D*(2*B*log (log X)))
      (δ * A * log (log X) * (block R).card * (block S).card)

end E970.Tree
