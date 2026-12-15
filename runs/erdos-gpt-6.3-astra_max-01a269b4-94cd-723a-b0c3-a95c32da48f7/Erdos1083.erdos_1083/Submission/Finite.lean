import Submission.Defeat
/-! # The finite incidence problem

A member of a list at level `a` has section dimension `d-a`. The exponent in
the concentration cap is the difference in section dimensions. -/
noncomputable section
namespace Erdos1083.Inc
open Module Finset

variable {I : Type} [Fintype I]

abbrev P (I : Type) := Plane I ℝ
abbrev Family (I : Type) := Finset (P I)
abbrev Pair (I : Type) := P I × P I
abbrev Edges (I : Type) := Finset (Pair I)
abbrev Form (I : Type) := LinearMap.BilinForm ℝ (I → ℝ)

open scoped Classical in
def occupants (A : Family I) (M : P I) : Family I := A.filter (· ≤ M)
def pop (A : Family I) (M : P I) := count (occupants A M)

structure Reg (Q : Form I) (d a : ℕ) (L : ℝ) (A : Family I) : Prop where
  one : 1 ≤ L
  pos : 1 ≤ a
  low : a ≤ d
  labels : ∀ X ∈ A, Label Q X (d-a)
  size : count A ≤ L^a
  cap : ∀ k : ℕ, 1 ≤ k → k < a → ∀ U : P I, Label Q U (d-k) → pop A U ≤ L^(a-k)

def MaxIso (Q : Form I) (d : ℕ) (M : P I) := IsoPlane Q M ∧ finrank ℝ M = d+1

def Rich (a : ℕ) (L : ℝ) (A : Family I) (M : P I) := 10 * L^(a-1) < pop A M

def Guard (Q : Form I) (d a b : ℕ) (L : ℝ) (A B : Family I) (e : Pair I) :=
  ∀ M : P I, MaxIso Q d M → e.1 ≤ M → e.2 ≤ M → ¬(Rich a L A M ∧ Rich b L B M)

open scoped Classical in
/-- Orthogonal pairs except those in doubly rich maximal null spaces. -/
def clean (Q : Form I) (d a b : ℕ) (L : ℝ) (A B : Family I) : Edges I :=
  (A ×ˢ B).filter fun e => Perp Q e.1 e.2 ∧ Guard Q d a b L A B e

open scoped Classical in
/-- Those that also have no containment in either direction. -/
def main (Q : Form I) (d a b : ℕ) (L : ℝ) (A B : Family I) : Edges I :=
  (clean Q d a b L A B).filter fun e => ¬ e.1 ≤ e.2 ∧ ¬ e.2 ≤ e.1

open scoped Classical in
def covered (T : Family I) (s : Edges I) : Edges I :=
  s.filter fun e => ∃ M ∈ T, e.1 ≤ M ∧ e.2 ≤ M

/-- The target order of magnitude, with a small exponent loss. -/
def fee (L : ℝ) (a b : ℕ) (ε : ℝ) := L^(a+b-1) * L^ε

def Bound (Q : Form I) (d a b : ℕ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (A B : Family I), Reg Q d a L A → Reg Q d b L B →
    count (clean Q d a b L A B) ≤ C * fee L a b ε

/-- A uniform cost for restoring regularity in a smaller graph. -/
def Restore (Q : Form I) (d a b : ℕ) (ε : ℝ) : Prop :=
  ∀ D : ℝ, 1 < D → ∃ C : ℝ, 0 < C ∧
    ∀ (L : ℝ), D ≤ L → ∀ (A B : Family I), Reg Q d a L A → Reg Q d b L B →
    ∀ t : Edges I, t ⊆ main Q d a b L A B →
      occ Prod.fst t ≤ (L/D)^a → occ Prod.snd t ≤ (L/D)^b →
      ∃ U V : Family I, Reg Q d a (L/D) U ∧ Reg Q d b (L/D) V ∧
        count t ≤ count (main Q d a b (L/D) U V) + C * fee L a b ε

variable {A B : Family I} {X M : P I} {e : Pair I} {Q : Form I} {d a b k : ℕ} {L D ε : ℝ}

section
variable {E J : Type} {s t : Finset E}

lemma cnt0 (s : Finset E) : 0 ≤ count s := Nat.cast_nonneg _
lemma cnt_pos : 0 < count s ↔ s.Nonempty := Nat.cast_pos.trans card_pos
lemma cnt_mono (h : s ⊆ t) : count s ≤ count t := Nat.cast_le.mpr (card_le_card h)
lemma cnt_product (s : Finset E) (t : Finset J) : count (s ×ˢ t) = count s * count t := by
  simp only [count,card_product,Nat.cast_mul]
lemma cnt_union [DecidableEq E] (s t : Finset E) : count (s ∪ t) ≤ count s + count t := by
  simpa only [count,Nat.cast_add] using Nat.cast_le (α := ℝ) |>.mpr (card_union_le s t)
lemma cnt_biUnion [DecidableEq J] (s : Finset E) (f : E → Finset J) :
    count (s.biUnion f) ≤ ∑ i ∈ s, count (f i) := by
  simpa only [count,Nat.cast_sum] using Nat.cast_le (α := ℝ) |>.mpr (card_biUnion_le (s := s) (t := f))
lemma cnt_image [DecidableEq J] (f : E → J) (s : Finset E) : count (s.image f) ≤ count s :=
  Nat.cast_le.mpr card_image_le
lemma cnt_sum (s : Finset E) (c : ℝ) : (∑ _i ∈ s, c) = count s * c := by
  rw [sum_const,nsmul_eq_mul]; rfl
lemma cnt_fiber [DecidableEq J] (s : Finset E) (f : E → J) (T : Finset J)
    (h : ∀ x ∈ s, f x ∈ T) : count s = ∑ j ∈ T, count (s.filter fun x => f x = j) := by
  unfold count
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := f) (s := s) (t := T) (fun x hx => h x hx)]
end

open scoped Classical in
omit [Fintype I] in
@[simp] lemma mem_occupants : X ∈ occupants A M ↔ X ∈ A ∧ X ≤ M := mem_filter
omit [Fintype I] in
lemma pop0 (A : Family I) (M : P I) : 0 ≤ pop A M := cnt0 _
omit [Fintype I] in
lemma pop_mono {N : P I} (h : A ⊆ B) (hl : M ≤ N) : pop A M ≤ pop B N :=
  cnt_mono fun _ hx => mem_occupants.mpr ⟨h (mem_occupants.mp hx).1,(mem_occupants.mp hx).2.trans hl⟩

omit [Fintype I] in
@[simp] lemma mem_clean : e ∈ clean Q d a b L A B ↔
    e.1 ∈ A ∧ e.2 ∈ B ∧ Perp Q e.1 e.2 ∧ Guard Q d a b L A B e := by
  simp only [clean,mem_filter,mem_product,and_assoc]

open scoped Classical in
omit [Fintype I] in
@[simp] lemma mem_main : e ∈ main Q d a b L A B ↔
    e ∈ clean Q d a b L A B ∧ ¬ e.1 ≤ e.2 ∧ ¬ e.2 ≤ e.1 := mem_filter

open scoped Classical in
omit [Fintype I] in
@[simp] lemma mem_covered {T : Family I} {s : Edges I} : e ∈ covered T s ↔
    e ∈ s ∧ ∃ M ∈ T, e.1 ≤ M ∧ e.2 ≤ M := mem_filter

omit [Fintype I] in
lemma clean_swap (hs : Q.IsSymm) : e.swap ∈ clean Q d b a L B A ↔ e ∈ clean Q d a b L A B := by
  rw [mem_clean,mem_clean]
  constructor <;> rintro ⟨hx,hy,hp,ng⟩ <;> exact
    ⟨hy,hx,hp.swap hs,fun M hm hl hr H => ng M hm hr hl H.symm⟩

omit [Fintype I] in
lemma Reg.Lpos (h : Reg Q d a L A) : 0 < L := lt_of_lt_of_le zero_lt_one h.one

omit [Fintype I] in
lemma Reg.raise (h : Reg Q d a L A) (le : L ≤ D) : Reg Q d a D A :=
  ⟨h.one.trans le,h.pos,h.low,h.labels,h.size.trans (pow_le_pow_left₀ h.Lpos.le le _),
    fun k hk hl _ hu => (h.cap k hk hl _ hu).trans (pow_le_pow_left₀ h.Lpos.le le _)⟩

lemma fee_pos (hL : 0 < L) (a b : ℕ) (ε : ℝ) : 0 < fee L a b ε := by unfold fee; positivity
lemma fee_symm (L : ℝ) (a b : ℕ) (ε : ℝ) : fee L a b ε = fee L b a ε := by rw [fee,add_comm a,fee]
lemma fee_le (hL : 1 ≤ L) (hε : 0 < ε) (a b : ℕ) : L^(a+b-1) ≤ fee L a b ε :=
  le_mul_of_one_le_right (by have : 0 < L := lt_of_lt_of_le zero_lt_one hL; positivity)
    (Real.one_le_rpow hL hε.le)
lemma fee_mul (hL : 0 < L) (hD : 0 < D) (a b : ℕ) (ε : ℝ) :
    fee (D*L) a b ε = fee D a b ε * fee L a b ε := by
  unfold fee; rw [mul_pow,Real.mul_rpow hD.le hL.le]; ring
lemma fee_shift (L : ℝ) (ha : k ≤ a) (hk : 1 ≤ k) (b : ℕ) (ε : ℝ) :
    L^(a-k) * fee L k b ε = fee L a b ε := by
  unfold fee; rw [← mul_assoc,← pow_add,show a-k+(k+b-1) = a+b-1 by omega]

end Erdos1083.Inc
