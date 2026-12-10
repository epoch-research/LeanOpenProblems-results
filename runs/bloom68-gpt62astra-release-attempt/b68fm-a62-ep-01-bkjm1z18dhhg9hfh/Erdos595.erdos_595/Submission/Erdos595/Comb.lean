import Mathlib.Order.WellFounded
import Mathlib.Data.Set.Function
import Mathlib.Order.Interval.Set.Basic

/-! End-homogeneous combs on products with sufficiently large alphabets. -/
namespace SplitComb595
open Set
universe u v w
noncomputable section
set_option linter.unusedSectionVars false
variable {I : Type u} [LinearOrder I] [WellFoundedLT I]
variable {A : I → Type v} [∀ i, LinearOrder (A i)] [∀ i, Nonempty (A i)]
variable {C : Type w}
private abbrev P (A : I → Type v) := (j : I) → A j
private abbrev Hist (C : Type w) (i : I) := Iio i → C
private abbrev Row (A : I → Type v) (C : Type w) (i : I) :=
  A i × (Hist C i → P A)
private def cut {i : I} (h : Hist C i) (j : Iio i) : Hist C j.1 :=
  fun l => h ⟨l.1, lt_trans l.2 j.2⟩
variable (c : P A → P A → C)
private def cell {i : I} (prev : (j : I) → j < i → Row A C j) (h : Hist C i) (b : P A) : Prop :=
  ∀ j : Iio i, b j.1 = (prev j.1 j.2).1 ∧ c ((prev j.1 j.2).2 (cut h j)) b = h j

/-- One digit to exclude per history: the least cell digit, if it exists. -/
private def bad {i : I} (S : P A → Prop) : A i := by
  classical
  exact if h : ∃ a : A i, (∃ b, S b ∧ b i = a) ∧ (∀ b, S b → a ≤ b i) then
    h.choose else Classical.choice inferInstance
private theorem below {i : I} {S : P A → Prop} {b : P A} (hb : S b)
    (hg : b i ≠ bad S) : ∃ x, S x ∧ x i < b i := by
  classical
  by_contra! hn
  have he : ∃ a : A i, (∃ t, S t ∧ t i = a) ∧ (∀ t, S t → a ≤ t i) :=
    ⟨b i, ⟨b, hb, rfl⟩, hn⟩
  apply hg
  rw [bad, dif_pos he]
  obtain ⟨t, ht, het⟩ := he.choose_spec.1
  exact le_antisymm (het ▸ hn t ht) (he.choose_spec.2 b hb)

variable (wide : ∀ (i : I) (f : Hist C i → A i), ¬ Function.Surjective f)
private def digit (i : I) (f : Hist C i → A i) : A i := by
  classical
  exact Classical.choose (not_forall.mp (wide i f))
private theorem digit_good (i : I) (f : Hist C i → A i) (h : Hist C i) : digit wide i f ≠ f h := by
  intro he
  exact (Classical.choose_spec (not_forall.mp (wide i f))) ⟨h, he.symm⟩
private def pick {i : I} (S : P A → Prop) (a : A i) : P A := by
  classical
  exact if e : ∃ x, S x ∧ x i < a then e.choose else fun _ => Classical.choice inferInstance
private theorem pick_good {i : I} {S : P A → Prop} {a : A i} (e : ∃ x, S x ∧ x i < a) :
    S (pick S a) ∧ pick S a i < a := by
  classical
  simpa only [pick, dif_pos e] using e.choose_spec
private def step (i : I) (prev : (j : I) → j < i → Row A C j) : Row A C i :=
  let f := fun h => bad (i := i) (cell c prev h)
  let a := digit wide i f
  (a, fun h => pick (cell c prev h) a)
private def rows (i : I) : Row A C i :=
  wellFounded_lt.fix (step c wide) i
private theorem rows_eq (i : I) : rows c wide i = step c wide i (fun j _ => rows c wide j) :=
  WellFounded.fix_eq ..
private def endpt : P A := fun i => (rows c wide i).1
private def colors (i : I) : C :=
  wellFounded_lt.fix (fun j prev => c ((rows c wide j).2 (fun l => prev l.1 l.2)) (endpt c wide)) i
private theorem colors_eq (i : I) : colors c wide i = c ((rows c wide i).2
    (fun j => colors c wide j.1)) (endpt c wide) := WellFounded.fix_eq ..
private def point (i : I) : P A := (rows c wide i).2 (fun j => colors c wide j.1)

include wide in
/-- For each rank `i` the two rows `point i` and `b` first differ in digit `i`,
with the former smaller. All later points, including `b`, have the same actual
pair reading from `point i`. A coloring of unordered pairs is a special case. -/
theorem product_comb : ∃ (b : (j : I) → A j) (x : I → (j : I) → A j) (h : I → C),
    (∀ i j, j < i → x i j = b j) ∧ (∀ i, x i i < b i) ∧
    (∀ i j, i < j → c (x i) (x j) = h i) ∧ (∀ i, c (x i) b = h i) := by
  classical
  refine ⟨endpt c wide, point c wide, colors c wide, ?_⟩
  have aux (i : I) : cell c (fun j (_ : j < i) => rows c wide j)
      (fun j => colors c wide j.1) (point c wide i) ∧ point c wide i i < endpt c wide i := by
    let h : Hist C i := fun j => colors c wide j.1
    let S := cell c (fun j (_ : j < i) => rows c wide j) h
    let f := fun h' => bad (i := i) (cell c (fun j (_ : j < i) => rows c wide j) h')
    have hb : S (endpt c wide) := fun j => ⟨rfl, (colors_eq c wide j.1).symm⟩
    have ha : endpt c wide i = digit wide i f := by
      unfold endpt
      rw [rows_eq]
      rfl
    have he := below hb (ha ▸ digit_good wide i f h)
    have hp := pick_good he
    change S ((rows c wide i).2 h) ∧ ((rows c wide i).2 h) i < endpt c wide i
    rw [rows_eq, ha]
    rw [ha] at hp
    exact hp
  exact ⟨fun i j hij => ((aux i).1 ⟨j, hij⟩).1,
    fun i => (aux i).2, fun i j hij => ((aux j).1 ⟨i, hij⟩).2,
    fun i => (colors_eq c wide i).symm⟩
/-- A strict rightward first split in the indicated alphabet. -/
def FirstSplit (x y : (j : I) → A j) (i : I) : Prop :=
  (∀ j, j < i → x j = y j) ∧ x i < y i

end
end SplitComb595
