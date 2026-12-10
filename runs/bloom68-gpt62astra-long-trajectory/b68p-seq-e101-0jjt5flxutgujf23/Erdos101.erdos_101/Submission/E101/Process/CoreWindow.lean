import Submission.E101.Process.Record
import Submission.E101.Process.WireSource

/-! # Spatial crops of one parent drawing

`[-n,n)²` indexes whole unit tiles of the closed physical square of radius `n`.
The finite incidence table stores *parent name representatives*, which need not
be in the window. Empty tiles are never included in the initial row set.
-/
namespace E101.Process.Core
open Finset MeasureTheory
open scoped Classical
noncomputable section

def axis (n : ℕ) : Finset ℤ := Ico (-(n : ℤ)) (n : ℤ)
def square (n : ℕ) : Finset Cell := axis n ×ˢ axis n

@[simp] theorem card_square (n : ℕ) : (square n).card = (2*n)^2 := by
  rw [square, card_product, axis, Int.card_Ico, sq]; congr 1 <;> omega

theorem square_sub_root (n : ℕ) : square n ⊆ rootWindow n := by
  have ax : axis n ⊆ rootAxis n := fun p hp => by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hp; apply mem_Icc.mpr; constructor <;> omega
  exact product_subset_product ax ax

/-- Includes unit-tile offsets equal to `1` in a limit code. -/
theorem pos_bounds (x : Code) {n : ℕ} {p : Cell} (hp : p ∈ square n) :
    |(x.pos p).1| ≤ n ∧ |(x.pos p).2| ≤ n := by
  have ax {k : ℤ} (hk : k ∈ axis n) (u : UnitSeg) : |(k : ℝ) + u| ≤ n := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    have h₁ : -(n : ℝ) ≤ k := by exact_mod_cast lo
    have h₂ : (k : ℝ) + 1 ≤ n := by exact_mod_cast (show k+1 ≤ (n : ℤ) by omega)
    exact abs_le.mpr ⟨by linarith [u.property.1], by linarith [u.property.2]⟩
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact ⟨ax h₁ (x.1 p).2.1.1, ax h₂ (x.1 p).2.1.2⟩

theorem speed_bound (x : Code) (i : Flag) : |x.vel i| ≤ 1 := abs_le.mpr ((x.1 i.1).2.2 i.2).property

theorem off_bound (x : Code) {n : ℕ} {p : Cell} (hp : p ∈ square n) (j : Role) :
    |x.off (p,j)| ≤ 2*(n : ℝ) := by
  obtain ⟨ht,hy⟩ := pos_bounds x hp
  calc _ ≤ |(x.pos p).2| + |x.vel (p,j) * (x.pos p).1| := abs_sub _ _
       _ ≤ n + 1*(n : ℝ) := by rw [abs_mul]; gcongr; exact speed_bound x _
       _ = _ := by ring

def liveRows (n : ℕ) (x : Code) : Finset Cell := (square n).filter fun p => x.live p = true

@[simp] theorem mem_liveRows {n : ℕ} {x : Code} {p : Cell} :
    p ∈ liveRows n x ↔ p ∈ square n ∧ x.live p = true := mem_filter

@[fun_prop] theorem measurable_liveRows (n : ℕ) : Measurable (liveRows n) := by
  apply measurable_finset_iff.mpr; intro p; simp only [mem_liveRows]; fun_prop (disch := measurability)

/-- A discrete finite incidence record. Its second projection is a name, not a
pair of real line parameters. Only live rows will be tested in this record. -/
abbrev Table := Finset (Cell × Flag)

def table (n : ℕ) (x : Code) : Table :=
  ((square n) ×ˢ (univ : Finset Role)).image fun i => (i.1, repOf x i)

@[simp] theorem mem_table {n : ℕ} {x : Code} {p : Cell} {i : Flag} :
    (p,i) ∈ table n x ↔ p ∈ square n ∧ ∃ j : Role, repOf x (p,j) = i := by
  constructor
  · rintro h; obtain ⟨⟨q,j⟩, hq, e⟩ := mem_image.mp h
    cases e; exact ⟨(mem_product.mp hq).1, j, rfl⟩
  · rintro ⟨hp,j,rfl⟩; exact mem_image.mpr ⟨(p,j),mem_product.mpr ⟨hp,mem_univ _⟩,rfl⟩

@[fun_prop] theorem measurable_table (n : ℕ) : Measurable (table n) := by
  apply measurable_finset_iff.mpr; rintro ⟨p,i⟩; simp only [mem_table]; fun_prop

/-- Distinct whole names incident to the supplied row subset. -/
def names (E : Table) (S : Finset Cell) : Finset Flag := (E.filter fun e => e.1 ∈ S).image Prod.snd

theorem mem_names {E : Table} {S : Finset Cell} {i : Flag} :
    i ∈ names E S ↔ ∃ p ∈ S, (p,i) ∈ E := by
  constructor
  · intro h; obtain ⟨⟨p,j⟩, hp, rfl⟩ := mem_image.mp h
    exact ⟨p,(mem_filter.mp hp).2,(mem_filter.mp hp).1⟩
  · rintro ⟨p,hp,he⟩; exact mem_image.mpr ⟨(p,i),mem_filter.mpr ⟨he,hp⟩,rfl⟩

theorem names_mono (E : Table) {S T : Finset Cell} (h : S ⊆ T) : names E S ⊆ names E T := by
  intro i hi; obtain ⟨p,hp,he⟩ := mem_names.mp hi; exact mem_names.mpr ⟨p,h hp,he⟩

@[simp] theorem names_empty (E : Table) : names E ∅ = ∅ := by simp [names]

def hits (E : Table) (S : Finset Cell) (i : Flag) := S.filter fun p => (p,i) ∈ E

@[simp] theorem mem_hits {E : Table} {S : Finset Cell} {p : Cell} {i : Flag} :
    p ∈ hits E S i ↔ p ∈ S ∧ (p,i) ∈ E := mem_filter

def whole (n : ℕ) (x : Code) : Finset Flag := names (table n x) (liveRows n x)

@[fun_prop] theorem measurable_whole (n : ℕ) : Measurable (whole n) := by
  let f : Table × Finset Cell → Finset Flag := fun v => names v.1 v.2
  change Measurable (f ∘ fun x => (table n x,liveRows n x))
  apply Measurable.comp (measurable_of_countable f)
  exact (measurable_table n).prodMk (measurable_liveRows n)

theorem whole_card_le (n : ℕ) (x : Code) : (whole n x).card ≤ (square n).card * 4 := calc
  _ ≤ (table n x).card := card_image_le.trans (card_filter_le ..)
  _ ≤ _ := card_image_le.trans_eq (by simp)

end
end E101.Process.Core
