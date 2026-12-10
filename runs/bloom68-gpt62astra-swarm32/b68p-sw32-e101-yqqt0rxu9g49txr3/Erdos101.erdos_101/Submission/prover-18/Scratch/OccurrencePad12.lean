import Mathlib

/-! # Borel padding of countable, possibly empty sample-dependent name spaces
One genuine seat `(i,0)` if `i` is active, and a permanent infinite reserve at each `i`.
A partial renaming becomes total by preserving the *reserve codes*, not reserve seat numbers. -/
noncomputable section
open Set Function MeasureTheory Classical
namespace Erdos101.OccurrenceGrid.Pad
variable {I : Type*}

def read (A : Set I) : I × ℕ → A ⊕ (I × ℕ)
  | (i,0) => if h : i ∈ A then Sum.inl ⟨i,h⟩ else Sum.inr (i,0)
  | (i,n+1) => Sum.inr (i,if i ∈ A then n else n+1)

def write (A : Set I) : A ⊕ (I × ℕ) → I × ℕ
  | .inl a => (a.val,0)
  | .inr (i,n) => (i,if i ∈ A then n+1 else n)

def split (A : Set I) : (I × ℕ) ≃ A ⊕ (I × ℕ) where
  toFun := read A
  invFun := write A
  left_inv := by
    rintro ⟨i,_|n⟩ <;> by_cases h : i ∈ A <;> simp [read,write,h]
  right_inv := by
    rintro (a|⟨i,_|n⟩)
    · simp [read,write,a.prop]
    all_goals by_cases h : i ∈ A <;> simp [read,write,h]

def extend {A B : Set I} (e : A ≃ B) : Equiv.Perm (I × ℕ) :=
  (split A).trans ((e.sumCongr (Equiv.refl _)).trans (split B).symm)

@[simp] theorem extend_zero {A B : Set I} (e : A ≃ B) {i : I} (h : i ∈ A) :
    extend e (i,0) = ((e ⟨i,h⟩).val,0) := by simp [extend,split,read,h,write]

def active (A : Set I) : Set (I × ℕ) := {a | a.1 ∈ A ∧ a.2 = 0}

theorem extend_active {A B : Set I} (e : A ≃ B) (p : I × ℕ) : extend e p ∈ active B ↔ p ∈ active A := by
  rcases p with ⟨i,_|n⟩ <;> by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [active,extend,split,read,write,ha,hb,(e _).prop]

@[simp] theorem extend_refl (A : Set I) (p : I × ℕ) : extend (Equiv.refl A) p = p := by
  unfold extend; simp

theorem extend_trans {A B C : Set I} (e : A ≃ B) (f : B ≃ C) (p : I × ℕ) :
    extend (e.trans f) p = extend f (extend e p) := by
  unfold extend; simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
  cases (split A) p <;> rfl

/-- Joint measurability with an arbitrary parameter: no topology on partial permutations,
no arbitrary enumeration of the inactive complement. -/
theorem measurable_extend {X : Type*} [MeasurableSpace X] [MeasurableSpace I]
    (A B : X → Set I) (e : ∀ x, A x ≃ B x) (f : X → I → I)
    (hf : ∀ x i (hi : i ∈ A x), (e x ⟨i,hi⟩).val = f x i)
    (ma : ∀ i, MeasurableSet {x | i ∈ A x}) (mb : ∀ i, MeasurableSet {x | i ∈ B x})
    (mf : ∀ i, Measurable (f · i)) (p : I × ℕ) : Measurable (fun x => extend (e x) p) := by
  rcases p with ⟨i,_|n⟩
  · have H (x : X) : extend (e x) (i,0) = if i ∈ A x then (f x i,0) else (i,if i ∈ B x then 1 else 0) := by
      by_cases ha : i ∈ A x <;> simp [extend,split,read,write,ha,hf]
    simp_rw [H]; exact Measurable.ite (ma i) ((mf i).prodMk measurable_const) (measurable_const.prodMk (Measurable.ite (mb i) measurable_const measurable_const))
  · have H (x : X) : extend (e x) (i,n+1) = (i, if i ∈ B x then (if i ∈ A x then n else n+1)+1 else (if i ∈ A x then n else n+1)) := by
      by_cases ha : i ∈ A x <;> simp [extend,split,read,write,ha]
    simp_rw [H]; have v : Measurable (fun x => if i ∈ A x then n else n+1) := Measurable.ite (ma i) measurable_const measurable_const
    exact measurable_const.prodMk (Measurable.ite (mb i) (v.add measurable_const) v)

end Erdos101.OccurrenceGrid.Pad
