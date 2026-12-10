import Submission.Frame

/-! Coordinate paths, restrictions, and elementary finite counting. -/
namespace E571.UpperProof
open Finset

abbrev Tuple (W : Type*) (j : ℕ) := Fin (j+1) → W
variable {W : Type*} {m j a : ℕ}

def first (p : Tuple W m) := p 0
def last (p : Tuple W m) := p (Fin.last m)
def Steps (G : SimpleGraph W) (p : Tuple W m) := ∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)
def Valid (G : SimpleGraph W) (p : Tuple W m) := Function.Injective p ∧ Steps G p

def slice (p : Tuple W m) (a j : ℕ) (h : a+j ≤ m) : Tuple W j := fun i => p ⟨a+i, by omega⟩
@[simp] theorem slice_slice (p : Tuple W m) (a j : ℕ) (h : a+j ≤ m) (b t : ℕ) (h' : b+t ≤ j) :
    slice (slice p a j h) b t h' = slice p (a+b) t (by omega) := by
  ext i; apply congrArg p; apply Fin.ext; change a + (b + i.val) = a+b+i.val; omega
@[simp] theorem slice_all (p : Tuple W m) : slice p 0 m (by omega) = p := by
  ext i; apply congrArg p; apply Fin.ext; simp [slice]

theorem Steps.slice {G : SimpleGraph W} {p : Tuple W m} (hp : Steps G p) (a j : ℕ) (h : a+j ≤ m) :
    Steps G (slice p a j h) := fun i => hp ⟨a+i.val, by omega⟩
theorem Valid.slice {G : SimpleGraph W} {p : Tuple W m} (hp : Valid G p) (a j : ℕ) (h : a+j ≤ m) :
    Valid G (slice p a j h) := by
  refine ⟨fun i i' e => ?_, hp.2.slice _ _ h⟩
  have he := congrArg Fin.val (hp.1 e)
  exact Fin.ext (Nat.add_left_cancel he)

theorem eq_of_halves {p q : Tuple W m} (i : ℕ) (hi : i ≤ m)
    (h₁ : slice p 0 i (by omega) = slice q 0 i (by omega))
    (h₂ : slice p i (m-i) (by omega) = slice q i (m-i) (by omega)) : p = q := by
  funext v
  by_cases hv : v.val ≤ i
  · simpa [slice] using congrFun h₁ ⟨v, by omega⟩
  · have hx : i+(v.val-i) = v.val := by omega
    simpa [slice, hx] using congrFun h₂ ⟨v.val-i, by omega⟩

def reverse (p : Tuple W m) : Tuple W m := fun i => p i.rev
@[simp] theorem reverse_reverse (p : Tuple W m) : reverse (reverse p) = p := by ext; simp [reverse]
@[simp] theorem first_reverse (p : Tuple W m) : first (reverse p) = last p := by simp [first, reverse, last]
@[simp] theorem last_reverse (p : Tuple W m) : last (reverse p) = first p := by simp [first, reverse, last]
theorem Steps.reverse {G : SimpleGraph W} {p : Tuple W m} (hp : Steps G p) : Steps G (reverse p) := by
  intro i; change G.Adj (p i.castSucc.rev) (p i.succ.rev); simpa only [Fin.rev_castSucc, Fin.rev_succ] using (hp i.rev).symm
theorem Valid.reverse {G : SimpleGraph W} {p : Tuple W m} (hp : Valid G p) : Valid G (reverse p) :=
  ⟨hp.1.comp Fin.rev_injective, hp.2.reverse⟩

section Counts
variable {α β : Type*} {s : Finset α} {t : Finset β}

theorem count_fibers [DecidableEq β] {f : α → β} (hmap : ∀ x ∈ s, f x ∈ t) {M : ℕ}
    (hf : ∀ y ∈ t, (s.filter (fun x => f x = y)).card ≤ M) : s.card ≤ t.card * M := by
  by_contra! hn
  obtain ⟨y, hy, hh⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hn
  exact (hf y hy).not_gt hh

theorem count_maps [DecidableEq β] {f : α → β} (hmap : ∀ x ∈ s, f x ∈ t)
    (hinj : Set.InjOn f (s : Set α)) : s.card ≤ t.card :=
  Finset.card_le_card_of_injOn f hmap hinj

/-- Pigeonhole without division or rounding (the set of targets may need nonemptiness). -/
theorem exists_large_fiber [DecidableEq β] {f : α → β} (ht : t.Nonempty) (hmap : ∀ x ∈ s, f x ∈ t) :
    ∃ y ∈ t, s.card ≤ t.card * (s.filter (fun x => f x = y)).card := by
  obtain ⟨y,hy,hm⟩ := t.exists_max_image (fun y => (s.filter (fun x => f x = y)).card) ht
  exact ⟨y,hy,count_fibers hmap hm⟩

/-- Range estimate for a family covered by indexed subfamilies. -/
theorem count_cover [DecidableEq α] {idx : Finset β} (g : β → Finset α) {M : ℕ}
    (hcover : ∀ x ∈ s, ∃ i ∈ idx, x ∈ g i) (hbound : ∀ i ∈ idx, (g i).card ≤ M) :
    s.card ≤ idx.card * M := by
  calc s.card ≤ (idx.biUnion g).card := Finset.card_le_card (fun x hx => mem_biUnion.mpr (hcover _ hx))
       _ ≤ ∑ i ∈ idx, (g i).card := card_biUnion_le
       _ ≤ ∑ _i ∈ idx, M := sum_le_sum hbound
       _ = _ := by simp
end Counts
end E571.UpperProof
