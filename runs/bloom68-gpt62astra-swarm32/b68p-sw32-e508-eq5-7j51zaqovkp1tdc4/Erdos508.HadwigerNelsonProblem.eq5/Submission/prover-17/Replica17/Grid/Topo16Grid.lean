import FormalConjecturesUtil

/-!
# Curl on a finite square grid

`H i j` and `V i j` are the edges starting at vertex `(i, j)` in the
positive horizontal and vertical directions, respectively. The faces of the
square of side `N` have lower left corners `(i, j)` with `i, j < N`.
-/

namespace Topo16Grid

open Finset

variable {A : Type*} [AddCommGroup A]

/-- Counterclockwise circulation around the face with lower left corner `(i, j)`. -/
def curl (H V : ℕ → ℕ → A) (i j : ℕ) : A :=
  H i j + V (i + 1) j - H i (j + 1) - V i j

/-- Sum a face field over the square of side `N`. -/
def total (N : ℕ) (f : ℕ → ℕ → A) : A :=
  ∑ i ∈ range N, ∑ j ∈ range N, f i j

theorem total_congr {N : ℕ} {f g : ℕ → ℕ → A}
    (h : ∀ i < N, ∀ j < N, f i j = g i j) : total N f = total N g := by
  unfold total
  exact sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦
    h i (mem_range.mp hi) j (mem_range.mp hj)

theorem total_add (N : ℕ) (f g : ℕ → ℕ → A) :
    total N (fun i j ↦ f i j + g i j) = total N f + total N g := by
  simp only [total, sum_add_distrib]

theorem total_sub (N : ℕ) (f g : ℕ → ℕ → A) :
    total N (fun i j ↦ f i j - g i j) = total N f - total N g := by
  simp only [total, sum_sub_distrib]

/-- The sum of the face circulations equals the oriented outer boundary sum. -/
theorem sum_curl (N : ℕ) (H V : ℕ → ℕ → A) :
    total N (curl H V) =
      ((∑ i ∈ range N, H i 0) - ∑ i ∈ range N, H i N) +
      ((∑ j ∈ range N, V N j) - ∑ j ∈ range N, V 0 j) := by
  have rearrange (i j : ℕ) : curl H V i j =
      (H i j - H i (j + 1)) + (V (i + 1) j - V i j) := by
    unfold curl
    abel
  have row (i : ℕ) : (∑ j ∈ range N, curl H V i j) =
      (H i 0 - H i N) + ((∑ j ∈ range N, V (i + 1) j) - ∑ j ∈ range N, V i j) := by
    simp only [rearrange, sum_add_distrib]
    rw [sum_range_sub', sum_sub_distrib]
  simp only [total, row, sum_add_distrib]
  rw [sum_sub_distrib, sum_range_sub (fun i ↦ ∑ j ∈ range N, V i j)]

/-- Oriented edge differences of vertex values have zero circulation on every face. -/
@[simp] theorem curl_grad (g : ℕ → ℕ → A) (i j : ℕ) :
    curl (fun x y ↦ g (x + 1) y - g x y) (fun x y ↦ g x (y + 1) - g x y) i j = 0 := by
  dsimp [curl]
  abel

/-- An edge may be masked by either incident face: if the masks differ, the edge is zero.
At coordinate zero, truncated subtraction selects the sole incident face. -/
private theorem mask_prev_eq {N k : ℕ} {s : ℕ → Bool} {e : ℕ → A}
    (hdiff : ∀ t, t + 1 < N → s t ≠ s (t + 1) → e (t + 1) = 0) (hk : k < N) :
    (if s (k - 1) then e k else 0) = (if s k then e k else 0) := by
  cases k with
  | zero => rfl
  | succ k =>
    change (if s k then e (k + 1) else 0) = (if s (k + 1) then e (k + 1) else 0)
    by_cases h : s k = s (k + 1)
    · rw [h]
    · simp [hdiff k hk h]

private theorem sum_mask_zero {N : ℕ} {s : ℕ → Bool} {e : ℕ → A}
    (h : ∀ k < N, s k = true → e k = 0) :
    (∑ k ∈ range N, if s k then e k else 0) = 0 := by
  apply sum_eq_zero
  intro k hk
  split
  · exact h k (mem_range.mp hk) ‹s k = true›
  · rfl

/-- The curl sums to zero on any selection of faces whose exposed edges carry zero field.
There is no restriction on the field between two selected faces or between two omitted faces,
nor on the mask outside the square. This includes the empty grid `N = 0`. -/
theorem weighted_cancel (N : ℕ) (H V : ℕ → ℕ → A) (b : ℕ → ℕ → Bool)
    (hbottom : ∀ i < N, b i 0 = true → H i 0 = 0)
    (htop : ∀ i < N, b i (N - 1) = true → H i N = 0)
    (hleft : ∀ j < N, b 0 j = true → V 0 j = 0)
    (hright : ∀ j < N, b (N - 1) j = true → V N j = 0)
    (hH : ∀ i < N, ∀ j, j + 1 < N → b i j ≠ b i (j + 1) → H i (j + 1) = 0)
    (hV : ∀ j < N, ∀ i, i + 1 < N → b i j ≠ b (i + 1) j → V (i + 1) j = 0) :
    total N (fun i j ↦ if b i j then curl H V i j else 0) = 0 := by
  -- Mask horizontal edges by the face below, vertical edges by the face to the left.
  let H' (i j : ℕ) : A := if b i (j - 1) then H i j else 0
  let V' (i j : ℕ) : A := if b (i - 1) j then V i j else 0
  calc
    total N (fun i j ↦ if b i j then curl H V i j else 0) = total N (curl H' V') := by
      apply total_congr
      intro i hi j hj
      have hh : H' i j = (if b i j then H i j else 0) :=
        mask_prev_eq (s := b i) (e := H i) (hH i hi) hj
      have hv : V' i j = (if b i j then V i j else 0) :=
        mask_prev_eq (s := fun k ↦ b k j) (e := fun k ↦ V k j) (hV j hj) hi
      simp only [curl]
      rw [hh, hv]
      cases hb : b i j <;> simp [H', V', hb]
    _ = 0 := by
      rw [sum_curl]
      simp only [H', V', Nat.zero_sub, sum_mask_zero hbottom, sum_mask_zero htop,
        sum_mask_zero hright, sum_mask_zero hleft, sub_self, add_zero]

end Topo16Grid
