import Mathlib

/-!
# Half-open integer rectangles and forward-edge bills

`R.cells` indexes unit cells by their lower left corners. `R.vertices` includes
both upper edges. `R.scale h` interprets the endpoints of `R` as tile indices;
its mass is exactly the sum of the tile masses. All coordinates are natural
numbers (absolute coordinates on the padded board). Endpoints are exclusive for
sums; no truncated subtraction is used to *place* a neighboring cell.
-/

namespace E101.RankBill
open Finset

/-- Absolute endpoints, in `(xLo,xHi,yLo,yHi)` order. Equal endpoints are
allowed; a reversed interval has neither cells nor vertices. -/
structure Rect where
  xLo : ℕ
  xHi : ℕ
  yLo : ℕ
  yHi : ℕ
  deriving DecidableEq, Repr

namespace Rect

def cells (R : Rect) : Finset (ℕ × ℕ) := Ico R.xLo R.xHi ×ˢ Ico R.yLo R.yHi

def vertices (R : Rect) : Finset (ℕ × ℕ) := Icc R.xLo R.xHi ×ˢ Icc R.yLo R.yHi

@[simp] theorem mem_cells {R : Rect} {z : ℕ × ℕ} : z ∈ R.cells ↔
    (R.xLo ≤ z.1 ∧ z.1 < R.xHi) ∧ (R.yLo ≤ z.2 ∧ z.2 < R.yHi) := by
  simp only [cells, mem_product, mem_Ico]

@[simp] theorem mem_vertices {R : Rect} {z : ℕ × ℕ} : z ∈ R.vertices ↔
    (R.xLo ≤ z.1 ∧ z.1 ≤ R.xHi) ∧ (R.yLo ≤ z.2 ∧ z.2 ≤ R.yHi) := by
  simp only [vertices, mem_product, mem_Icc]

theorem cells_subset_vertices (R : Rect) : R.cells ⊆ R.vertices := by
  intro z hz
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_cells.mp hz
  exact mem_vertices.mpr ⟨⟨h₁,h₂.le⟩,h₃,h₄.le⟩

@[simp] theorem card_cells (R : Rect) : R.cells.card = (R.xHi-R.xLo)*(R.yHi-R.yLo) := by
  simp [cells, Nat.card_Ico]

theorem cells_subset {R T : Rect} (hxl : T.xLo ≤ R.xLo) (hxr : R.xHi ≤ T.xHi)
    (hyl : T.yLo ≤ R.yLo) (hyr : R.yHi ≤ T.yHi) : R.cells ⊆ T.cells :=
  product_subset_product (Ico_subset_Ico hxl hxr) (Ico_subset_Ico hyl hyr)

theorem vertices_subset {R T : Rect} (hxl : T.xLo ≤ R.xLo) (hxr : R.xHi ≤ T.xHi)
    (hyl : T.yLo ≤ R.yLo) (hyr : R.yHi ≤ T.yHi) : R.vertices ⊆ T.vertices :=
  product_subset_product (Icc_subset_Icc hxl hxr) (Icc_subset_Icc hyl hyr)

def square (x y side : ℕ) : Rect := ⟨x,x+side,y,y+side⟩

/-- Dilate absolute endpoints, so disjoint half-open tile ranges stay disjoint. -/
def scale (R : Rect) (h : ℕ) : Rect := ⟨R.xLo*h,R.xHi*h,R.yLo*h,R.yHi*h⟩

/-- The whole aligned side-`h` tile, not clipped to the true rank domain. -/
def tile (h : ℕ) (a : ℕ × ℕ) : Rect := (square a.1 a.2 1).scale h

@[simp] theorem card_tile (h : ℕ) (a : ℕ × ℕ) : (tile h a).cells.card = h^2 := by
  simp [tile, square, scale, add_mul, sq]

/-- `z / h` in each coordinate gives its unique half-open tile. -/
theorem mem_tile {h : ℕ} (hh : 0 < h) {a z : ℕ × ℕ} :
    z ∈ (tile h a).cells ↔ (z.1 / h, z.2 / h) = a := by
  have one (x i : ℕ) : (i*h ≤ x ∧ x < (i+1)*h) ↔ x/h = i := by
    rw [Nat.div_eq_iff hh, add_mul, one_mul]; omega
  simp only [mem_cells, tile, square, scale, one, Prod.ext_iff]

variable {M : Type*} [AddCommMonoid M]

def mass (R : Rect) (w : ℕ × ℕ → M) : M := ∑ z ∈ R.cells, w z

theorem mass_cols (R : Rect) (w : ℕ × ℕ → M) :
    R.mass w = ∑ x ∈ Ico R.xLo R.xHi, ∑ y ∈ Ico R.yLo R.yHi, w (x,y) :=
  sum_product ..

theorem mass_rows (R : Rect) (w : ℕ × ℕ → M) :
    R.mass w = ∑ y ∈ Ico R.yLo R.yHi, ∑ x ∈ Ico R.xLo R.xHi, w (x,y) :=
  sum_product_right ..

theorem mass_add (R : Rect) (v w : ℕ × ℕ → M) :
    R.mass (fun z => v z + w z) = R.mass v + R.mass w := sum_add_distrib

theorem mass_mono [Preorder M] [AddLeftMono M] {R : Rect} {v w : ℕ × ℕ → M}
    (hw : ∀ z ∈ R.cells, v z ≤ w z) : R.mass v ≤ R.mass w := sum_le_sum hw

@[simp] theorem cast_mass (R : Rect) (w : ℕ × ℕ → ℕ) : ((R.mass w : ℕ) : ℝ) = R.mass (fun z => (w z : ℝ)) :=
  Nat.cast_sum ..

/-- Exact decomposition of a half-open integer interval into full aligned blocks. -/
theorem sum_Ico_blocks (f : ℕ → M) (h a b : ℕ) :
    ∑ x ∈ Ico (a*h) (b*h), f x = ∑ i ∈ Ico a b, ∑ x ∈ Ico (i*h) ((i+1)*h), f x := by
  induction b with
  | zero => simp
  | succ b ih =>
    by_cases hab : a ≤ b
    · rw [sum_Ico_succ_top hab, ← ih,
        sum_Ico_consecutive f (Nat.mul_le_mul_right h hab) (Nat.mul_le_mul_right h (Nat.le_succ b))]
    · have he : b+1 ≤ a := by omega
      simp only [Ico_eq_empty_of_le he, Ico_eq_empty_of_le (Nat.mul_le_mul_right h he), sum_empty]

/-- Sum the tile bills, with no duplicate boundary cells. -/
theorem mass_scale (R : Rect) (h : ℕ) (w : ℕ × ℕ → M) :
    (R.scale h).mass w = R.mass (fun a => (tile h a).mass w) := by
  simp only [mass_cols, scale, tile, square]
  rw [sum_Ico_blocks _ h R.xLo R.xHi]
  apply sum_congr rfl; intro i _
  simp_rw [sum_Ico_blocks (fun y => w (_,y)) h R.yLo R.yHi]
  rw [sum_comm]

end Rect

/-- The two nonnegative forward differences at a unit cell. The vertex `z+eᵢ`
need not itself be a *cell* of the summation rectangle. -/
def dx (c : ℕ × ℕ → ℕ) (z : ℕ × ℕ) : ℕ := c (z.1+1,z.2) - c z

def dy (c : ℕ × ℕ → ℕ) (z : ℕ × ℕ) : ℕ := c (z.1,z.2+1) - c z

def bill (c : ℕ × ℕ → ℕ) (z : ℕ × ℕ) : ℕ := dx c z + dy c z

/-- Telescoping in `ℕ`, also for an empty or reversed half-open interval. -/
theorem sum_steps {f : ℕ → ℕ} (hf : Monotone f) (a b : ℕ) :
    ∑ i ∈ Ico a b, (f (i+1) - f i) = f b - f a := by
  rcases le_total b a with h | h
  · simp [Ico_eq_empty_of_le h, Nat.sub_eq_zero_of_le (hf h)]
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact sum_range_tsub (f := fun x => f (a+x)) (fun _ _ hxy => hf (Nat.add_le_add_left hxy a)) l

theorem sum_dx {c : ℕ × ℕ → ℕ} (hc : Monotone c) (a b y : ℕ) :
    ∑ x ∈ Ico a b, dx c (x,y) = c (b,y) - c (a,y) :=
  sum_steps (f := fun x => c (x,y)) (fun _ _ h => hc ⟨h,le_rfl⟩) a b

theorem sum_dy {c : ℕ × ℕ → ℕ} (hc : Monotone c) (a b x : ℕ) :
    ∑ y ∈ Ico a b, dy c (x,y) = c (x,b) - c (x,a) :=
  sum_steps (f := fun y => c (x,y)) (fun _ _ h => hc ⟨le_rfl,h⟩) a b

/-- Exact rectangle bill: only the row-end and column-end increments remain. -/
theorem mass_bill_eq {c : ℕ × ℕ → ℕ} (hc : Monotone c) (R : Rect) : R.mass (bill c) =
    (∑ y ∈ Ico R.yLo R.yHi, (c (R.xHi,y) - c (R.xLo,y))) +
      ∑ x ∈ Ico R.xLo R.xHi, (c (x,R.yHi) - c (x,R.yLo)) := by
  change R.mass (fun z => dx c z + dy c z) = _
  rw [Rect.mass_add, Rect.mass_rows _ (dx c), Rect.mass_cols _ (dy c)]
  simp_rw [sum_dx hc, sum_dy hc]

theorem mass_bill_le {c : ℕ × ℕ → ℕ} (hc : Monotone c) {N : ℕ} (hN : ∀ z, c z ≤ N)
    (R : Rect) : R.mass (bill c) ≤ ((R.xHi-R.xLo) + (R.yHi-R.yLo))*N := by
  rw [mass_bill_eq hc]
  calc
    _ ≤ (∑ _ ∈ Ico R.yLo R.yHi, N) + ∑ _ ∈ Ico R.xLo R.xHi, N := add_le_add
      (sum_le_sum fun _ _ => (Nat.sub_le ..).trans (hN _))
      (sum_le_sum fun _ _ => (Nat.sub_le ..).trans (hN _))
    _ = _ := by simp [Nat.card_Ico, add_mul, add_comm]

/-- No power-of-two restriction is needed for the telescoping estimate. -/
theorem mass_square_bill_le {c : ℕ × ℕ → ℕ} (hc : Monotone c) {N : ℕ} (hN : ∀ z, c z ≤ N)
    (x y P : ℕ) : (Rect.square x y P).mass (bill c) ≤ 2 * P * N := by
  simpa [Rect.square, two_mul] using mass_bill_le hc hN (Rect.square x y P)

end E101.RankBill
