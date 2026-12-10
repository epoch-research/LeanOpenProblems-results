import Submission.HamFlip104
import Submission.HamPartition104

/-! Configuration paths for the parity proof of finite ham-sandwich. -/

namespace Erdos104.Ham.Geometry

open Finset
open scoped Classical
open Erdos104.Ham.Partition (Vec GeneralPosition)

noncomputable section

variable {n : ℕ} {α : Type*}

/-- Determinant in row convention. -/
def minor (V : α → Vec (n+1)) (e : Fin (n+1) → α) : ℝ := (Matrix.of fun i j => V (e i) j).det

def detRow (V : α → Vec (n+1)) (t : Fin n → α) (x : α) : ℝ := minor V (Fin.snoc t x)

def isign (x : ℝ) : ℤ := if 0 < x then 1 else if x < 0 then -1 else 0

def orient (V : α → Vec (n+1)) (t : Fin n → α) (a : α) : ℤ := isign (detRow V t a)

def parity [Fintype α] (col : α → Fin n) (V : α → Vec (n+1)) : ℕ :=
  (Flip.balancedRain col (orient V)).card % 2

/-- Segment parameter in configuration space. -/
def seg (V W : α → Vec (n+1)) (s : ℝ) (a : α) (j : Fin (n+1)) : ℝ :=
  (1-s)*V a j + s*W a j

@[simp] theorem seg_zero (V W : α → Vec (n+1)) : seg V W 0 = V := by ext; simp [seg]
@[simp] theorem seg_one (V W : α → Vec (n+1)) : seg V W 1 = W := by ext; simp [seg]

def tupleSet {d : ℕ} [DecidableEq α] (e : Fin d → α) : Finset α := univ.image e

def singular [DecidableEq α] (V : α → Vec (n+1)) (H : Finset α) : Prop :=
  ∃ e : Fin (n+1) → α, Function.Injective e ∧ tupleSet e = H ∧ minor V e = 0

/-- A segment crosses determinant hyperplanes only one at a time, with affine determinant tests. -/
structure IsGoodSegment [DecidableEq α] (V W : α → Vec (n+1)) : Prop where
  gp₀ : GeneralPosition V
  gp₁ : GeneralPosition W
  affineMinor : ∀ e : Fin (n+1) → α, Function.Injective e → ∀ s : ℝ,
    minor (seg V W s) e = (1-s) * minor V e + s * minor W e
  simple : ∀ s ∈ Set.Icc (0:ℝ) 1, {H : Finset α | singular (seg V W s) H}.Subsingleton

lemma minor_ne (V : α → Vec (n+1)) (hv : GeneralPosition V) (e : Fin (n+1) → α)
    (he : Function.Injective e) : minor V e ≠ 0 := by
  let M := Matrix.of fun i j => V (e i) j
  have h : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp (hv e he)
  exact (M.isUnit_iff_isUnit_det.mp h).ne_zero

lemma tupleSet_snoc [DecidableEq α] (t : Fin n → α) (a : α) :
    tupleSet (Fin.snoc t a) = insert a (Flip.chosen t) := by
  ext b
  simp only [tupleSet, Flip.chosen, mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨j,rfl⟩; cases j using Fin.lastCases <;> simp
  · rintro (rfl|⟨j,rfl⟩)
    · exact ⟨Fin.last _, Fin.snoc_last ..⟩
    · exact ⟨j.castSucc, Fin.snoc_castSucc ..⟩

lemma rainbow_inj {col : α → Fin n} {t : Fin n → α} (h : Flip.Rainbow col t) : Function.Injective t :=
  Function.LeftInverse.injective (show Function.LeftInverse col t from h)

lemma snoc_inj [DecidableEq α] {t : Fin n → α} {a : α} (ht : Function.Injective t)
    (ha : a ∉ Flip.chosen t) : Function.Injective (Fin.snoc t a) := by
  let e : Fin n ↪ α := ⟨t,ht⟩
  have h : a ∉ Set.range e := by simpa [e,Flip.chosen] using ha
  exact (Fin.Embedding.snoc e h).injective

lemma detRow_selected [DecidableEq α] {V : α → Vec (n+1)} {t : Fin n → α} {a : α}
    (ha : a ∈ Flip.chosen t) : detRow V t a = 0 := by
  obtain ⟨j,_,hj⟩ := mem_image.mp ha
  apply Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last j)
  change V ((Fin.snoc t a : Fin (n+1) → α) j.castSucc) = V ((Fin.snoc t a : Fin (n+1) → α) (Fin.last n))
  simp [hj]

end
end Erdos104.Ham.Geometry
