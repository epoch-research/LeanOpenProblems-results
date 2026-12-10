import Submission.LowerSlope

/-! A slope block is reconstructed by integral polynomial operations, using one
extra variable for the inverse of the determinant on an actual realization. -/
namespace E571.Lower
open Finset
noncomputable section

variable {B R K : Type} [Fintype B] [CommRing R] [CommRing K] {e H a : ℕ}

def blockMatrix (h : Fin (H+1)) (x : Fin e → B → R) : Matrix (Fin e) (Fin e) R :=
  Matrix.vandermonde (fun i ↦ project h.val (x i))

def residual (h : Fin (H+1)) (x : Fin e → B → R) (y : Fin e → R)
    (v : Fin H → Fin e → R) (i : Fin e) : R :=
  y i - ∑ k : Fin H, ∑ l : Fin e, project (h.succAbove k).val (x i) ^ l.val * v k l

/-- The full list of slope blocks, reconstructed from all but block `h`. -/
def recover (h : Fin (H+1)) (x : Fin e → B → R) (y : Fin e → R)
    (v : Fin H → Fin e → R) (w : R) : Fin (H+1) → Fin e → R :=
  h.insertNth (α := fun _ ↦ Fin e → R)
    (w • (blockMatrix h x).adjugate.mulVec (residual h x y v)) v

theorem map_recover (f : R →+* K) (h : Fin (H+1)) (x : Fin e → B → R)
    (y : Fin e → R) (v : Fin H → Fin e → R) (w : R) :
    ∀ k l, f (recover h x y v w k l) =
      recover h (fun i j ↦ f (x i j)) (f ∘ y) (fun g m ↦ f (v g m)) (f w) k l := by
  let x' := fun i j ↦ f (x i j)
  have hA : (blockMatrix h x).map f = blockMatrix h x' := by
    ext i j
    simp [blockMatrix, Matrix.vandermonde_apply, project, x']
  have hadj : (blockMatrix h x).adjugate.map f = (blockMatrix h x').adjugate := by
    simpa only [RingHom.mapMatrix_apply, hA] using f.map_adjugate (blockMatrix h x)
  have hres : f ∘ residual h x y v = residual h x' (f ∘ y) (fun g m ↦ f (v g m)) := by
    funext i
    simp [residual, project, x']
  rw [Fin.forall_iff_succAbove h]
  constructor
  · intro l
    simp only [recover, Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul,
      map_mul, f.map_mulVec, hadj, hres, x']
  · intro k l
    simp only [recover, Fin.insertNth_apply_succAbove]

variable {L : Type} [Field L]

theorem recover_eq (h : Fin (H+1)) (x : Fin e → B → L) (y : Fin e → L)
    (c : Coef a H e → L) (j : Fin a) (hy : ∀ i, y i = value c (x i) j)
    (w : L) (hw : w * (blockMatrix h x).det = 1) :
    recover h x y (fun k l ↦ c (j,h.succAbove k,l)) w = fun k l ↦ c (j,k,l) := by
  have hr : residual h x y (fun k l ↦ c (j,h.succAbove k,l)) =
      (blockMatrix h x).mulVec (fun l ↦ c (j,h,l)) := by
    funext i
    rw [residual, hy, value, Fin.sum_univ_succAbove _ h, add_sub_cancel_right]
    rfl
  rw [recover, hr, RootedPowerEliminant.pivot_recovery _ _ _ hw]
  exact Fin.insertNth_self_removeNth h (fun k l ↦ c (j,k,l))

end
end E571.Lower
