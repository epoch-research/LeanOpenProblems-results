import Submission.Proof.SeedAmplifyTable

/-! Division-free bisector solve and proper-completion masks. Cartesian pairs
are indexed as in SeedAmplify (`false = x`, `true = y`). -/
namespace MateGate.Solve
noncomputable section
open Finset SeedAmplify
open scoped Classical
abbrev V (R : Type*) := Bool → R
abbrev first (i : Fin 3) : Fin 6 := ⟨2*i.val,by omega⟩
abbrev second (i : Fin 3) : Fin 6 := ⟨2*i.val+1,by omega⟩
def vec {R : Type*} (x y : R) : V R := fun b => if b then y else x
abbrev xy6 (v : Fin 6 → ℂ) := fun i => xy (v i)
abbrev xy3 (c : Fin 3 → ℂ) := fun i => xy (c i)
def cx (x : V ℝ) : ℂ := ⟨x false,x true⟩
@[simp] theorem xy_cx (x : V ℝ) : xy (cx x) = x := by funext b; cases b <;> rfl
@[simp] theorem cx_xy (z : ℂ) : cx (xy z)=z := rfl

variable {R : Type*} [CommRing R]
def sqdist (x y : V R) := (x false-y false)^2 + (x true-y true)^2
def norm2 (x : V R) := x false^2 + x true^2
/-- Twice the signed bisector determinant. -/
def den (c : Fin 3 → V R) := 2*((c 1 false-c 0 false)*(c 2 true-c 0 true)-(c 1 true-c 0 true)*(c 2 false-c 0 false))
def num (c : Fin 3 → V R) : V R := vec
  ((norm2 (c 1)-norm2 (c 0))*(c 2 true-c 0 true)-(norm2 (c 2)-norm2 (c 0))*(c 1 true-c 0 true))
  ((c 1 false-c 0 false)*(norm2 (c 2)-norm2 (c 0))-(c 2 false-c 0 false)*(norm2 (c 1)-norm2 (c 0)))

def gap (c : Fin 3 → V R) (x : V R) := sqdist (num c) (fun b => den c*x b)
/-- A zero test: all three cleared unit equations must hold. -/
def defect (c : Fin 3 → V R) := ∑ i, (gap c (c i) - den c^2)^2
/-- A nonzero test: no computed pivot coincides with ANY of the six pins. -/
def avoid (v : Fin 6 → V R) (c : Fin 3 → V R) := ∏ j, gap c (v j)

/-- The two formal chord-center sheets, given the signed radical t with
`t²=(4-d)/d`, `d` the squared chord. No root extraction is in the chart. -/
def chord (half : R) (a b : V R) (t : R) : V R := vec
  (half*(a false+b false-(b true-a true)*t)) (half*(a true+b true+(b false-a false)*t))

variable {S : Type*} [CommRing S]
abbrev post {I : Type*} (f : R →+* S) (c : I → V R) := fun i b => f (c i b)
@[simp] theorem map_den (f : R →+* S) (c : Fin 3 → V R) : f (den c)=den (post f c) := by simp [den,map_ofNat]
@[simp] theorem map_num (f : R →+* S) (c : Fin 3 → V R) (b) : f (num c b)=num (post f c) b := by cases b <;> simp [num,norm2,vec]
@[simp] theorem map_gap (f : R →+* S) (c : Fin 3 → V R) (x) : f (gap c x)=gap (post f c) (f ∘ x) := by simp [gap,sqdist]
@[simp] theorem map_defect (f : R →+* S) (c : Fin 3 → V R) : f (defect c)=defect (post f c) := by simp [defect,Function.comp_def]
@[simp] theorem map_avoid (f : R →+* S) (v : Fin 6 → V R) (c) : f (avoid v c)=avoid (post f v) (post f c) := by simp [avoid,Function.comp_def]
@[simp] theorem map_chord (f : R →+* S) (half t : R) (a b : V R) (j) :
    f (chord half a b t j)=chord (f half) (f ∘ a) (f ∘ b) (f t) j := by cases j <;> simp [chord,vec]

theorem sqdist_eq (a b : ℂ) : sqdist (xy a) (xy b) = dist a b^2 := by
  rw [dist_eq_norm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; simp [sqdist,xy,sq]

theorem unit_iff (a b : ℂ) : dist a b=1 ↔ sqdist (xy a) (xy b)=1 := by
  rw [sqdist_eq]; constructor
  · intro e; simp [e]
  · intro e; nlinarith only [dist_nonneg (x := a) (y := b),e]

def radicand (a b : V ℝ) := (4-sqdist a b)/sqdist a b

private theorem solve_chord {K : Type*} [Field K] {u v X Y : K} (nz : u^2+v^2 ≠ 0) (ortho : X*u+Y*v=0)
    (norm : X^2+Y^2=4-(u^2+v^2)) : ∃ t : K, t^2=(4-(u^2+v^2))/(u^2+v^2) ∧ -v*t=X ∧ u*t=Y := by
  let t := (u*Y-v*X)/(u^2+v^2)
  have hx : -v*t=X := by dsimp [t]; field_simp; linear_combination -u*ortho
  have hy : u*t=Y := by dsimp [t]; field_simp; linear_combination -v*ortho
  refine ⟨t,(eq_div_iff nz).mpr ?_,hx,hy⟩
  calc t^2*(u^2+v^2) = (-v*t)^2+(u*t)^2 := by ring
       _ = _ := by rw [hx,hy,norm]

theorem param_chord {K : Type*} [Field K] [CharZero K] {a b z : V K} (ab : sqdist a b ≠ 0)
    (ha : sqdist z a=1) (hb : sqdist z b=1) : ∃ t : K,
    t^2=(4-sqdist a b)/sqdist a b ∧ chord (1/2) a b t=z := by
  let u := b false-a false; let v := b true-a true
  let X := 2*z false-a false-b false; let Y := 2*z true-a true-b true
  have eq : sqdist a b=u^2+v^2 := by dsimp [u,v,sqdist]; ring
  obtain ⟨t,h,hx,hy⟩ := solve_chord (eq ▸ ab) (X := X) (Y := Y)
    (by dsimp [X,Y,u,v]; dsimp [sqdist] at ha hb; linear_combination ha-hb)
    (by dsimp [X,Y,u,v]; dsimp [sqdist] at ha hb; linear_combination 2*ha+2*hb)
  refine ⟨t,by simpa only [eq] using h,?_⟩
  dsimp only [X,Y,u,v] at hx hy
  funext j; cases j <;> dsimp [chord,vec] <;> first | linear_combination hx/2 | linear_combination hy/2

theorem actual_chord {a b z : ℂ} (ab : a ≠ b) (ha : dist z a=1) (hb : dist z b=1) :
    ∃ t : ℝ, t^2=radicand (xy a) (xy b) ∧ chord (1/2) (xy a) (xy b) t=xy z :=
  param_chord (by rw [sqdist_eq]; exact pow_ne_zero _ (dist_ne_zero.mpr ab)) ((unit_iff ..).mp ha) ((unit_iff ..).mp hb)

/-- Both signs yield REAL centers, also for a zero radicand. -/
theorem chord_unit {a b : ℂ} (ab : a ≠ b) {t : ℝ} (h : t^2=radicand (xy a) (xy b)) :
    let z := cx (chord (1/2) (xy a) (xy b) t)
    dist z a=1 ∧ dist z b=1 := by
  have nz : sqdist (xy a) (xy b) ≠ 0 := by rw [sqdist_eq]; exact pow_ne_zero _ (dist_ne_zero.mpr ab)
  have ht := (eq_div_iff nz).mp h; dsimp [sqdist,xy] at ht
  constructor <;> apply (unit_iff ..).mpr <;> rw [xy_cx] <;> dsimp [sqdist,chord,vec,xy] <;> linear_combination ht/4
end
end MateGate.Solve
