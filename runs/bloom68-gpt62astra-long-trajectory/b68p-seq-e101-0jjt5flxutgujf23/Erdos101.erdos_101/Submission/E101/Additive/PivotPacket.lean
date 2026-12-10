import Submission.E101.Additive.PivotPhysical

/-! Two readings per named wire are actual projective normal coordinates.
This module identifies the entire single-packet kernel, not only a lower
bound for an unrelated evaluation matrix. -/
noncomputable section
namespace E101.Terminal.Pivot
open Role Matrix
abbrev Raw := Fin 21 → ℝ
abbrev Vec := Fin 3 → ℝ

def den (p : Point ℝ) := p.z*(p.z-1)
def nrm (v : Vec) (X Y : ℝ) := v 2-X*v 0-Y*v 1
def block (Q : Raw) (n : Nat) : Vec := fun k => Q (Fin.ofNat 21 (3*n+k.val))
def read (p : Point ℝ) (r) (j : Slot r) (X Y : Expr) (Q : Raw) :=
  ∑ c, p.eval (reading r j X Y c)*Q c

/-- The matrix recipes are exactly formula (1). Its physical `(τ,u,v)` is
`den p • block Q 6` and `c = Q 20 − z*Q 19`. -/
theorem read_eq (p : Point ℝ) (r) (j : Slot r) (X Y : Expr) (Q : Raw) :
    read p r j X Y Q = nrm (block Q 0) (p.eval X) (p.eval Y) +
      sum5 (fun f => p.eval (phi r j f)*nrm (block Q (f.val+1)) (p.eval X) (p.eval Y)) +
      den p*(Q 18+Q 19*p.eval X+Q 20*p.eval Y)*(p.eval (derivKey r j)-p.eval (dq r)*p.eval Y) +
      (Q 20-p.z*Q 19)*(p.eval (pWire r)*p.eval X^2-p.eval (qWire r)*p.eval Y^2) := by
  simp [read,Fin.sum_univ_succ,reading,nrm,block,sum5,den,Point.eval,Fin.ofNat]; ring

def endIdx {r} (j : Slot r) (k : Fin 2) : Fin (2*r.count) := ⟨2*j.val+k.val, by omega⟩
def atWire (p : Point ℝ) (r) (j : Slot r) (w : Expr) (Q : Raw) :=
  let v := chart r (level r j) w
  read p r j v.1 v.2 Q

theorem packet_end (p : Point ℝ) (r) (j : Slot r) (k : Fin 2) (Q : Raw) :
    (matrix p (packet r)).mulVec Q (endIdx j k) = atWire p r j (if k=0 then 0 else 1) Q := by
  have h : (⟨(endIdx j k).val/2,by have := (endIdx j k).isLt; omega⟩ : Slot r) = j := Fin.ext (by dsimp [endIdx]; omega)
  have m : (endIdx j k).val%2=0 ↔ k=0 := by change (2*j.val+k.val)%2=0 ↔ k=0; omega
  simp only [matrix,mulVec,dotProduct,packet,packetAt,h,m,atWire,level,read]

theorem atWire_affine (p : Point ℝ) (r) (j : Slot r) (w : Expr) (Q : Raw) :
    atWire p r j w Q = (1-p.eval w)*atWire p r j 0 Q + p.eval w*atWire p r j 1 Q := by
  simp only [atWire,read,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro c _
  cases r <;> simp +decide [chart,qWire,pWire,dq,reading] <;>
    split_ifs <;> simp [Point.eval] <;> ring

def scale (p : Point ℝ) (r : Role) (c : Fin 21) : ℝ :=
  if c=0 then p.eval (pWire r) else if c=1 then p.eval (qWire r) else if c=2 then p.eval (start r)
  else if c.val<18 ∧ c.val%3=2 then p.h (Fin.ofNat 5 (c.val/3-1)) else 0

@[simp] theorem scale_gauge (p : Point ℝ) (r : Role) : scale p r 14 = p.h 3 := rfl

theorem scale_zero (p : Point ℝ) (r) : (matrix p (packet r)).mulVec (scale p r) = 0 := by
  funext i
  let j : Slot r := ⟨i.val/2,by omega⟩
  let k : Fin 2 := ⟨i.val%2,Nat.mod_lt _ (by decide)⟩
  have hi : endIdx j k = i := Fin.ext (by dsimp [j,k,endIdx]; omega)
  rw [← hi,packet_end]; change atWire .. = (0:ℝ)
  unfold atWire; rw [read_eq]
  generalize (if k=0 then (0:Expr) else 1) = w
  cases r <;> simp +decide [nrm,block,scale,chart,qWire,pWire,dq,level,levelAt,sum5,Point.eval,
    Fin.ofNat] <;> ring

theorem packet_kernel {p : Point ℝ} (h : Regular p) (r) :
    (matrix p (packet r)).mulVecLin.ker = Submodule.span ℝ {scale p r} := by
  have non : scale p r ≠ 0 := fun e => h.h4 (congrFun e 14)
  have le : Submodule.span ℝ {scale p r} ≤ (matrix p (packet r)).mulVecLin.ker :=
    Submodule.span_le.mpr (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact scale_zero p r)
  have hr := (matrix p (packet r)).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hr
  have hrank := h.packetRank r
  change 20 ≤ Module.finrank ℝ _ at hrank
  apply (Submodule.eq_of_le_of_finrank_le le ?_).symm
  rw [finrank_span_singleton non]; omega

theorem packet_rank {p : Point ℝ} (h : Regular p) (r) : (matrix p (packet r)).rank = 20 := by
  have H := (matrix p (packet r)).mulVecLin.finrank_range_add_finrank_ker
  rw [packet_kernel h,finrank_span_singleton (show scale p r ≠ 0 from fun e => h.h4 (congrFun e 14)),
    Module.finrank_fin_fun] at H
  unfold Matrix.rank; omega

/-- Fixing `(G₄)₃` makes the private vector, *all* generator velocities and
the three defect coordinates recoverable from just this one packet. -/
theorem packet_unique {p : Point ℝ} (h : Regular p) (r) {U V : Raw} (g : U 14 = V 14)
    (he : (matrix p (packet r)).mulVec U = (matrix p (packet r)).mulVec V) : U = V := by
  have hk : U-V ∈ (matrix p (packet r)).mulVecLin.ker := by
    change (matrix p (packet r)).mulVecLin (U-V) = 0; rw [map_sub,sub_eq_zero]; exact he
  rw [packet_kernel h,Submodule.mem_span_singleton] at hk
  obtain ⟨a,e⟩ := hk
  have e0 := congrFun e 14
  change a * p.h 3 = U 14-V 14 at e0
  have za : a=0 := (mul_eq_zero.mp (e0.trans (sub_eq_zero.mpr g))).resolve_right h.h4
  exact sub_eq_zero.mp (e.symm.trans (by rw [za,zero_smul]))

end E101.Terminal.Pivot
