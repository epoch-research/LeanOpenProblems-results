import Submission.E101.Additive.PivotPatch
import Submission.E101.Additive.PivotSignals

/-! Instantiate the finite gluing and the local rank argument on the actual
three-state array. Equalities used below are equalities of physical packet
starts. No genericity of an *infinitesimal change of the starts* is used. -/
noncomputable section
open scoped Classical
namespace E101.Terminal.Pivot
open Role Filter Set Topology
variable {S : Finset ℝ}

def leftStart (s : Triple S → ℝ) (h : ℝ) (a l) := s a + offset a l*h
def rightStart (t : Triple S → ℝ) (h : ℝ) (b l) := t b - offset b l*h

def grid (z : ℝ) (h : Factor → ℝ) (u : ℝ) (s t : Triple S → ℝ) (i : Occ S) : Point ℝ :=
  ⟨z,h,leftStart s u i.1 i.2.2,rightStart t u i.2.1 i.2.2⟩

private theorem left_next (s : Triple S → ℝ) (h a l) :
    leftStart s h a (next l) = leftStart s h a l + signal a l*h := by simp only [leftStart,offset_step]; ring
private theorem right_next (t : Triple S → ℝ) (h b l) :
    rightStart t h b (next l) = rightStart t h b l - signal b l*h := by simp only [rightStart,offset_step]; ring

section
variable {z : ℝ} {h : Factor → ℝ} {u : ℝ} {s t : Triple S → ℝ}
local notation "P" => grid z h u s t

private theorem private_eq (w : compatible P) {i j r} (hs : Shared (P i) (P j) r) (k) :
    privateW (P i) r k (w.val i) = privateW (P j) r k (w.val j) := by
  have e := congrArg (fun Q => block Q 0 k) (w.property i j r hs); simpa only [base_block] using e

/-- One shared A hop and one shared B hop suffice to compare to the zero
triple at state zero, including for the defect and every generator column. -/
theorem grid_common (zS : 0 ∈ S) (w : compatible P) (c : Fin 21) (hc : 3 ≤ c.val) (i : Occ S) :
    common c (w.val i) = common c (w.val (zeroTrip zS,zeroTrip zS,0)) := by
  let O := zeroTrip zS
  obtain ⟨a,b,l⟩ := i
  have eqn {i j r} (hs : Shared (P i) (P j) r) : common c (w.val i) = common c (w.val j) := by
    simpa only [params,LinearMap.pi_apply,if_neg (not_lt.mpr hc)] using congrFun (w.property i j r hs) c
  trans common c (w.val (a,O,l))
  · exact eqn (r := A) ⟨rfl,rfl,rfl⟩
  · apply eqn (r := B); refine ⟨rfl,rfl,?_⟩
    simp [start,Point.eval,grid,rightStart,O,offset_zero]

theorem grid_pinned (hz : z ≠ 0) (h1 : z ≠ 1) (hu : u ≠ 0) (zS : 0 ∈ S)
    (symm : ∀ x ∈ S, -x ∈ S) (kill : Kills z S) : Pinned P := by
  intro w i
  let O := zeroTrip zS
  let ref : Occ S := (O,O,0)
  have killed (k : Fin 3) : defect (P ref) k (w.val ref) = 0 := by
    let H := defect (P ref) k (w.val ref)
    let L (a : Triple S) (l : Fin 3) := wa k (w.val (a,O,l))
    let R (b : Triple S) (l : Fin 3) := wb k (w.val (O,b,l))
    have la (a b l) : wa k (w.val (a,b,l)) = L a l := private_eq w (i := (a,b,l)) (j := (a,O,l)) (r := A) ⟨rfl,rfl,rfl⟩ k
    have rb (a b l) : wb k (w.val (a,b,l)) = R b l := private_eq w (i := (a,b,l)) (j := (O,b,l)) (r := B) ⟨rfl,rfl,rfl⟩ k
    have hd (j : Occ S) : defect (P j) k (w.val j) = H := by
      fin_cases k <;> simp [defect,H,den,grid,grid_common zS w _ (by decide : 3 ≤ (19:Fin 21).val) j,
        grid_common zS w _ (by decide : 3 ≤ (20:Fin 21).val) j, grid_common zS w _ (by decide : 3 ≤ (18:Fin 21).val) j,ref,O]
    have oc (a b l) : privateW (P (a,b,l)) C k (w.val (a,b,l)) = L a l+R b l := by simp [privateW,la,rb]
    have od (a b l) : privateW (P (a,b,l)) D k (w.val (a,b,l)) = L a l+z*R b l+rightStart t u b l*H := by
      simp only [privateW,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,la,rb,hd]; rfl
    have pin : u*H=0 := by
      apply cyclic_pin zS symm kill L R
      · intro a l e
        apply private_eq w (r := A) (i := (a,O,next l)) (j := (a,O,l)) _ k
        exact ⟨rfl,rfl,show leftStart s u a (next l)=leftStart s u a l by rw [left_next,e]; ring⟩
      · intro a b l e
        have hs : Shared (P (a,b,next l)) (P (a,b,l)) C := by
          refine ⟨rfl,rfl,?_⟩; change leftStart s u a (next l)+rightStart t u b (next l) = _
          rw [left_next,right_next,e]; change _ = leftStart s u a l+rightStart t u b l; ring
        have eqn := private_eq w hs k; rw [oc,oc] at eqn; linarith
      · intro a b l e
        have hs : Shared (P (a,b,next l)) (P (a,b,l)) D := by
          refine ⟨rfl,rfl,?_⟩; change leftStart s u a (next l)+z*rightStart t u b (next l) = _
          rw [left_next,right_next,e]; change _ = leftStart s u a l+z*rightStart t u b l; ring
        have eqn := private_eq w hs k; rw [od,od,right_next] at eqn; linear_combination eqn
    exact (mul_eq_zero.mp pin).resolve_left hu
  have non : den (P ref) ≠ 0 := mul_ne_zero hz (sub_ne_zero.mpr h1)
  have f := killed 0; have g := killed 1; have k := killed 2
  change den (P ref) * -common 19 (w.val ref) = 0 at f
  change den (P ref) * -common 20 (w.val ref) = 0 at g
  change den (P ref) * common 18 (w.val ref) = 0 at k
  have H (c : Fin 21) (hc : 3 ≤ c.val) : common c (w.val i) = common c (w.val ref) := grid_common zS w c hc i
  exact ⟨(H 18 (by decide)).trans ((mul_eq_zero.mp k).resolve_left non),
    (H 19 (by decide)).trans (neg_eq_zero.mp ((mul_eq_zero.mp f).resolve_left non)),
    (H 20 (by decide)).trans (neg_eq_zero.mp ((mul_eq_zero.mp g).resolve_left non))⟩

end
end E101.Terminal.Pivot
