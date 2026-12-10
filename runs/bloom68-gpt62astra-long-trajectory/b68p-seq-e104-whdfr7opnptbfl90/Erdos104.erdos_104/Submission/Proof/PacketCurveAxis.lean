import Submission.Proof.PacketPlanePhysical

/-! # The affine isotropic graph is a genuine physical mirror
The conjugation below acts on the actual complex numbers, not on the
Laurent chart. Uniqueness is at the nonconstant decoration, not at a finite
sample of conveniently chosen points. -/
namespace Audit104.PacketCurve
noncomputable section
open scoped ComplexConjugate
variable {k : Subfield ℂ} {c : ℂ}

structure Axis (k : Subfield ℂ) (c : ℂ) where
  m : k
  n : k
  nz : m ≠ 0
  graph : conj c=(m:ℂ)*c+n

namespace Axis
variable (A : Axis k c)

def mirror (z : ℂ) := (conj z-(A.n:ℂ))/(A.m:ℂ)

theorem slope_ne : (A.m:ℂ)≠0 := Subtype.coe_injective.ne A.nz

theorem fixed : A.mirror c=c := (div_eq_iff A.slope_ne).mpr (by linear_combination A.graph)

theorem unique (nc : c∉k) (B : Axis k c) : A=B := by
  have m : A.m=B.m := by
    by_contra n
    have e : c=((B.n-A.n)/(A.m-B.m):k) := by
      change c=((B.n:ℂ)-A.n)/((A.m:ℂ)-B.m)
      apply (eq_div_iff (sub_ne_zero.mpr (Subtype.val_injective.ne n))).mpr; linear_combination B.graph - A.graph
    exact nc (e ▸ ((B.n-A.n)/(A.m-B.m)).2)
  have n : A.n=B.n := Subtype.ext (by have h := A.graph.symm.trans B.graph; rw [m] at h; exact add_left_cancel h)
  cases A; cases B; cases m; cases n; rfl

theorem unit_slope (stab : ∀ z∈k, conj z∈k) (nc : c∉k) : ‖(A.m:ℂ)‖=1 := by
  have eq := congrArg (starRingEnd ℂ) A.graph
  simp only [map_add,map_mul,RCLike.conj_conj] at eq
  rw [A.graph] at eq
  have unit : conj (A.m:ℂ)*(A.m:ℂ)=1 := by
    by_contra h
    have ec : c=(conj (A.m:ℂ)*(A.n:ℂ)+conj (A.n:ℂ))/(1-conj (A.m:ℂ)*(A.m:ℂ)) :=
      (eq_div_iff (sub_ne_zero.mpr (fun e ↦ h e.symm))).mpr (by linear_combination eq)
    exact nc (ec ▸ k.div_mem (k.add_mem (k.mul_mem (stab _ A.m.2) A.n.2) (stab _ A.n.2))
      (k.sub_mem k.one_mem (k.mul_mem (stab _ A.m.2) A.m.2)))
  have h : ‖(A.m:ℂ)‖*‖(A.m:ℂ)‖=1 := calc
    _ = ‖conj (A.m:ℂ)*(A.m:ℂ)‖ := by rw [norm_mul,Complex.norm_conj]
    _ = 1 := by rw [unit,norm_one]
  nlinarith [norm_nonneg (A.m:ℂ)]

theorem sub_mirror (z w : ℂ) : A.mirror z-A.mirror w=conj (z-w)/(A.m:ℂ) := by
  simp only [mirror,map_sub,div_eq_mul_inv]; ring

theorem isometry (hm : ‖(A.m:ℂ)‖=1) (z w : ℂ) : ‖A.mirror z-A.mirror w‖ = ‖z-w‖ := by
  rw [A.sub_mirror,norm_div,Complex.norm_conj,hm,div_one]

/-- Reflection in the straight line `c+ℝd`. In `d`-coordinates it is
ordinary complex conjugation (not the reciprocal circle involution). -/
theorem line (hm : ‖(A.m:ℂ)‖=1) : ∃ d : ℂ, d≠0 ∧ ∀ z : ℂ,
    A.mirror (c+d*z)=c+d*conj z := by
  have unit : (A.m:ℂ)*conj (A.m:ℂ)=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hm]; norm_num
  have dir : ∃ d : ℂ, d≠0 ∧ conj d=(A.m:ℂ)*d := by
    by_cases h : (A.m:ℂ) = -1
    · exact ⟨Complex.I,Complex.I_ne_zero,by rw [h,Complex.conj_I,neg_one_mul]⟩
    · refine ⟨1+conj (A.m:ℂ),?_,?_⟩
      · intro e; have eq := congrArg (starRingEnd ℂ) e; simp only [map_add,map_one,map_zero,RCLike.conj_conj] at eq
        exact h (by linear_combination eq)
      · simp only [map_add,map_one,RCLike.conj_conj]; linear_combination -unit
  obtain ⟨d,dn,hd⟩ := dir; refine ⟨d,dn,fun z ↦ ?_⟩
  apply (div_eq_iff A.slope_ne).mpr; rw [map_add,map_mul,A.graph,hd]; ring

theorem involution (hm : ‖(A.m:ℂ)‖=1) (z : ℂ) : A.mirror (A.mirror z)=z := by
  obtain ⟨d,dn,hd⟩ := A.line hm
  have e : c+d*((z-c)/d)=z := by rw [mul_div_cancel₀ _ dn]; abel
  conv_lhs => rw [← e,hd,hd,RCLike.conj_conj]
  exact e

end Axis
end
end Audit104.PacketCurve
