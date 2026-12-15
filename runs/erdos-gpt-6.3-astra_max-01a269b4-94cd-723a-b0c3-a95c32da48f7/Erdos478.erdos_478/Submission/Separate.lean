import Submission.Mixed

/-!
# Identifying the base edge of a non-separated pair

The normalized linear correction determines a difference of squares. The pole
equality makes the difference of the two quantities being squared an *integer*,
so a spacing argument recovers the longer gap and the left extension length.
-/
namespace Erdos478.Shape
noncomputable section
open Finset Matrix
variable {K : Type*} [Field K] {a b : Shape} {D N p : ℕ}

lemma separate_strict [IsAlgClosed K] [CharP K p] (ha : a.ok D N) (hb : b.ok D N)
    (hp : D < p) (hN : D^4*N^2 ≤ p) (hs : a.h < a.d) (hs' : b.h < b.d)
    (hn : ¬ compatible a b) : separate K a b := by
  classical
  have : NeZero (a.h:K) := ⟨char_small ha.1 (hs.trans (ha.2.2.1.trans_lt hp))⟩
  have : NeZero (b.h:K) := ⟨char_small hb.1 (hs'.trans (hb.2.2.1.trans_lt hp))⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K a.h
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K b.h
  let v : Fin a.h → K := fun r => ζ^r.val
  let w : Fin b.h → K := fun r => ξ^r.val
  let B := fun r : Fin a.h × Fin b.h => (v r.1,w r.2)
  have hr : ∀ r, system a b 0 (B r) := by
    intro r
    simp [system, B,v,w,fibre,zero_pow ha.1.ne',zero_pow hb.1.ne',
      zero_pow (ha.1.trans hs).ne',zero_pow (hb.1.trans hs').ne',branch_pow hζ,branch_pow hξ]
  have hv : Function.Injective v := fun r s e => Fin.ext (hζ.pow_inj r.isLt s.isLt e)
  have hw : Function.Injective w := fun r s e => Fin.ext (hξ.pow_inj r.isLt s.isLt e)
  have hm : (Matrix.of fun r s => vectors a b 0 (B s) r) =
      Matrix.kronecker (vandermonde v)ᵀ (vandermonde w)ᵀ := by
    ext ⟨r,s⟩ ⟨i,j⟩
    simp [vectors, B, zero_pow ha.1.ne',zero_pow hb.1.ne',zero_pow (ha.1.trans hs).ne',
      zero_pow (hb.1.trans hs').ne',vandermonde_apply]
  have hd : (Matrix.of fun r s => vectors a b 0 (B s) r).det ≠ 0 := by
    rw [hm, Matrix.kronecker, det_kronecker, det_transpose, det_transpose]
    exact mul_ne_zero (pow_ne_zero _ (det_vandermonde_ne_zero_iff.mpr hv))
      (pow_ne_zero _ (det_vandermonde_ne_zero_iff.mpr hw))
  obtain ⟨_,hf⟩ := cmp_act (K := K) ha hb
  obtain ⟨T,_,hT⟩ := hf.zero_set B hr hd (fun r => cmp_ne ha hb hs hs' hN hn
    (branch_pow hζ r.1) (branch_pow hξ r.2))
  refine ⟨insert 0 (T.image fun t => (t^(a.h*b.h))⁻¹),?_⟩
  rintro x ⟨y,z,h₁,h₂,h₃⟩
  by_cases hx : x = 0
  · exact hx.symm ▸ mem_insert_self _ _
  have hpos := Nat.mul_pos ha.1 hb.1
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ hpos
  have ht' : t ≠ 0 := by
    intro ht0
    simp [ht0,zero_pow hpos.ne'] at ht
    exact hx ht.symm
  have he : t^(a.h*b.h)*x = 1 := by rw [ht,inv_mul_cancel₀ hx]
  have hA : (t^b.h)^a.h * x = 1 := by rwa [←pow_mul,Nat.mul_comm]
  have hB : (t^a.h)^b.h * x = 1 := by rwa [←pow_mul]
  let q := ((t^b.h)^a.d*y,(t^a.h)^b.d*z)
  have hq : system a b t q :=
    ⟨(scale_curve (pow_ne_zero _ ht') hA h₁).1,(scale_curve (pow_ne_zero _ ht') hB h₂).1⟩
  refine mem_insert_of_mem (mem_image.mpr ⟨t, hT t q hq ?_ ?_,by simp [ht]⟩)
  · intro h
    have := congrFun h (⟨0,ha.1⟩,⟨0,hb.1⟩)
    simp [vectors] at this
  · refine cmp_zero ht' hs.le hs'.le hq (r := ratio a.par x y) ?_ ?_
    · rw [Nat.mul_comm a.order,pow_mul]; exact scale_ratio a.d a.par y hA
    · rw [Nat.mul_comm b.order,pow_mul,h₃]; exact scale_ratio b.d b.par z hB

private lemma squares {X Y s v d e D : ℤ} (hv : 0 < v) (hd : 0 ≤ d) (hd' : d ≤ D)
    (he : 0 ≤ e) (he' : e ≤ D) (hx : D^2*v < X) (hy : D^2*v < Y)
    (h₁ : X-Y = s*v) (h₂ : X^2-Y^2 = (d^2-e^2)*v^2) : d = e ∧ s = 0 := by
  have hh : s*(X+Y) = (d^2-e^2)*v := by
    apply mul_right_cancel₀ hv.ne'
    linear_combination h₂ - (X+Y)*h₁
  have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hd' 2) hv.le
  have hr := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he he' 2) hv.le
  have hp : 0 < X+Y := by linarith [show 0 ≤ D^2*v by positivity]
  have hs : s = 0 := by
    rcases lt_trichotomy s 0 with h|h|h
    · have := mul_le_mul_of_nonneg_right (show s ≤ -1 by omega) hp.le
      linarith [show 0 ≤ d^2*v by positivity]
    · exact h
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ s by omega) hp.le
      linarith [show 0 ≤ e^2*v by positivity]
  rw [hs,zero_mul] at hh
  have := sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hv.ne')
  exact ⟨by nlinarith,hs⟩

private lemma size {g : ℕ} (ha : a.ok D N) (hg : 0 < g) :
    (D:ℤ)^2*(a.h*g) < (2*(a.d:ℤ)*a.k-a.d*a.h)*g := by
  have hd : (a.h:ℤ) ≤ a.d := by exact_mod_cast ha.2.1
  have hh : 0 < (a.h:ℤ) := by exact_mod_cast ha.1
  have hh' : (a.h:ℤ) ≤ (D:ℤ)^2 := by
    exact_mod_cast (ha.2.1.trans ha.2.2.1).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hk : 4*(D:ℤ)^2 < a.k := by exact_mod_cast ha.2.2.2.2.2
  rw [← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  nlinarith [mul_lt_mul_of_pos_right (show (D:ℤ)^2 < 2*a.k-(a.h:ℤ) by linarith) hh,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ 2*(a.k:ℤ)-a.h by linarith)]

theorem compatible_base (ha : a.ok D N) (hb : b.ok D N) (h : compatible a b) :
    a.d = b.d ∧ a.i = b.i := by
  have hak : a.h ≤ a.k := by
    have := ha.2.1.trans ha.2.2.1
    have := ha.2.2.2.2.2
    have := Nat.le_self_pow (by decide : 2 ≠ 0) D
    omega
  have hbk : b.h ≤ b.k := by
    have := hb.2.1.trans hb.2.2.1
    have := hb.2.2.2.2.2
    have := Nat.le_self_pow (by decide : 2 ≠ 0) D
    omega
  have hp := congrArg (Nat.cast : ℕ → ℤ) h.1
  have hc := congrArg (Nat.cast : ℕ → ℤ) h.2
  unfold order pole at hp
  unfold leading at hc
  push_cast [hak,hbk] at hp hc
  have hh : 0 < (a.h:ℤ) := by exact_mod_cast ha.1
  have hg : 0 < (b.h:ℤ) := by exact_mod_cast hb.1
  have hy := size hb ha.1
  rw [mul_comm (b.h:ℤ) (a.h:ℤ)] at hy
  have h₁ := squares (s := 2*((b.i:ℤ)-a.i)+b.d-a.d) (mul_pos hh hg)
    (Int.natCast_nonneg a.d) (by exact_mod_cast ha.2.2.1 : (a.d:ℤ) ≤ D)
    (Int.natCast_nonneg b.d) (by exact_mod_cast hb.2.2.1 : (b.d:ℤ) ≤ D)
    (size ha hb.1) hy (by linear_combination 2*hp) (by linear_combination 4*hc)
  omega

end
end Erdos478.Shape
