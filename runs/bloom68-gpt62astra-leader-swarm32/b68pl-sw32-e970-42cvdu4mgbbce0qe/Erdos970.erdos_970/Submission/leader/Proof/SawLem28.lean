import Submission.Proof.Saw28
/-! # Circular ramps and signed discontinuity tests -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
open scoped Classical
namespace Erdos970.Saw28
/-- Circle distance of fractional parts is dominated by the distance of any lifts. -/
theorem wheel_dist (x y : ℝ) (n : ℤ) :
    min |Int.fract x-Int.fract y| (1-|Int.fract x-Int.fract y|) ≤ |x-y-(n:ℝ)| := by
  let d := Int.fract x-Int.fract y
  let k := ⌊x⌋ - ⌊y⌋ - n
  have h : x-y-(n:ℝ) = d+(k:ℝ) := by dsimp only [d,k,Int.fract]; push_cast; ring
  rw [h]; change min |d| (1-|d|) ≤ _
  by_cases hk : k=0
  · rw [hk,Int.cast_zero,add_zero]; exact min_le_left ..
  apply (min_le_right ..).trans
  have hz : (1:ℝ) ≤ |(k:ℝ)| := by rw [←Int.cast_abs];exact_mod_cast Int.one_le_abs hk
  have T := abs_sub_le (d+(k:ℝ)) 0 d
  rw [add_sub_cancel_left,sub_zero,zero_sub,abs_neg] at T
  linarith

/-- The envelopes of the fractional part are real-Lipschitz periodically, including
through the jump itself. -/
theorem ramp_lip {k : ℝ} (hk : 1≤k) (F : ℝ→ℝ) (hF : F∈({up k,dn k}:Finset _)) (x y : ℝ) (n : ℤ) :
    |F (Int.fract x)-F (Int.fract y)| ≤ k*|x-y-(n:ℝ)| := by
  have xc : Int.fract x∈Set.Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have yc : Int.fract y∈Set.Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have b := circular hk xc yc
  apply le_trans (b:=k * min |Int.fract x-Int.fract y| (1-|Int.fract x-Int.fract y|))
  · rcases mem_insert.mp hF with rfl|h'
    · exact b.1
    · obtain rfl := mem_singleton.mp h';exact b.2
  exact mul_le_mul_of_nonneg_left (wheel_dist _ _ n) (by linarith)

/-- Signed discontinuous quadrature test with positive/negative amplitudes. -/
theorem signed_test {ι : Type*} (s : Finset ι) (w x : ι→ℝ) {m h : ℕ}
    (hh : 0<h) (hm : h ≤ m) (K : ι→ℕ→ℝ) {B err : ℝ}
    (ht : ∀ F∈({up ((m:ℝ)/h),dn ((m:ℝ)/h)} : Finset (ℝ→ℝ)), ∀ i∈s,
      |F (Int.fract (x i)) - ∑ j ∈ range m, F (j/m)*K i j| ≤ err)
    (hK : ∀ b∈({(1:ℝ),-1}:Finset ℝ), ∀ j ∈ range m,
      |∑ i∈s, max (b*w i) 0*(K i j - (m:ℝ)⁻¹)| ≤ B) :
    |∑ i∈s, w i*(Int.fract (x i) - 1/2)| ≤
      (∑ i∈s,|w i|)*(err + (h+1:ℝ)/m) + 2*m*B := by
  classical
  have t (b : ℝ) (hb:b∈({1,-1}:Finset ℝ)) := nonneg_test s (fun i ↦ max (b*w i) 0) x hh hm
    (fun _ _ ↦ le_max_right ..) K ht (hK b hb)
  have u := t 1 (by simp); have v := t (-1) (by simp)
  simp only [one_mul,neg_mul] at u v
  have h1 (z:ℝ) : max z 0 - max (-z) 0 = z := by rcases le_total z 0 with hz|hz <;> simp [hz]
  have h2 (z:ℝ) : max z 0 + max (-z) 0 = |z| := by rcases le_total z 0 with hz|hz <;> simp [hz,abs_of_nonpos,abs_of_nonneg]
  have eql : (∑ i∈s,w i*(Int.fract (x i)-1/2)) = (∑ i∈s,max (w i) 0*(Int.fract (x i)-1/2)) - (∑ i∈s,max (-w i) 0*(Int.fract (x i)-1/2)) := by
    rw [←sum_sub_distrib];apply sum_congr rfl;intro i _;rw [←sub_mul,h1]
  have eqa : (∑ i∈s,|w i|)=(∑ i∈s,max (w i) 0)+(∑ i∈s,max (-w i) 0) := by simp only [←sum_add_distrib,h2]
  rw [eql,eqa]; calc
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := (add_le_add u v).trans_eq (by ring)
end Erdos970.Saw28
