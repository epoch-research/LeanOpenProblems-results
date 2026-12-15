import Submission.Degrees
import Submission.Caps

/-!
# Uniform bounds for coinciding outputs

For fixed short gaps `h ≤ d`, parameters `a = (i,k)` and a point `(x,y)` satisfying
`rise h y 1 = rise d (x+i) 1`, the output is `rise i x 1 * rise k y 1`.

* There are at most `h²` possible partners `b` related to any given `a`.
* For any unrelated `a,b`, coincident outputs can occur over only `O(N d⁵)` base points.
-/
namespace Erdos478
noncomputable section
open Finset
variable {K : Type*} [Field K] {ζ t x y : K} {d h i k j l N p : ℕ} {a b : ℕ × ℕ}

def parameter (h N : ℕ) (a : ℕ × ℕ) : Prop := a.1 < N ∧ h < a.2 ∧ a.2 < N

def curve (d h i : ℕ) (x y : K) : Prop :=
  rise h y 1 = rise d (x+i) 1 ∧ (d = h → y ≠ x+i)

def ratio (a : ℕ × ℕ) (x y : K) : K := rise a.1 x 1 * rise a.2 y 1

lemma cap_parameter (h N : ℕ) : Cap (parameter h N) (N*N) :=
  ((Cap.lt N).prod (Cap.lt N)).of_imp fun _ ha => ⟨ha.1, ha.2.2⟩

lemma cap_curve (hh : 0 < h) (d i : ℕ) (x : K) : Cap (curve d h i x) h :=
  fun S hs => rise_count hh (rise d (x+i) 1) S fun y hy => (hs y hy).1

lemma char_small [CharP K p] {n : ℕ} (hn : 0 < n) (hp : n < p) : (n:K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  exact Nat.not_dvd_of_pos_of_lt hn hp

lemma param_inj [CharP K p] (hh : 0 < h) (hd : h ≤ d) (hp : d < p) (hNp : N*N ≤ p)
    (hk : h < k) (hk' : k < N) (hl : h < l) (hl' : l < N) (hv : y^h = 1)
    (he : pole d h i k = pole d h j l) (he' : normCoeff d h i k 0 y = normCoeff d h j l 0 y) :
    (i,k) = (j,l) := by
  rw [normCoeff_lead hh hd _ _ hv, normCoeff_lead hh hd _ _ hv] at he'
  have hf := branchFactor_ne_zero hh hd (char_small hh (hd.trans_lt hp)) hv
  have h₁ := mul_right_cancel₀ hf he'
  rw [mul_assoc, mul_assoc ((d:K)^2)] at h₁
  have hd' : (d:K) ≠ 0 := char_small (hh.trans_le hd) hp
  have h₂ : (↑(k*(k-h)) : K) = ↑(l*(l-h)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk.le, Nat.cast_sub hl.le]
    exact mul_left_cancel₀ (pow_ne_zero _ hd') h₁
  have hsmall {a : ℕ} (ha : a < N) : a*(a-h) < p := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.sub_le a h))
      ((Nat.mul_self_lt_mul_self ha).trans_le hNp)
  have h₃ : k*(k-h) = l*(l-h) := CharP.natCast_injOn_Iio K p
    (Set.mem_Iio.mpr (hsmall hk')) (Set.mem_Iio.mpr (hsmall hl')) h₂
  have hkl : k = l := by
    rcases lt_trichotomy k l with e|e|e
    · exact False.elim (h₃.not_lt (Nat.mul_lt_mul_of_lt_of_lt e (by omega)))
    · exact e
    · exact False.elim (h₃.symm.not_lt (Nat.mul_lt_mul_of_lt_of_lt e (by omega)))
  subst l
  exact Prod.ext (Nat.mul_left_cancel hh (Nat.add_right_cancel he)) rfl

lemma cap_related [CharP K p] (hz : IsPrimitiveRoot ζ h) (hh : 0 < h) (hd : h ≤ d) (hp : d < p)
    (hNp : N*N ≤ p) (a : ℕ × ℕ) : Cap (fun b => parameter h N b ∧ related ζ d h a b) (h*h) := by
  let R := fun (b : ℕ × ℕ) (r : Fin h × Fin h) => parameter h N b ∧
    pole d h a.1 a.2 = pole d h b.1 b.2 ∧
    normCoeff d h a.1 a.2 0 (branch ζ r).1 = normCoeff d h b.1 b.2 0 (branch ζ r).2
  have hR : ∀ r, Cap (fun b => R b r) 1 := by
    intro r
    apply Cap.unique
    rintro ⟨i,k⟩ ⟨j,l⟩ ⟨hk,he,hv⟩ ⟨hl,he',hv'⟩
    exact param_inj hh hd hp hNp hk.2.1 hk.2.2 hl.2.1 hl.2.2 (branch_pow hz r.2)
      (he.symm.trans he') (hv.symm.trans hv')
  have hT := Cap.witness ((Cap.univ_fin h).prod (Cap.univ_fin h)) R (fun r _ => hR r)
  rw [Nat.mul_one] at hT
  apply hT.of_imp
  rintro b ⟨hb,he,r,hr⟩
  exact ⟨r,⟨trivial,trivial⟩,hb,he,hr⟩

lemma scale_curve (ht : t ≠ 0) (he : t^h * x = 1) (hc : curve d h i x y) :
    fibre d h i t (t^d*y) ∧ (d = h → t^d*y ≠ 1 + (i:K)*t^h) := by
  have hi : 1 + (i:K)*t^h = t^h * (x+i) := by rw [mul_add, he, mul_comm (t^h)]
  constructor
  · rw [fibre, hi, rise_scale, rise_scale, hc.1, ← pow_mul, ← pow_mul, Nat.mul_comm d h]
  · intro hdh hn
    rw [hi, hdh] at hn
    exact hc.2 hdh (mul_left_cancel₀ (pow_ne_zero h ht) hn)

lemma scale_ratio (d : ℕ) (a : ℕ × ℕ) (y : K) (he : t^h * x = 1) :
    out d h a.1 a.2 t (t^d*y) = t^(pole d h a.1 a.2) * ratio a x y := by
  have hi : rise a.1 1 (t^h) = (t^h)^a.1 * rise a.1 x 1 := by
    rw [← rise_scale, he]
  rw [out, hi, rise_scale, ratio, pole, pow_add, pow_mul, pow_mul, mul_mul_mul_comm]

/-- Coincidences away from the diagonal. -/
def touches (d h : ℕ) (a b : ℕ × ℕ) (x : K) : Prop :=
  ∃ y w, curve d h a.1 x y ∧ curve d h b.1 x w ∧ ratio a x y = ratio b x w

lemma cap_touches [IsAlgClosed K] (hz : IsPrimitiveRoot ζ h) (hh : 0 < h) (hd : h ≤ d)
    (hN : d ≤ N) (ha : parameter h N a) (hb : parameter h N b) (hn : ¬related ζ d h a b) :
    Cap (touches (K := K) d h a b) (6 * N * d^5) := by
  classical
  obtain ⟨S,hS,hs⟩ := fibres_elim hz hh hd
    (test_act hh hd hN ha.1.le ha.2.2.le hb.1.le hb.2.2.le) (test_ne hz hh hd hn)
  let T := insert 0 (S.image fun t => (t^h)⁻¹)
  have hT : #T ≤ 6*N*d^5 := by
    have he : h*h*(5*(N*(d*d)*d)) ≤ 5*N*d^5 := by
      calc
        _ ≤ d*d*(5*(N*(d*d)*d)) := by gcongr
        _ = _ := by ring
    have h₁ : 0 < N*d^5 := Nat.mul_pos (hh.trans_le (hd.trans hN)) (pow_pos (hh.trans_le hd) _)
    calc
      _ ≤ #S + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
      _ ≤ 5*N*d^5 + 1 := Nat.add_le_add_right (hS.trans he) 1
      _ ≤ _ := by nlinarith
  apply Cap.of_finset hT
  rintro x ⟨y,w,ha,hb,hr⟩
  by_cases hx : x = 0
  · exact hx.symm ▸ mem_insert_self _ _
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ hh
  have ht' : t ≠ 0 := by
    intro ht0
    simp [ht0, zero_pow hh.ne'] at ht
    exact hx ht.symm
  have he : t^h * x = 1 := by rw [ht, inv_mul_cancel₀ hx]
  obtain ⟨h₁,h₂⟩ := scale_curve ht' he ha
  obtain ⟨h₃,h₄⟩ := scale_curve ht' he hb
  refine mem_insert_of_mem (mem_image.mpr ⟨t, ?_, by simp [ht]⟩)
  exact hs t (t^d*y,t^d*w) ⟨h₁,h₃⟩ (test_zero hd ht' h₁ h₃ h₂ h₄
    (scale_ratio d a y he) (by rw [scale_ratio d b w he, hr]))

end
end Erdos478
