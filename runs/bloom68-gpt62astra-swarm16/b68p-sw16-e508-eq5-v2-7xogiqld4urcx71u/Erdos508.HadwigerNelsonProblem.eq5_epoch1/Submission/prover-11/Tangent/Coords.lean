import Submission.Tangent.Semantics
import Mathlib

/-! Euclidean realization of the scaled biquadratic coordinate lattice. -/
namespace HN508.Tangent
noncomputable section
open Complex

def zCo (p : Coord) : ℂ := ⟨(p.1+p.2.1*Real.sqrt 33)/12,
   (p.2.2.1*Real.sqrt 3+p.2.2.2*Real.sqrt 11)/12⟩

lemma zCo_sub (p q : Coord) : zCo (subCo p q)=zCo p - zCo q := by
 apply Complex.ext <;> simp [zCo,subCo] <;> ring
lemma zCo_neg (p : Coord) : zCo (negCo p)= - zCo p := by apply Complex.ext <;> simp [zCo,negCo] <;> ring

private lemma sqroot3mul11 : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
 rw [← Real.sqrt_mul (by norm_num)]
 norm_num

lemma norm_zCo_eq_one {p : Coord} (hu : unitCo p) : ‖zCo p‖=1 := by
 simp only [unitCo,decide_eq_true_eq] at hu
 rcases p with ⟨r,s,c,d⟩
 have ha : (r:ℝ)^2+33*(s:ℝ)^2+3*(c:ℝ)^2+11*(d:ℝ)^2=144 := by exact_mod_cast hu.1
 have hb : (r:ℝ)*(s:ℝ)+(c:ℝ)*(d:ℝ)=0 := by exact_mod_cast hu.2
 have h3:=Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
 have h11:=Real.sq_sqrt (show (0:ℝ)≤11 by norm_num)
 have h33:=Real.sq_sqrt (show (0:ℝ)≤33 by norm_num)
 have hn : Complex.normSq (zCo (r,s,c,d))=1 := by
   simp only [Complex.normSq_apply,zCo]
   field_simp
   linear_combination ha + 2 * Real.sqrt 33 * hb + (s:ℝ)^2*h33 + (c:ℝ)^2*h3 + (d:ℝ)^2*h11 + 2*(c:ℝ)*(d:ℝ)*sqroot3mul11
 simp [Complex.norm_def,hn]

private lemma ints33 (r s : ℤ) (h : (r:ℝ)+s*Real.sqrt 33=0) : r=0 ∧ s=0 := by
 have hi : Irrational (Real.sqrt 33) := by norm_num
 by_cases hs : s=0
 · subst s; simpa using h
 · have hs' : (s:ℝ)≠0 := by exact_mod_cast hs
   exfalso
   apply (irrational_iff_ne_rational _).mp hi (-r) s hs
   rw [eq_div_iff hs',Int.cast_neg]
   linarith

lemma zCo_injective : Function.Injective zCo := by
 intro p q h
 rcases p with ⟨r₁,s₁,c₁,d₁⟩
 rcases q with ⟨r₂,s₂,c₂,d₂⟩
 have hr := congrArg Complex.re h
 have hi := congrArg Complex.im h
 simp only [zCo] at hr hi
 obtain ⟨r,s⟩ := ints33 (r₁-r₂) (s₁-s₂) (by push_cast; linarith)
 have hh : ((c₁:ℝ)-c₂)*3+((d₁:ℝ)-d₂)*Real.sqrt 33=0 := by
   rw [← sqroot3mul11]; linear_combination 12*Real.sqrt 3*hi + ((c₂:ℝ)-c₁)*Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
 obtain ⟨c,d⟩ := ints33 ((c₁-c₂)*3) (d₁-d₂) (by push_cast; exact hh)
 have hr := sub_eq_zero.mp r; have hs := sub_eq_zero.mp s; have hd := sub_eq_zero.mp d
 have hc : c₁=c₂ := by omega
 simp [hr,hs,hc,hd]
end
end HN508.Tangent
