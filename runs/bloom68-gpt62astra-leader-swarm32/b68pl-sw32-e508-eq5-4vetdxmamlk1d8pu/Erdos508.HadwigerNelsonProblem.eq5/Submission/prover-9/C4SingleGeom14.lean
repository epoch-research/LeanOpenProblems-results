import Submission.C4SingleRup14

namespace HN.C4Cert
open Complex Set
set_option maxHeartbeats 0
set_option maxRecDepth 65536
structure Pt where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def Pt.sub (p q : Pt) : Pt := ⟨p.a-q.a,p.b-q.b,p.c-q.c,p.d-q.d⟩
def Pt.isUnit (p : Pt) : Bool := decide (p.a*p.d=p.b*p.c ∧ p.a^2+3*p.b^2+11*p.c^2+33*p.d^2=144)
def Pt.transverse (p q : Pt) : Bool :=
  let x := p.a*q.b - 11*p.d*q.c - q.a*p.b + 11*q.d*p.c
  let y := p.a*q.c - 3*p.d*q.b - q.a*p.c + 3*q.d*p.b
  decide (3*x^2 ≠ 11*y^2)

noncomputable def Pt.z (p : Pt) : ℂ :=
  ⟨((p.a:ℝ)-p.d*(√3*√11))/12,((p.b:ℝ)*√3+p.c*√11)/12⟩
lemma Pt.z_sub (p q : Pt) : (p.sub q).z = p.z-q.z := by
  apply Complex.ext <;> simp only [sub_re,sub_im,Pt.z,Pt.sub] <;> push_cast <;> ring
lemma Pt.unit_norm (p : Pt) (hp : p.isUnit) : ‖p.z‖=1 := by
  rcases of_decide_eq_true hp with ⟨h₁,h₂⟩
  have hh₁ : (p.a:ℝ)*p.d = p.b*p.c := by exact_mod_cast h₁
  have hh₂ : (p.a:ℝ)^2 + 3*p.b^2 + 11*p.c^2 + 33*p.d^2 = (144:ℝ) := by exact_mod_cast h₂
  rw [Complex.norm_def, show p.z.normSq=1 from ?_, Real.sqrt_one]
  calc p.z.normSq = ((p.a:ℝ)^2 + (√3)^2*p.b^2 + (√11)^2*p.c^2 + (√3)^2*(√11)^2*p.d^2 +
        2*(√3)*(√11)*(p.b*p.c-p.a*p.d))/144 := by simp only [Pt.z,Complex.normSq_apply]; ring
       _ = 1 := by
         rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3),Real.sq_sqrt (by norm_num : (0:ℝ)≤11),hh₁,sub_self,mul_zero,add_zero]
         linarith
lemma Pt.det_nonzero (p q : Pt) (hp : p.transverse q) : p.z.re*q.z.im - p.z.im*q.z.re ≠ 0 := by
  let x : ℝ := p.a*q.b - 11*p.d*q.c - q.a*p.b + 11*q.d*p.c
  let y : ℝ := p.a*q.c - 3*p.d*q.b - q.a*p.c + 3*q.d*p.b
  have h3 : (√3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  have h11 : (√11)^2=(11:ℝ) := Real.sq_sqrt (by norm_num)
  have hxy : 3*x^2 ≠ 11*y^2 := by dsimp [x,y]; exact_mod_cast of_decide_eq_true hp
  have hform : p.z.re*q.z.im - p.z.im*q.z.re = (x*√3+y*√11)/144 := by
    calc _ = (((p.a:ℝ)*q.b - (√11)^2*p.d*q.c - q.a*p.b + (√11)^2*q.d*p.c)*√3 +
          ((p.a:ℝ)*q.c - (√3)^2*p.d*q.b - q.a*p.c + (√3)^2*q.d*p.b)*√11)/144 := by simp only [Pt.z]; ring
         _ = _ := by rw [h3,h11]
  intro h0
  rw [hform] at h0
  have H : x*√3 = -(y*√11) := by linarith
  have H' := congrArg (fun z:ℝ=>z^2) H
  simp only [neg_sq,mul_pow,h3,h11] at H'
  apply hxy; linarith

def V : Fin 34 → Pt := ![⟨6,-4,0,-2⟩, ⟨0,-2,0,-2⟩, ⟨-6,0,0,-2⟩, ⟨0,2,0,-2⟩, ⟨-6,4,0,-2⟩, ⟨3,-3,-3,-1⟩, ⟨-3,-1,-3,-1⟩, ⟨-9,1,-3,-1⟩, ⟨3,1,-3,-1⟩, ⟨-3,3,-3,-1⟩, ⟨3,5,-3,-1⟩, ⟨3,-1,3,-1⟩, ⟨-3,1,3,-1⟩, ⟨-6,0,-6,0⟩, ⟨-6,-6,0,0⟩, ⟨6,-6,0,0⟩, ⟨-6,-2,0,0⟩, ⟨6,-2,0,0⟩, ⟨-12,0,0,0⟩, ⟨-6,2,0,0⟩, ⟨6,2,0,0⟩, ⟨0,4,0,0⟩, ⟨-6,6,0,0⟩, ⟨6,6,0,0⟩, ⟨-3,-3,-3,1⟩, ⟨-9,-1,-3,1⟩, ⟨3,-1,-3,1⟩, ⟨-3,1,-3,1⟩, ⟨3,3,-3,1⟩, ⟨-3,-1,3,1⟩, ⟨-6,-4,0,2⟩, ⟨0,-2,0,2⟩, ⟨0,2,0,2⟩, ⟨6,4,0,2⟩]
private theorem huS : S.all (fun i=> (V i).isUnit) := by decide
private theorem huE : E.all (fun (i,j)=> ((V i).sub (V j)).isUnit && (V i).transverse (V j)) := by decide

lemma no_single_masks (M : Fin 34 → Finset (Fin 5)) (nm : ∀i,(M i).Nonempty)
    {a c e : Fin 5} (hac : a≠c) (hae:a≠e) (hce:c≠e)
    (hs : ∀ i, ‖(V i).z‖=1 → e∈M i ∨ (a∈M i ∧ c∈M i))
    (he : ∀ i j, ‖(V i).z - (V j).z‖=1 → (V i).z.re*(V j).z.im-(V i).z.im*(V j).z.re≠0 → Disjoint (M i) (M j)) : False := by
  classical
  let l : Fin 3 → Fin 5 := ![a,c,e]
  let f : Fin 3 → Fin 5 := ![0,1,2]
  have hl : Function.Injective l := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [l,eq_comm]
  have hf : Function.Injective f := by decide
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f l hf hl
  have h0 : σ 0=a := hσ 0
  have h1 : σ 1=c := hσ 1
  have h2 : σ 2=e := hσ 2
  apply noTable (fun i k=> σ k∈M i)
  · intro i; obtain ⟨k,hk⟩:=nm i
    exact ⟨σ.symm k,by simpa using hk⟩
  · intro s hs'
    simpa only [h0,h1,h2] using hs s ((V s).unit_norm (List.all_eq_true.mp huS s hs'))
  · rintro ⟨i,j⟩ hij k hi hj
    have hh : ((V i).sub (V j)).isUnit && (V i).transverse (V j) := List.all_eq_true.mp huE (i,j) hij
    obtain ⟨hu,ht⟩:=Bool.and_eq_true_iff.mp hh
    exact Finset.disjoint_left.mp (he i j (by rw [←Pt.z_sub]; exact Pt.unit_norm _ hu) (Pt.det_nonzero _ _ ht)) hi hj

end HN.C4Cert
