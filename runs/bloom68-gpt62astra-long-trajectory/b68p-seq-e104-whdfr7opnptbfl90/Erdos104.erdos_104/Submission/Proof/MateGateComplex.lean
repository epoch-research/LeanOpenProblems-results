import Submission.Proof.MateGateProper

/-! On physical input pairs, complexification of the Cartesian equations
adds no proper completion. Here `V ℂ` means TWO independent complex
coordinates and the quadratic form is bilinear, not Hermitian. -/
namespace MateGate.ComplexFiber
noncomputable section
open Finset SeedAmplify Solve
open scoped Classical

def emb (z : ℂ) : V ℂ := Complex.ofRealHom ∘ xy z
private theorem emb_inj : Function.Injective emb := by
  intro x y eq; exact Complex.ext (Complex.ofReal_injective (congrFun eq false)) (Complex.ofReal_injective (congrFun eq true))

private theorem sq_emb (a b : ℂ) : sqdist (emb a) (emb b) = (sqdist (xy a) (xy b):ℝ) := by
  change _ = Complex.ofRealHom _; simp [emb,sqdist]

/-- A complex solution for the center of a REAL chord with a real unit
witness has real Cartesian coordinates: its chord parameter is ± a real one. -/
theorem real_center {a b w : ℂ} (ne : a ≠ b) (wa : dist w a=1) (wb : dist w b=1) {z : V ℂ}
    (ha : sqdist z (emb a)=1) (hb : sqdist z (emb b)=1) : ∃ h : ℂ, z=emb h := by
  obtain ⟨t,h,_⟩ := actual_chord ne wa wb
  obtain ⟨u,hu,eq⟩ := param_chord (by rw [sq_emb,sqdist_eq]; exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (dist_ne_zero.mpr ne))) ha hb
  have eqsq : u^2=(t:ℂ)^2 := by rw [hu,sq_emb,← Complex.ofReal_pow,h]; simp [radicand]
  have he : ∃ r : ℝ, u=r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eqsq with e | e
    · exact ⟨_,e⟩
    · exact ⟨-t,by simpa using e⟩
  obtain ⟨r,rfl⟩ := he
  refine ⟨cx (chord (1/2) (xy a) (xy b) r),?_⟩
  rw [← eq]; funext j; simp only [emb,Function.comp_apply,xy_cx,map_chord]; congr 2; norm_num

/-- A simultaneous complex completion, including its site tuple. -/
structure Proper (v : Fin 6 → ℂ) (q : V ℂ) (s : Fin 3 → V ℂ) : Prop where
  inj : Function.Injective s
  off : ∀ k, q ≠ emb (v k)
  pairs : ∀ i, v (first i) ≠ v (second i)
  unit : ∀ i, sqdist (s i) q=1
  bars : ∀ i, sqdist (s i) (emb (v (first i)))=1 ∧ sqdist (s i) (emb (v (second i)))=1

variable {v : Fin 6 → ℂ} {p : ℂ} {q : V ℂ} {s : Fin 3 → V ℂ}

theorem real_of_proper (short : Completes v p) (H : Proper v q s) :
    ∃ x c, Frame v x c ∧ q=emb x ∧ s=emb ∘ c := by
  obtain ⟨c₀,h₀⟩ := frame_iff.mp short
  choose c hc using fun i => real_center (H.pairs i) (h₀.bars i).1 (h₀.bars i).2 (H.bars i).1 (H.bars i).2
  have eqs : s=emb ∘ c := funext hc
  have inj : Function.Injective c := fun _ _ eq => H.inj (by simp only [eqs,Function.comp_apply,eq])
  have nn {i j : Fin 3} (ne : i ≠ j) : sqdist (s i) (s j) ≠ 0 := by
    rw [hc,hc,sq_emb,sqdist_eq]; exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (dist_ne_zero.mpr (inj.ne ne)))
  have hd : den s ≠ 0 := by
    intro hz; have prod := (side_product s).symm
    have hn (b) : num s b=0 := by rw [unit_num H.unit,hz,mul_zero]
    exact (mul_ne_zero (mul_ne_zero (nn (by decide : (1:Fin 3)≠0)) (nn (by decide : (2:Fin 3)≠0))) (nn (by decide : (1:Fin 3)≠2)))
      (by simpa only [gap,sqdist,hn,hz,zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] using prod)
  have e : post Complex.ofRealHom (xy3 c) = s := eqs.symm
  have hq : q=emb (decoded (xy3 c)) := by
    funext b; change q b = Complex.ofRealHom (xy (cx _) b); rw [xy_cx,map_div₀,map_num,map_den,e]; exact (eq_div_iff hd).mpr (unit_num H.unit b).symm
  have unit {a b : ℂ} (h : sqdist (emb a) (emb b)=1) : dist a b=1 := (unit_iff ..).mpr (Complex.ofReal_injective (by simpa only [sq_emb,Complex.ofReal_one] using h))
  refine ⟨_,c,⟨inj,fun k eq => H.off k (hq.trans (congrArg emb eq)),H.pairs,?_,?_⟩,hq,eqs⟩
  · intro i; exact unit (by simpa only [← hq,← hc] using H.unit i)
  · intro i; exact ⟨unit ((hc i) ▸ (H.bars i).1),unit ((hc i) ▸ (H.bars i).2)⟩

private theorem frame_unique {a b : Fin 3 → ℂ} (A : Frame v p a) (B : Frame v p b) : a=b := by
  funext i; by_contra ne
  let x := v (first i); let y := v (second i)
  let S : Finset ℂ := {p,x,y}
  have c : S.card ≤ 2 := Audit104.CrossPower.two_circle_card_le_two (r := 1) (s := 1) ne (by
    intro z hz; simp only [S,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> rw [dist_comm,dist_comm _ (b i)]
    · exact ⟨A.unit i,B.unit i⟩
    · exact ⟨(A.bars i).1,(B.bars i).1⟩
    · exact ⟨(A.bars i).2,(B.bars i).2⟩)
  have count : S.card=3 := by simp [S,x,y,A.off,A.pairs]
  omega

/-- Uniqueness here is not selection of an ordered-real root. The entire
complex proper fiber (pivot AND ordered center tuple) is a singleton. -/
theorem singleton {c : Fin 3 → ℂ} (A : Frame v p c) (unique : ∀ x, Completes v x → x=p) :
    Proper v q s ↔ q=emb p ∧ s=emb ∘ c := by
  constructor
  · intro H; obtain ⟨x,c',G,rfl,rfl⟩ := real_of_proper (frame_iff.mpr ⟨c,A⟩) H
    obtain rfl := unique x (frame_iff.mpr ⟨c',G⟩); rw [frame_unique G A]; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    have unit {x y : ℂ} (h : dist x y=1) : sqdist (emb x) (emb y)=1 := by rw [sq_emb,(unit_iff ..).mp h,Complex.ofReal_one]
    exact ⟨emb_inj.comp A.inj,fun i => emb_inj.ne (A.off i),A.pairs,fun i => unit (A.unit i),fun i => ⟨unit (A.bars i).1,unit (A.bars i).2⟩⟩
end
end MateGate.ComplexFiber
