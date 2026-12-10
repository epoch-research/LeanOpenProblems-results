import Submission.Proof.MixedMinorDet

/-! # Synchronizing velocities, including collinear anchors

At `(z_i,w_j)` the first two incidence directions of a triple lie on different
isotropic axes. Three such tests suffice even when the anchors are collinear.
-/
namespace MixedMinor
noncomputable section
variable {K I : Type*} [Field K]

def killing (B : Pt K) (s : K) (P : Pt K) : Pt K := (B.1+s*P.1,B.2-s*P.2)

theorem tr_cycle (A V : Fin 4 → Pt K) (i j k) : tr A V j k i = tr A V i j k := by
  unfold tr triple bracket; ring

theorem tr_swap (A V : Fin 4 → Pt K) (i j k) : tr A V i k j = -tr A V i j k := by
  unfold tr triple bracket; ring

/-- Cancellation at a mixed-axis intersection uses nonisotropy, not oriented area. -/
theorem axis (A V : Fin 4 → Pt K) {i j k : Fin 4} (hn : distSq (A i) (A j) ≠ 0)
    (h : tr A V i j k = 0) :
    ((A j).2-(A k).2)*((V i).1-(V k).1) + ((A i).1-(A k).1)*((V j).2-(V k).2) = 0 := by
  have he := congrArg (atPt ((A i).1,(A j).2)) h
  simp only [tr,triple,bracket,flux,map_add,map_sub,map_mul,map_zero,atPt_C,atPt_dx,atPt_dy] at he
  refine (mul_eq_zero.mp (show distSq (A i) (A j) * _ = 0 from ?_)).resolve_left hn
  unfold distSq; linear_combination -he

/-- Both triples fit the same translation and infinitesimal rotation. No
three-anchor affine-independence hypothesis. -/
theorem anchors (A V : Fin 4 → Pt K) (hA : ∀ i j, i ≠ j → distSq (A i) (A j) ≠ 0)
    (h2 : tr A V 0 1 2 = 0) (h3 : tr A V 0 1 3 = 0) :
    ∃ B s, ∀ j, V j = killing B s (A j) := by
  have h01 := hA 0 1 (by decide)
  have h10 := hA 1 0 (by decide)
  let s := ((V 1).1-(V 0).1)/((A 1).1-(A 0).1)
  let B : Pt K := ((V 0).1-s*(A 0).1,(V 0).2+s*(A 0).2)
  let p := fun j ↦ (V j).1-(killing B s (A j)).1
  let q := fun j ↦ (V j).2-(killing B s (A j)).2
  have p0 : p 0 = 0 := by dsimp [p,killing,B]; ring
  have q0 : q 0 = 0 := by dsimp [q,killing,B]; ring
  have p1 : p 1 = 0 := by
    change (V 1).1 - ((V 0).1 - s*(A 0).1 + s*(A 1).1) = 0
    linear_combination -(div_mul_cancel₀ ((V 1).1-(V 0).1) (left_ne_zero_of_mul h10))
  have eqn {i j k : Fin 4} (hn : i ≠ j) (h : tr A V i j k = 0) :
      ((A j).2-(A k).2)*(p i-p k) + ((A i).1-(A k).1)*(q j-q k) = 0 := by
    dsimp only [p,q,killing]; linear_combination axis A V (hA i j hn) h
  have clear {k : Fin 4} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (h : tr A V 0 1 k = 0) :
      q k = 0 ∧ q 1 = 0 ∧ p k = 0 := by
    have e1 := eqn hk1.symm ((tr_cycle A V 0 1 k).trans h)
    rw [p1,p0,q0,sub_zero,sub_zero,mul_zero,zero_add] at e1
    have hqk := (mul_eq_zero.mp e1).resolve_left (left_ne_zero_of_mul h10)
    have e2 := eqn hk0.symm ((tr_swap A V 0 1 k).trans (by rw [h,neg_zero]))
    simp only [p0,p1,hqk,sub_zero,mul_zero,zero_add,zero_sub,mul_neg,neg_eq_zero] at e2
    have hq1 := (mul_eq_zero.mp e2).resolve_left (left_ne_zero_of_mul h01)
    have e3 := eqn (by decide : (0:Fin 4) ≠ 1) h
    simp only [p0,hq1,hqk,sub_zero,mul_zero,add_zero,zero_sub,mul_neg,neg_eq_zero] at e3
    exact ⟨hqk,hq1,(mul_eq_zero.mp e3).resolve_left (right_ne_zero_of_mul (hA 1 k hk1.symm))⟩
  obtain ⟨q2,q1,p2⟩ := clear (by decide) (by decide) h2
  obtain ⟨q3,_,p3⟩ := clear (by decide) (by decide) h3
  refine ⟨B,s,fun j ↦ Prod.ext (sub_eq_zero.mp ?_) (sub_eq_zero.mp ?_)⟩
  · change p j = 0; fin_cases j <;> assumption
  · change q j = 0; fin_cases j <;> assumption

/-- Kernel form of the individual three-direction rank condition. -/
def ThreeDirections (P : I → Pt K) (A : Fin 4 → Pt K) (g : I → Fin 4 → K) : Prop :=
  ∀ i x y t, (∀ j : Fin 3, ((P i).1-(A j.castSucc).1)*y + ((P i).2-(A j.castSucc).2)*x +
    g i j.castSucc*t = 0) → x = 0 ∧ y = 0 ∧ t = 0

/-- A single nonzero evaluated 3-by-3 determinant suffices at each row. -/
theorem three_of_det (P : I → Pt K) (A : Fin 4 → Pt K) (g : I → Fin 4 → K)
    (h : ∀ i, triple (fun j ↦ (P i).1-(A j).1) (fun j ↦ (P i).2-(A j).2) (g i) 0 1 2 ≠ 0) :
    ThreeDirections P A g := by
  intro i x y t he
  let u := fun j ↦ (P i).1-(A j).1
  let v := fun j ↦ (P i).2-(A j).2
  have H (j : Fin 3) : u j.castSucc*y + v j.castSucc*x + g i j.castSucc*t = 0 := he j
  have H0 : u 0*y+v 0*x+g i 0*t = 0 := H 0
  have H1 : u 1*y+v 1*x+g i 1*t = 0 := H 1
  have H2 : u 2*y+v 2*x+g i 2*t = 0 := H 2
  have E (a : K) (ha : triple u v (g i) 0 1 2 * a = 0) := (mul_eq_zero.mp ha).resolve_left (h i)
  refine ⟨E x ?_, E y ?_, E t ?_⟩ <;> unfold triple bracket
  · linear_combination -(u 1*g i 2-u 2*g i 1)*H0 + (u 0*g i 2-u 2*g i 0)*H1 - (u 0*g i 1-u 1*g i 0)*H2
  · linear_combination (v 1*g i 2-v 2*g i 1)*H0 - (v 0*g i 2-v 2*g i 0)*H1 + (v 0*g i 1-v 1*g i 0)*H2
  · linear_combination (u 1*v 2-u 2*v 1)*H0 - (u 0*v 2-u 2*v 0)*H1 + (u 0*v 1-u 1*v 0)*H2

/-- The mixed rigidity minor with arbitrary field-valued velocities. -/
theorem common_motion [CharZero K] (P : I → Pt K) (A V : Fin 4 → Pt K) (g : I → Fin 4 → K)
    (b : Fin 4 → K) (v : I → Pt K) (a : I → K) (rank : RowRank P)
    (hA : ∀ i j, i ≠ j → distSq (A i) (A j) ≠ 0) (ind : ThreeDirections P A g)
    (hg : ∀ i j, g i j ^ 2 = atPt (P i) (rad (A j)))
    (hv : ∀ i j, atPt (P i) (flux (A j) (V j)) = ((P i).1 - (A j).1) * (v i).2 +
      ((P i).2 - (A j).2) * (v i).1 + g i j * (a i + b j)) :
    ∃ B s, (∀ j, V j = killing B s (A j)) ∧ ∀ i, v i = killing B s (P i) := by
  obtain ⟨hb,h2,h3⟩ := determinant P A V g b v a rank hA hg hv
  obtain ⟨B,s,ha⟩ := anchors A V hA h2 h3
  refine ⟨B,s,ha,fun i ↦ ?_⟩
  have h := ind i ((v i).1-(killing B s (P i)).1) ((v i).2-(killing B s (P i)).2) (a i + b 0) (by
    intro j; have he := hv i j.castSucc
    simp only [flux,map_add,map_mul,atPt_C,atPt_dx,atPt_dy,ha,hb j.castSucc,killing] at he ⊢
    linear_combination -he)
  exact Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2.1)

end
end MixedMinor
