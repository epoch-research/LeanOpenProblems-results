import Submission.Sel.SeamGeometry
import Submission.Sel.SeamChart

/-! At a fixed nonzero twist, which of the two middle coordinates is moved depends
on its sign. The following inequalities control both signs of the twist. -/
namespace HNSel.Seam
open Sharp Set Filter Metric ComplexConjugate
open scoped Topology
noncomputable section

/-- Lattice angle of the varied coordinate; the other is held at `-a`. -/
def movingAngle (σ : ℝ) := if σ < 0 then -sixth else sixth

@[simp] lemma j_zero : jAng 0 = Real.pi := rfl
@[simp] lemma j_one : jAng 1 = sixth+sixth := rfl
@[simp] lemma j_two : jAng 2 = -(sixth+sixth) := rfl

def microSpeed (σ : ℝ) (i : Fin 3) :=
  Real.sin (σ+jAng i-movingAngle σ) / Real.sin (σ+jAng i)

theorem micro_sign {σ : ℝ} (hn : σ ≠ 0) (hs : |σ| < sixth) :
    (∀ i, Real.sin (σ+jAng i) ≠ 0) ∧ microSpeed σ 0 < 0 ∧ 0 < microSpeed σ 1 ∧ 0 < microSpeed σ 2 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have pi := Real.pi_pos
  unfold sixth at hl hr
  have plus : 0 < Real.sin (σ+jAng 1) := by apply Real.sin_pos_of_pos_of_lt_pi <;> simp only [j_one,sixth] <;> linarith
  have minus : Real.sin (σ+jAng 2) < 0 := by apply Real.sin_neg_of_neg_of_neg_pi_lt <;> simp only [j_two,sixth] <;> linarith
  have hD : Real.sin (σ+jAng 0) = -Real.sin σ := Real.sin_add_pi _
  have h (D : Real.sin (σ+jAng 0) ≠ 0) : ∀ i, Real.sin (σ+jAng i) ≠ 0 := by
    intro i; fin_cases i <;> first | exact D | exact plus.ne' | exact minus.ne
  rcases lt_or_gt_of_ne hn with hσ|hσ
  · have D : 0 < Real.sin (σ+jAng 0) := by rw [hD]; exact neg_pos.mpr (Real.sin_neg_of_neg_of_neg_pi_lt hσ (by linarith))
    have H : Real.sin (σ+jAng 0-movingAngle σ) < 0 := by
      rw [show σ+jAng 0-movingAngle σ=(σ+sixth)+Real.pi by simp [movingAngle,hσ]; ring,Real.sin_add_pi]
      apply neg_neg_of_pos; apply Real.sin_pos_of_pos_of_lt_pi <;> unfold sixth <;> linarith
    have P : 0 < Real.sin (σ+jAng 1-movingAngle σ) := by apply Real.sin_pos_of_pos_of_lt_pi <;> simp [movingAngle,hσ,sixth] <;> linarith
    have Q : Real.sin (σ+jAng 2-movingAngle σ) < 0 := by apply Real.sin_neg_of_neg_of_neg_pi_lt <;> simp [movingAngle,hσ,sixth] <;> linarith
    exact ⟨h D.ne',div_neg_of_neg_of_pos H D,div_pos P plus,div_pos_of_neg_of_neg Q minus⟩
  · have D : Real.sin (σ+jAng 0) < 0 := by rw [hD]; exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi hσ (by linarith))
    have H : 0 < Real.sin (σ+jAng 0-movingAngle σ) := by
      rw [show σ+jAng 0-movingAngle σ=(σ-sixth)+Real.pi by simp [movingAngle,hσ.not_gt]; ring,Real.sin_add_pi]
      apply neg_pos.mpr; apply Real.sin_neg_of_neg_of_neg_pi_lt <;> unfold sixth <;> linarith
    have P : 0 < Real.sin (σ+jAng 1-movingAngle σ) := by apply Real.sin_pos_of_pos_of_lt_pi <;> simp [movingAngle,hσ.not_gt,sixth] <;> linarith
    have Q : Real.sin (σ+jAng 2-movingAngle σ) < 0 := by apply Real.sin_neg_of_neg_of_neg_pi_lt <;> simp [movingAngle,hσ.not_gt,sixth] <;> linarith
    exact ⟨h D.ne,div_neg_of_pos_of_neg H D,div_pos P plus,div_pos_of_neg_of_neg Q minus⟩

def splitMiddle (a u v : ℝ) : ℂ := phase u*phase a+phase v*phase (-a)
@[fun_prop] lemma split_cont (a : ℝ) : Continuous (fun p : ℝ × ℝ => splitMiddle a p.1 p.2) := by unfold splitMiddle; fun_prop
lemma split_zero (σ : ℝ) : splitMiddle (movingAngle σ) 0 0 = 1 := by
  have hh : omega + conj omega = 1 := by apply Complex.ext <;> hex_coords
  by_cases h : σ<0 <;> simp [splitMiddle,movingAngle,h,ph_neg,ph_six,hh,add_comm (conj omega) omega]

/-- The three true inverse-sum charts at `H,P,Q` with one middle coordinate
held at the gap endpoint. `f` is the marked phase, `g` its actual partner. -/
theorem micro_chart {σ : ℝ} (hn : σ ≠ 0) (hs : |σ| < sixth) :
    ∃ f g : Fin 3 → ℝ → ℝ, (∀ i, f i 0=0 ∧ g i 0=σ+jAng i) ∧
      (∀ i, HasStrictDerivAt (f i) (microSpeed σ i) 0 ∧ ContinuousAt (g i) 0) ∧
      ∀ᶠ u in 𝓝 (0:ℝ), ∀ i, phase (f i u)+phase (g i u) =
        splitMiddle (movingAngle σ) u 0 + phase (σ+jAng i) ∧ det (phase (f i u)) (phase (g i u)) ≠ 0 := by
  let Z (i : Fin 3) (u : ℝ) := splitMiddle (movingAngle σ) u 0 + phase (σ+jAng i)
  have hZ (i) : HasStrictDerivAt (Z i) (Complex.I*phase (movingAngle σ)) 0 := by
    exact ((((ph_strict 0).mul_const (phase (movingAngle σ))).add_const _).add_const _).congr_deriv (by simp)
  have Z0 (i) : Z i 0 = phase 0 + phase (σ+jAng i) := by simp [Z,split_zero]
  have ht (i) : det (phase 0) (phase (σ+jAng i)) ≠ 0 := by rw [det_ph,sub_zero]; exact (micro_sign hn hs).1 i
  let C (i) := chart 0 (σ+jAng i) (ht i)
  let f (i : Fin 3) (u : ℝ) := ((C i).inv (Z i u)).1
  let g (i : Fin 3) (u : ℝ) := ((C i).inv (Z i u)).2
  have fg0 (i) : f i 0=0 ∧ g i 0=σ+jAng i := by simp only [f,g,Z0,Chart.center,and_self]
  have fg (i) : ContinuousAt (fun u => (C i).inv (Z i u)) 0 := by
    have h := (C i).smooth.continuousAt; rw [← Z0] at h; exact h.comp (hZ i).hasDerivAt.continuousAt
  refine ⟨f,g,fg0,fun i => ⟨?_,(fg i).snd⟩,eventually_all.mpr fun i => ?_⟩
  · exact ((C i).velocity (Z0 i) (hZ i)).congr_deriv (by rw [dot_I,det_ph,det_ph,sub_zero]; rfl)
  · have d : ContinuousAt (fun u => det (phase (f i u)) (phase (g i u))) 0 := by
      have h₁ : ContinuousAt (f i) 0 := (fg i).fst; have h₂ : ContinuousAt (g i) 0 := (fg i).snd
      unfold det; fun_prop
    have H := (C i).right; rw [← Z0] at H
    filter_upwards [(hZ i).hasDerivAt.continuousAt.tendsto.eventually H,d.eventually_ne (by rw [(fg0 i).1,(fg0 i).2]; exact ht i)] with u h hd
    exact ⟨h,hd⟩

end
end HNSel.Seam
