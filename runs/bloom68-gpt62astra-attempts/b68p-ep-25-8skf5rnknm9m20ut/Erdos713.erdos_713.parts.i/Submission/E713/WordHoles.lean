import Submission.E713.WordProb
import Submission.E713.WordPath

/-! # Hole costs in the four-state coordinates -/
namespace E713.Word
open Round Shadow
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] (D : Steiner V)

lemma edge_hole (i : Fin 4) : prob (fun x : States V ↦ ¬ D.Defined (x i, x (i+1))) =
    (D.holes : ℝ) / size V ^ 2 := by
  let f (a b : V) := bit (¬ D.Defined (a,b))
  have H : av (fun a ↦ av (f a)) = (D.holes : ℝ)/size V^2 := by
    rw [← av_prod (fun p : V × V ↦ f p.1 p.2)]
    change prob (fun p : V × V ↦ ¬ D.Defined p) = _
    rw [prob_hits]; simp [Steiner.holes,Round.loss,size,sq]
  unfold prob; rw [av_four]; fin_cases i
  · change av (fun a ↦ av fun b ↦ av fun _ : V ↦ av fun _ : V ↦ f a b) = _
    simpa only [av_const] using H
  · change av (fun _ : V ↦ av fun b ↦ av fun c ↦ av fun _ : V ↦ f b c) = _
    simpa only [av_const] using H
  · change av (fun _ : V ↦ av fun _ : V ↦ av fun c ↦ av fun d ↦ f c d) = _
    simpa only [av_const] using H
  · change av (fun a ↦ av fun _ : V ↦ av fun _ : V ↦ av fun d ↦ f d a) = _
    simp only [av_const]; exact (av_swap f).symm.trans H

lemma invalid_bound : prob (fun x ↦ ¬ Valid D x) ≤ 4*((D.holes : ℝ) / size V^2) := by
  simpa [size] using prob_cover (P := fun x ↦ ¬ Valid D x) (fun i x ↦ ¬ D.Defined (x i,x (i+1)))
    (fun _ h ↦ Classical.not_forall.mp h) (fun i ↦ (edge_hole D i).le)

end
end E713.Word
