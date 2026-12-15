import Submission.Regularize
import Submission.Topology
import Submission.Square
import Submission.Pentagon

/-! # Obstruction to five measurable color classes, even modulo null sets -/

open MeasureTheory Set
namespace HN

lemma Paint.impossible {S : Cover} (P : Paint S) : False := by
  obtain ⟨x,hx⟩ := Topo.junction S P.closed P.covers P.small P.thin P.rare
  have sym (i j : C) (h : link S x i j) : link S x j i := by
    unfold link at *
    rwa [inter_comm]
  obtain ⟨f,h₁,h₂,h₃ | ⟨h₃,h₄|⟨h₄,h₅⟩⟩⟩ := cycle_of_not_exact (link S x) sym hx
  · exact no_triangle P x (f 0) (f 1) (f 2) (by simp) (by simp) (by simp) h₁ h₂ h₃
  · exact no_square P x f h₁ h₂ h₃ h₄
  · exact no_pentagon P x f h₁ h₂ h₃ h₄ h₅

theorem obstruction (A : Fin 5 → Set ℂ) (hm : ∀ i, MeasurableSet (A i))
    (hc : ∀ᵐ x ∂(volume : Measure ℂ), ∃ i, x ∈ A i)
    (he : ∀ i, Regular.Apart (A i) (A i)) : False := by
  obtain ⟨O,ho,hd,-,hp⟩ := Regular.dense_open A hm hc he
  exact (mk_paint O ho hd hp).impossible

end HN
