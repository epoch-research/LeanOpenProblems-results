import Submission.CKForce
import Submission.CKExact
import Submission.CKPower
import Submission.CKPowerModel
import Submission.CKTemplateColor
import Submission.CKTemplateCount
import Submission.RegularizedUpper

/-! # Anchored subdivision preserves the extremal upper-bound invariant

Apply the heavy/light forcing theorem to each positive power of the old
template. Its anchored subdivided model contains the same power of the new
template, and the free vertex and edge counts give the claimed exponent.
-/
open SimpleGraph Filter Fintype Asymptotics
namespace Erdos571.CK

/-- Inductive step on realized upper estimates for proper finite rooted powers. -/
theorem exact_step (a b : ℕ) (h : Exact a b) (ha : 0 < a) (hab : a ≤ b) (l : ℕ) :
    Exact (a + l*b) (a + (l+1)*b) := by
  classical
  obtain ⟨R, I, hR, hI, T, c, hn, hconn, hc, hi, hIa, hTb, hO⟩ := h
  let _ : Fintype R := hR
  let _ : Fintype I := hI
  let _ : Nonempty R := hn
  have hcol : IsColor T c := hc
  refine ⟨NewR c, NewI T c l, inferInstance, inferInstance, transform T c l,
    transColor T c l, inferInstance, transform_connected T c l (fun {x y} hxy ↦ hc hxy) hconn,
    (fun {_ _} hxy ↦ transColor_proper T c l hxy), transform_root_indep T c l hi, ?_, ?_, ?_⟩
  · rw [transform_card_inner T c l hcol, hIa, hTb]
  · rw [transform_card_edges T c l hcol, hIa, hTb]
  · intro t ht
    let _ : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
    let δ : ℝ := (a:ℝ)/b
    have hb' : (0:ℝ) < b := by exact_mod_cast lt_of_lt_of_le ha hab
    have ha' : (0:ℝ) < a := by exact_mod_cast ha
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ' : δ ≤ 1 := by apply (div_le_one hb').2; exact_mod_cast hab
    have hforce := force_model_of_old_upper (Rooted.power T (Fin t)) (poweredColor c (Fin t))
      (poweredColor_proper T c (Fin t) hcol) (power_connected T (Fin t) hconn)
      l δ hδ hδ' (hO t ht)
    rw [← transform_exponent ha hab l]
    apply extremal_upper_of_bipartite_almost_regular _ _ (by positivity)
    intro K hK
    obtain ⟨C, hC⟩ := hforce K hK
    refine ⟨C,?_⟩
    intro V _ _ G _ hbi hratio hdeg
    obtain ⟨Q⟩ := hC G hbi hratio hdeg
    exact power_contained_of_anchorModel T c l hi Q

end Erdos571.CK
