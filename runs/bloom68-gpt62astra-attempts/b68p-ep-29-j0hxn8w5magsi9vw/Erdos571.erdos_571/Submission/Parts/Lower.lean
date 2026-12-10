import Submission.Parts.IncidenceLower
import Submission.Parts.IncidenceFinite
import Submission.Parts.LowerFinite
import Submission.Parts.LowerDensity

/-! Polynomial incidence lower bound for clean powers of finite rooted templates. -/

namespace ET
open LowerBound

/-- Some clean power has extremal number at least of order `n^(2-|A|/|E|)`.
 The polynomial is chosen once over the algebraic closure of the binary field. -/
theorem lower (P : Pat) (ha : 0 < Fintype.card P.A)
    (hab : Fintype.card P.A ≤ Fintype.card P.E) :
    ∃ t : ℕ, 0 < t ∧ Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (n : ℝ) ^ (2 - (Fintype.card P.A : ℝ) / (Fintype.card P.E : ℝ)))
      (fun n : ℕ => (SimpleGraph.extremalNumber n (P.graph t) : ℝ)) := by
  classical
  obtain ⟨t,ht,f,hf⟩ := free_polynomial_host Ground P ha hab
  obtain ⟨Q,hQ,hs⟩ := polynomial_subfields f
  refine ⟨t,ht,densify (ha.trans_le hab) hab hQ _ ?_⟩
  intro m hm n hn
  obtain ⟨S,hS,hc,hcoeff⟩ := hs m hm
  let : Fintype S := Fintype.ofFinite S
  have hcard : Fintype.card S = Q^m := Nat.card_eq_fintype_card.symm.trans hc
  let : Nonempty P.A := Fintype.card_pos_iff.mp ha
  have he := restricted_bound f hf S hcoeff (n := n) (by simpa [hcard, card_space P hab] using hn)
  simpa only [hcard, Input, Fintype.card_sum, card_space P hab, Extra, Fintype.card_fin] using he

end ET
