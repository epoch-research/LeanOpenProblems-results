import Submission.RealScheme
import Submission.Lower
import Submission.LiftConnected

/-! Realize a scheme by applying the pattern lower bound to a sufficiently high
rooted power and then transferring it to the oriented upper witness. -/

namespace Erdos571.Rooted

open SimpleGraph Fintype Filter Asymptotics

/-- Forget the orientation data, retaining the endpoints and the independent roots. -/
private def OG.asPattern {R A B : Type} (T : OG (R ⊕ A) B) (ht : T.Touches) :
    Aux.Pattern R A B where
  l := T.l
  r := T.r
  edges_inj := T.inj
  loopless b he := Bool.false_ne_true <| (T.hl b).symm.trans ((congrArg T.side he).trans (T.hr b))
  touches := ht

private theorem pattern_blow_eq {R A B : Type} (T : OG (R ⊕ A) B) (ht : T.Touches) (Z : Type) :
    (T.asPattern ht).blow Z = (T.blow Z ht).G := by
  have hi (z : Z) (v : R ⊕ A) : Aux.incl z v = incl z v := by cases v <;> rfl
  apply congrArg fromEdgeSet
  apply congrArg Set.range
  funext p
  change s(Aux.incl p.1 (T.l p.2), Aux.incl p.1 (T.r p.2)) = s(incl p.1 (T.l p.2), incl p.1 (T.r p.2))
  rw [hi, hi]

/-- Every scheme with `0 < a ≤ b` yields a finite bipartite witness with exponent `2-a/b`. -/
theorem realize_scheme {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (h : Scheme a b) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (SimpleGraph.extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b)) := by
  classical
  obtain ⟨R, A, B, _, _, _, T, ht, hA, hB, hupper⟩ := h
  have : Nonempty A := card_pos_iff.mp (hA ▸ ha)
  obtain ⟨s, hs⟩ := (T.asPattern ht).power_lower (by rwa [hA, hB])
  have hlo := hs (s + 1) (Nat.le_succ s)
  rw [pattern_blow_eq, hA, hB] at hlo
  obtain ⟨V, E, _, _, H, _, _, ⟨f⟩, hup⟩ := hupper (s + 1) (Nat.zero_lt_succ _)
  have htheta : (fun n : ℕ => (extremalNumber n H.G : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b)) := by
    refine ⟨hup, hlo.trans_le (fun n => ?_)⟩
    simp only [Real.norm_natCast]
    exact_mod_cast f.contains.extremalNumber_le (n := n)
  let e := Fintype.equivFin V
  let i := Iso.map e H.G
  refine ⟨card V, H.G.map e, (colorable_congr i).mp H.G_bipartite, ?_⟩
  simpa only [← extremalNumber_congr_right i] using htheta

end Erdos571.Rooted
