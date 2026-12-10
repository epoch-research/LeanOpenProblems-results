import Submission.Transfer
import Submission.CellStep
import Submission.Signatures
import Submission.Extremal

/-! Combining the upper transfer with the clean-power lower bound. A cell with
`a` private vertices and `b` edges targets the exponent `2-a/b`. Subdividing
each edge `k` times and attaching the private hooks sends the signature to
`(a + k*b, (k+1)*b + a)`. This rule reaches every positive signature `a ≤ b`.

The upper bound is `forceCable`: in an almost regular host, many short paths
with the same ends allow direct routing of the subdivided pattern. Otherwise,
fix the two ends of long paths with bounded subpath multiplicities. These
fixed vertices serve as hooks, and the central portions thin to an ordinary
link graph in which all edges lift to paths with disjoint interiors.

For the lower bound `fieldLower` uses bipartite polynomial evaluation graphs.
A tuple of clean sheets with given roots gives linear conditions on the
coefficients. The finite polynomial charts for these systems leave a
nonzero relation on the coefficients and marks; specializing coefficients
and using the polynomial grid bound rules out a fixed power. `finishCell`
interpolates the edge lower bound between consecutive field orders.
-/

namespace E571
open SimpleGraph

private lemma step_exp (a b k : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    1 - ((a:ℝ) + k*b)/(((k:ℝ)+1)*b + a) = 1 / ((k:ℝ)+2-(1-(a:ℝ)/b)) := by
  have hb : (0:ℝ) < b := by exact_mod_cast ha.trans_le hab
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hd : 0 < ((k:ℝ)+1)*b+a := by positivity
  have hd' : (0:ℝ) < (k:ℝ)+2-(1-(a:ℝ)/b) := by
    linarith [div_pos ha' hb, Nat.cast_nonneg (α:=ℝ) k]
  apply (eq_div_iff hd'.ne').mpr
  field_simp [hb.ne', hd.ne']
  ring

/-- Positive powers have the required forcing bound, simultaneously for each fixed
sheet count (the constant in `Forces` may depend on that count). -/
theorem cellForSignature (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ F : Cell, Fintype.card F.U = a ∧ Fintype.card F.E = b ∧
      (∀ t, 0 < t → (F.pow t).Rigid) ∧ (∀ t, 0 < t → Forces (F.pow t) (1-(a:ℝ)/b)) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h B ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · obtain ⟨F,hU,hE,hr,hf⟩ := baseCell a ha
      refine ⟨F,hU,hE,hr,?_⟩
      have h0 : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
      simpa [h0] using hf
    · obtain ⟨a',b,k,ha',hab',hb,haeq,hBeq⟩ := prevSignature a B ha hlt
      obtain ⟨F,hU,hE,rig,force⟩ := ih b hb a' ha' hab'
      obtain ⟨F',hU',hE',rig',into⟩ := cellStep F k (by rw [hE]; omega) (by rwa [hU]) rig
      refine ⟨F', by rw [hU',hU,hE,haeq], by rw [hE',hU,hE,hBeq], rig', ?_⟩
      intro t ht
      have hbpos : (0:ℝ) < b := by exact_mod_cast ha'.trans_le hab'
      have hs : 0 ≤ 1 - (a':ℝ)/b := sub_nonneg.mpr ((div_le_one₀ hbpos).mpr (by exact_mod_cast hab'))
      have hs' : 1 - (a':ℝ)/b < 1 := sub_lt_self _ (div_pos (by exact_mod_cast ha') hbpos)
      obtain ⟨C,hC,f⟩ := forceCable (F.pow t) k _ (rig t ht) (FieldConstruction.power_edges_injective F t)
        hs hs' (force t ht)
      have hstep : 1 - (a:ℝ)/B = 1 / ((k:ℝ)+2-(1-(a':ℝ)/b)) := by
        rw [haeq, hBeq]; push_cast; exact step_exp a' b k ha' hab'
      rw [hstep]
      refine ⟨C,hC,?_⟩
      intro V _ G _ hG
      exact into t ht G (f G hG)

/-- Every requested rational gives a positive integral signature. -/
theorem rational_exponent (α : ℚ) (hα : 1 ≤ α) (hα' : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      Asymptotics.IsTheta Filter.atTop (fun n : ℕ => (extremalNumber n G : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (α : ℝ)) := by
  let δ : ℚ := 2 - α
  have hδ : 0 < δ := sub_pos.mpr hα'
  have hδ' : δ ≤ 1 := by dsimp [δ]; linarith
  let a := δ.num.toNat
  let b := δ.den
  have hnum : 0 < δ.num := Rat.num_pos.mpr hδ
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := δ.den_pos
  have hid : (a:ℤ) = δ.num := Int.toNat_of_nonneg hnum.le
  have hid' : (a:ℝ) = (δ.num:ℝ) := by exact_mod_cast hid
  have hval : (δ:ℝ) = (a:ℝ)/b := by rw [Rat.cast_def, hid']
  have hle : (δ:ℝ) ≤ 1 := by exact_mod_cast hδ'
  have hab : a ≤ b := by
    rw [hval] at hle
    exact_mod_cast (div_le_one₀ (show 0 < (b:ℝ) by exact_mod_cast hb)).mp hle
  have hexp : (α:ℝ) = 2 - (a:ℝ)/b := by rw [← hval]; simp [δ]
  obtain ⟨F,hU,hE,_,force⟩ := cellForSignature a b ha hab
  rw [hexp]
  exact finishCell a b F hU hE ha hab force

end E571
