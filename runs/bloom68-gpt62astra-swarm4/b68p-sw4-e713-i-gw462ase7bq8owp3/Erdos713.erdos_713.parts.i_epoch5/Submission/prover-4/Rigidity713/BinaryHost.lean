import Submission.Rigidity713.ChartDefs

/-! # The affine polarity graph

The two coordinates of a vertex can be read either as point coordinates or as
line parameters. Incidence is symmetric, and only loops are discarded.
-/

open SimpleGraph Finset Fintype
open scoped Classical

namespace Rigidity713.Binary

abbrev XY (K : Type*) := K × K

variable {K : Type*} [Field K]

/-- Incidence before discarding the loops of the polarity. -/
def Inc (P L : XY K) : Prop := P.2 + L.2 = P.1 * L.1

lemma Inc.symm {P L : XY K} (h : Inc P L) : Inc L P := by
  simpa only [Inc, add_comm L.2, mul_comm L.1] using h

lemma Inc.snd_eq {P L : XY K} (h : Inc P L) : P.2 = P.1 * L.1 - L.2 :=
  eq_sub_of_add_eq h

/-- Along a line the first coordinate determines the point. By symmetry, at
one point the slope determines the line. -/
lemma eq_of_fst {P Q L : XY K} (hP : Inc P L) (hQ : Inc Q L) (he : P.1 = Q.1) :
    P = Q :=
  Prod.ext he (by rw [hP.snd_eq, hQ.snd_eq, he])

private lemma difference {P Q L : XY K} (hP : Inc P L) (hQ : Inc Q L) :
    P.2 - Q.2 = (P.1 - Q.1) * L.1 := by
  rw [hP.snd_eq, hQ.snd_eq]; ring

/-- Two distinct points determine at most one line. -/
lemma line_unique {P Q L M : XY K} (hne : P ≠ Q) (hp : Inc P L) (hq : Inc Q L)
    (hp' : Inc P M) (hq' : Inc Q M) : L = M := by
  have hd : P.1 - Q.1 ≠ 0 := sub_ne_zero.mpr (fun e => hne (eq_of_fst hp hq e))
  exact eq_of_fst hp.symm hp'.symm
    (mul_left_cancel₀ hd ((difference hp hq).symm.trans (difference hp' hq')))

/-- The simple graph on a single copy of the affine plane. -/
def host (K : Type*) [Field K] : SimpleGraph (XY K) where
  Adj P Q := P ≠ Q ∧ Inc P Q
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

theorem host_linear : Linear (host K) :=
  fun hne hp hq hp' hq' => line_unique hne hp.2 hq.2 hp'.2 hq'.2

/-- For each first coordinate other than `P.1` there is a distinct neighbour. -/
theorem host_degree [Fintype K] (P : XY K) : card K - 1 ≤ (host K).degree P := by
  let f (x : {z : K // z ≠ P.1}) : (host K).neighborSet P :=
    ⟨(x.val, P.1 * x.val - P.2),
      ⟨fun h => x.property (congrArg Prod.fst h).symm, by simp [Inc]⟩⟩
  have hi : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun Q : (host K).neighborSet P => Q.val.1) h)
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_subtype_compl, card_neighborSet_eq_degree] at hc
  simpa using hc

theorem host_edges [Fintype K] : (card K)^2 * (card K - 1) ≤ 2 * (host K).edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges]
  calc
    _ = ∑ _ : XY K, (card K - 1) := by simp [XY, pow_two]
    _ ≤ _ := sum_le_sum fun P _ => host_degree P

end Rigidity713.Binary
