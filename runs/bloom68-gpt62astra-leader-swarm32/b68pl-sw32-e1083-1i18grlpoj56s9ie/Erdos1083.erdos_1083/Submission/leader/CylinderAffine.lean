import Submission.Cylinder
import Submission.AffineDegree

/-! # Canonical affine degree and dimension at the root of a cylindrical descent -/

namespace Erdos1083.Cylinder

open MvPolynomial Erdos1083.Hilbert Erdos1083.Affine Erdos1083.BezoutCut

variable {σ τ K : Type*} [Fintype σ] [Fintype τ] [Field K]

lemma affine_dim (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    dim K (cylinder τ I) = dim K I + Fintype.card τ := dim_cylinder _

lemma upper (I : Ideal (MvPolynomial σ K)) [I.IsPrime] (e : ℕ) (h : Upper I e) :
    Upper (cylinder τ I) e := by
  intro n
  rw [affine_dim]
  change imageHilbert (Ideal.Quotient.mkₐ K (cylinder τ I)) n ≤ _
  rw [hilbert_quotient]
  exact upper_cylinder _ _ _ h n

lemma lower (I : Ideal (MvPolynomial σ K)) [I.IsPrime] (e : ℕ) (h : Lower I e) :
    Lower (cylinder τ I) e := by
  obtain ⟨t,ht⟩ := h
  use t
  intro n
  rw [affine_dim]
  change _ ≤ imageHilbert (Ideal.Quotient.mkₐ K (cylinder τ I)) (n+t)
  rw [hilbert_quotient]
  exact lower_cylinder _ _ _ _ ht n

/-- Exact `HasDegree` witness on the whole extended variety. -/
lemma hasDegree (I : Ideal (MvPolynomial σ K)) [I.IsPrime] {e : ℕ} (h : HasDegree I e) :
    HasDegree (cylinder τ I) e := ⟨upper I e h.upper, lower I e h.lower⟩

/-- For the root budget, only an upper witness is needed. With a matching lower witness,
`degree_eq_of_bounds (hasDegree I h)` and `degree_eq_of_bounds h` give equality. -/
lemma degree_le (I : Ideal (MvPolynomial σ K)) [I.IsPrime] (h : ∃ e, Upper I e) :
    degree (cylinder τ I) ≤ degree I := by
  have hu : Upper I (degree I) := Nat.sInf_mem (s := {e | Upper I e}) h
  exact Nat.sInf_le (s := {e | Upper (cylinder τ I) e}) (upper I _ hu)

end Erdos1083.Cylinder
