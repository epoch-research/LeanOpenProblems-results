import Submission.SeedSnapModel
import Submission.SplitJacobian

/-! Uniform width bounds for actual sparse pin/unit rows and real-to-split equation templates. -/
namespace Erdos104.SeedWidths
open MvPolynomial Finset SeedSnapModel SplitJacobian
noncomputable section

variable {α σ R : Type*} [Fintype σ] [CommRing R]

def width (p : MvPolynomial σ R) : ℕ := ∑ j, p.degreeOf j

lemma sub_bound (p q : MvPolynomial σ R) : width (p-q) ≤ width p + width q := by
  rw [width,width,width,← sum_add_distrib]
  apply sum_le_sum; intro j _; exact (degreeOf_sub_le j p q).trans (by omega)

lemma mul_bound (p q : MvPolynomial σ R) : width (p*q) ≤ width p + width q := by
  rw [width,width,width,← sum_add_distrib]
  exact sum_le_sum fun j _ => degreeOf_mul_le j p q

/-- Relabeling even a repeated tuple of template leaves into an arbitrarily large ambient
seed list cannot grow the width proportionally to that larger list. -/
theorem rename_bound [Fintype α] (p : MvPolynomial α R) (f : α → σ) :
    width (rename f p) ≤ Fintype.card α * p.totalDegree := by
  classical
  let q := rename f p
  have h0 {j : σ} (hj : j ∉ q.vars) : q.degreeOf j = 0 := by
    by_contra hn; exact hj (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  have hs : q.vars.card ≤ Fintype.card α := (card_le_card (vars_rename f p)).trans (card_image_le.trans (card_le_univ _))
  have hb := sum_le_card_nsmul q.vars (fun j => q.degreeOf j) p.totalDegree
    (fun j _ => (degreeOf_le_totalDegree q j).trans (totalDegree_rename_le f p))
  change (∑ j, q.degreeOf j) ≤ _
  rw [← sum_subset (subset_univ q.vars) (fun j _ hj => h0 hj)]
  exact hb.trans (Nat.mul_le_mul_right _ hs)

/-- Scalar numerator plus denominator width of a chosen rational coordinate. -/
def cost (a : Expr (MvPolynomial σ R)) := width a.num + width a.den
lemma cost_sub (a b : Expr (MvPolynomial σ R)) : cost (a.sub b) ≤ 2 * (cost a + cost b) := by
  have h₁ := sub_bound (a.num*b.den) (b.num*a.den)
  have h₂ := mul_bound a.num b.den; have h₃ := mul_bound b.num a.den; have h₄ := mul_bound a.den b.den
  simp only [cost,Expr.sub]; omega
lemma cost_mul (a b : Expr (MvPolynomial σ R)) : cost (a.mul b) ≤ cost a + cost b := by
  have h₁ := mul_bound a.num b.num; have h₂ := mul_bound a.den b.den
  simp only [cost,Expr.mul]; omega

variable {I J : Type*} (i₀ i₁ : I) (j₁ : J) {inc : I → J → Prop}

/-- Quantitative numerator width of EACH properness, incidence and pin row actually used in
`SeedSnapModel.exists_model`; the number of these rows is irrelevant. -/
theorem row_width (d : Chart σ I J) (D : ℕ) (hd : ∀ l, cost (d l).z ≤ D ∧ cost (d l).w ≤ D)
    (r : Constraint inc) : width (row i₀ i₁ j₁ d r) ≤ 8*D := by
  rcases r with ⟨⟨i,j⟩,hij⟩|(_|_)|u
  · have hz := cost_sub (d (.inl i)).z (d (.inr j)).z; have hw := cost_sub (d (.inl i)).w (d (.inr j)).w
    have hc := cost_mul ((d (.inl i)).z.sub (d (.inr j)).z) ((d (.inl i)).w.sub (d (.inr j)).w)
    have hD := hd (.inl i); have hD' := hd (.inr j)
    have ht : cost (chordRat d (.inl i) (.inr j)) ≤ 8 * D := by unfold chordRat; omega
    exact (sub_bound _ _).trans ht
  · have h := (hd (.inl i₀)).1; unfold cost at h; change width (d _).z.num ≤ _; omega
  · have h := (hd (.inl i₀)).2; unfold cost at h; change width (d _).w.num ≤ _; omega
  · have hz := cost_sub (d (.inl i₁)).z (d (.inr j₁)).z
    have hD := (hd (.inl i₁)).1; have hD' := (hd (.inr j₁)).1
    exact (sub_bound _ _).trans (by change cost _ ≤ _; omega)

/-- Freezing a site-arity template and then relabeling its sites gives exactly the same
split polynomial as relabeling the Cartesian equation and changing coordinates globally. -/
lemma split_rename (c : R →+* ℝ) (f : α → I) (p : SplitJacobian.Poly α R) :
    split c (rename (Prod.map f id) p) = rename (Prod.map f id) (split c p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => rcases i with ⟨s,b⟩; cases b <;> simp [hp,inVar]

/-- In particular a fixed real triple score is still a fixed six-input split score with
width bounded independently of the ambient number of sites. -/
theorem split_rename_bound [Fintype α] [Fintype I] (c : R →+* ℝ) (f : α → I) (p : SplitJacobian.Poly α R) :
    width (split c (rename (Prod.map f id) p)) ≤ (Fintype.card α*2) * (split c p).totalDegree := by
  rw [split_rename]
  simpa using rename_bound (split c p) (Prod.map f id)

end
end Erdos104.SeedWidths
