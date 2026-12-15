import Submission.Balanced
import Submission.FirstDiagonal
import Submission.Grouped
import Submission.DoubleBound

/-! # Numerical cost of double dispersion with divisor-bounded coefficients

At each split the first diagonal, second diagonal and grouped coefficient
norm are charged explicitly. `Uniform` is the only cancellation assumption
at this stage. The sum of the sizes of the cutoff coefficients, rather than
the number of cutoffs, controls the cost of partial summation.
-/

namespace Erdos1057.Dispersion
open Finset
noncomputable section

inductive Shape (S : Finset Key) (Z : Finset Pair) where
  | short (X : ℕ) (hx : 1 ≤ X) (T : Finset ℤ) (h : Balanced.Range S Z X T)
  | long (X H : ℕ) (hH : H ≤ X) (h : Region S Z X H)

variable {S : Finset Key} {Z : Finset Pair}

def Shape.loss (sh : Shape S Z) (k : ℕ) (C : ℝ) : ℝ := match sh with
  | .short X _ T _ => 2 * (T.card * C^2 * pairCost X 1 (3+k*4))
  | .long X H _ _ => C^2 * pairCost X H (2+2*k*2)

lemma Shape.estimate (sh : Shape S Z) {k : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (g : Pair → ℝ) (hg : ∀ z ∈ Z, |g z| ≤ C * (τ z.1.natAbs * τ z.2.natAbs)^k) :
    squareDiagonal S Z g ≤ sh.loss k C := by
  cases sh with
  | short _ hx _ h => exact Balanced.diagonal_bound h hx g hg
  | long _ _ hh h => exact diagonal_unbalanced h hh hc g hg

variable {V : Rows} {L : SplitLabel} {st : Stage V L}

/-- All size assumptions for a split of the left kernel. -/
structure Data (st : Stage V L) where
  X : ℕ
  N : ℕ
  R : ℕ
  k : ℕ
  C : ℝ
  B : ℕ → ℝ
  hx : 1 ≤ X
  hc : 0 ≤ C
  hb : ∀ t ∈ st.sep.T, 0 ≤ B t
  first : V.FirstRange L X
  outer : Limits (V.distinct L) N R
  shape : Shape st.frame.S (V.pairs L)
  raw : ∀ u ∈ V.contributing L, |V.W u.2.2 * V.coeff L u.1 * V.val L u.2.1| ≤
    C * (τ u.1.1.1.1.natAbs * τ u.1.1.2.natAbs * τ u.2.1.1.natAbs * τ u.2.1.2.natAbs)^k
  coeff : ∀ t ∈ st.sep.T, ∀ u ∈ V.distinct L,
    |st.sep.coef t u| ≤ B t * (τ u.1.1.1.natAbs * τ u.1.1.2.natAbs * τ u.1.2.natAbs)^k
  vals : ∀ t ∈ st.sep.T, ∀ z ∈ V.pairs L,
    |st.sep.values t z| ≤ C * (τ z.1.natAbs * τ z.2.natAbs)^k

def Uniform (st : Stage V L) (E : ℝ) : Prop :=
  ∀ t ∈ st.sep.T, ∀ fa ∈ st.frame.F, ∀ h ∈ st.frame.H,
    |correlation st.frame.S (V.pairs L) (st.sep.values t) fa h| ≤ E

namespace Data
variable (d : Data st)

def outerLoss := ((d.R:ℝ) * (1+Real.log d.R)^(2^(d.k*2+1))) *
    pairCost d.N d.N (1+(2*d.k*2+1))

def innerLoss (E : ℝ) := d.shape.loss d.k d.C + st.frame.F.card * (st.frame.H.card * E)

def loss (E : ℝ) := d.C * pairCost d.X 1 (3+4*d.k) +
    (∑ t ∈ st.sep.T, d.B t) * Real.sqrt (d.outerLoss * d.innerLoss E)

lemma bound_one {E : ℝ} (hu : Uniform st E) (t : ℕ) (ht : t ∈ st.sep.T) :
    st.frame.cost (V.distinct L) (st.sep.coef t) (st.sep.values t) ≤
      d.B t * Real.sqrt (d.outerLoss * d.innerLoss E) := by
  have he : st.frame.first (V.distinct L) (st.sep.coef t) ≤ d.B t^2 * d.outerLoss := by
    unfold outerLoss
    rw [← mul_assoc]
    exact d.outer.estimate _ (d.hb t ht) _ (d.coeff t ht)
  have hi : st.frame.second (st.sep.values t) ≤ d.innerLoss E := by
    refine add_le_add (d.shape.estimate d.hc _ (d.vals t ht)) ?_
    have hm := sum_le_sum (s := st.frame.F) (fun fa hf => sum_le_sum (hu t ht fa hf))
    simpa only [sum_const,nsmul_eq_mul] using hm
  have h₁ : 0 ≤ st.frame.first (V.distinct L) (st.sep.coef t) :=
    sum_nonneg fun _ _ => sq_nonneg _
  have h₂ : 0 ≤ st.frame.second (st.sep.values t) :=
    le_trans (sum_nonneg fun _ _ => sq_nonneg _) (st.frame.second_bound _)
  unfold Frame.cost
  have h := Real.sqrt_le_sqrt (mul_le_mul he hi h₂ (h₁.trans he))
  rwa [mul_assoc (d.B t ^ 2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (d.hb t ht)] at h

theorem bound {E : ℝ} (hu : Uniform st E) : st.cost ≤ d.loss E := by
  unfold loss
  rw [sum_mul]
  exact add_le_add (Rows.diagonal_bound d.first d.hx d.hc d.raw) (sum_le_sum (d.bound_one hu))

end Data

/-- The residual pairing is zero for a direct factorization of the
centered kernel; otherwise it is an extra model estimate. -/
structure Costs (p : Piece) where
  d : ∀ i (hi : i ∈ p.T), Data (p.S i hi)
  E : ℕ → ℝ
  h : ∀ i (hi : i ∈ p.T), Uniform (p.S i hi) (E i)

variable {p : Piece} (c : Costs p)

def Costs.loss := Real.sqrt (p.energy * (|p.pairing| +
   ∑ i ∈ p.T.attach, (c.d i i.property).loss (c.E i)))

lemma Costs.bound : p.cost ≤ c.loss := by
  have hp : 0 ≤ p.energy := sum_nonneg fun u hu =>
    mul_nonneg (p.hW _ (mem_product.mp hu).1) (sq_nonneg _)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (sum_le_sum fun i _ => (c.d i i.property).bound (c.h i i.property))) hp)

end
end Erdos1057.Dispersion
