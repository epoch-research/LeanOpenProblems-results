import Submission.DoubleBound

/-! # A finite test by decomposition into divisor weights

For each rectangle the same weight `w` is written using extracted
divisors `q` and remaining positive kernels `P`. Their sum of main terms
must be one. The replacement kernels `G` need not have smooth support.
The terms in the test are (a) model discrepancies with `P` replaced by
`G`, (b) the pairing and diagonals, and (c) correlations at nonzero lags.
-/

namespace Erdos1057.Dispersion
open Finset
noncomputable section

structure Box where
  A : Finset ℕ
  B : Finset ℕ
  a : ℕ → ℝ
  b : ℕ → ℝ

namespace Box
variable (D : Box)

def value (w : ℕ → ℝ) := ∑ m ∈ D.A, ∑ n ∈ D.B, (w (m*n)-1) * (D.a m * D.b n)

/-- A single term with extracted divisors `q`, main term `c`, positive
kernel `P` and comparison kernel `G`. -/
structure Term where
  p : Piece
  γ : ℤ → ℝ
  c : ℝ
  P : ℤ → ℝ
  G : ℤ → ℝ
  hM : ∀ m ∈ D.A, (m : ℤ) ∈ p.V.M
  hN : p.V.N = D.B.image (fun n : ℕ => (n : ℤ))
  hA : ∀ m ∈ D.A, ∀ q ∈ p.V.Q, p.A (m,q) * p.V.W m = D.a m * γ q
  hA' : ∀ m ∈ p.V.M, m ∉ D.A.image (fun n : ℕ => (n : ℤ)) → ∀ q ∈ p.V.Q, p.A (m,q) = 0
  hB : ∀ n ∈ D.B, p.V.β n = D.b n
  hJ : ∀ y ∈ p.V.Y, p.V.J y = P y - G y

variable {D} (t : Term D)

def Term.label (K : ℤ → ℝ) (z : ℕ) : ℝ :=
  ∑ q ∈ t.p.V.Q, ∑ y ∈ t.p.V.Y, if (z:ℤ) = q*y+1 then t.γ q * K y else 0

def Term.mainError (K : ℤ → ℝ) : ℝ :=
  ∑ m ∈ D.A, ∑ n ∈ D.B, (t.label K (m*n)-t.c) * (D.a m * D.b n)

private lemma Term.score_eq :
    t.p.score = ∑ m ∈ D.A, ∑ n ∈ D.B,
      (t.label t.P (m*n) - t.label t.G (m*n)) * (D.a m * D.b n) := by
  let img (S : Finset ℕ) := S.image fun i : ℕ => (i : ℤ)
  have hi (S : Finset ℕ) : Set.InjOn (fun i : ℕ => (i : ℤ)) ↑S :=
    fun _ _ _ _ h => Int.ofNat_inj.mp h
  have hM : img D.A ⊆ t.p.V.M := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    exact t.hM n hn
  unfold Piece.score Rows.domain
  rw [sum_product, ← sum_subset hM]
  · unfold img
    rw [sum_image (hi _)]
    refine sum_congr rfl fun m hm => ?_
    simp only [Rows.right,t.hN,sum_image (hi _),mul_sum, label,← sum_sub_distrib,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => sum_congr rfl fun q hq => sum_congr rfl fun y hy => ?_
    rw [t.hA m hm q hq,t.hB n hn,t.hJ y hy,Nat.cast_mul]
    split <;> ring
  · intro m hm hne
    refine sum_eq_zero fun q hq => ?_
    rw [t.hA' m hm hne q hq, zero_mul,zero_mul]

theorem Term.decompose : t.mainError t.P = t.mainError t.G + t.p.score := by
  rw [t.score_eq]
  simp only [mainError,← sum_add_distrib]
  exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring

structure Test (D : Box) (w : ℕ → ℝ) where
  T : Finset ℕ
  terms : ℕ → D.Term
  density : ∑ i ∈ T, (terms i).c = 1
  extract : ∀ m ∈ D.A, ∀ n ∈ D.B,
    w (m*n) = ∑ i ∈ T, (terms i).label (terms i).P (m*n)

variable {w : ℕ → ℝ} (H : D.Test w)

def Test.expansion : Expansion (D.value w) where
  T := H.T
  P i := (H.terms i).p
  model i := (H.terms i).mainError (H.terms i).G
  eq := by
    simp only [← Term.decompose]
    simp only [Term.mainError,value]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun m hm => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    rw [← sum_mul, sum_sub_distrib,H.density,H.extract m hm n hn]

def Test.cost := H.expansion.cost

lemma Test.estimate : |D.value w| ≤ H.cost := H.expansion.estimate

end Box
end
end Erdos1057.Dispersion
