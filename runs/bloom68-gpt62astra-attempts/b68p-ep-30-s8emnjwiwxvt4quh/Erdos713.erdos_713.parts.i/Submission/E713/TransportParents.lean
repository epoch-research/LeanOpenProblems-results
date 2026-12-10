import Submission.E713.TransportSampling

/-! # Retaining parent pairs with a uniform successful-triple denominator -/
namespace E713.Pack.Transport
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R K A : ℕ} {E : Bottom G}

noncomputable def kept (G : SimpleGraph V) (E : Bottom G) (R A : ℕ) :=
  univ.filter fun q => R^6 ≤ A*(good G E q).card

theorem good_pos (pos : 0 < R) {q : V × V} (h : q ∈ kept G E R A) : 0 < (good G E q).card := by
  have lo := (mem_filter.mp h).2
  by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,mul_zero] at lo; exact (not_lt_of_ge lo) (pow_pos pos 6)

/-- In particular each retained pair has order `R²` children. -/
theorem kept_dense (win : Window G R K) (pos : 0 < R) {q : V × V} (h : q ∈ kept G E R A) :
    R^2 ≤ A*K^4 * (children G E q).card := by
  have lo : R^6 ≤ A*(good G E q).card := (mem_filter.mp h).2
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 4)
  nlinarith only [lo,Nat.mul_le_mul_left A (good_le win E q)]

/-- The threshold costs at most one `R⁶` per possible ordered pair, in
the scaled sum. Convert the retained triples back into joined incidences. -/
theorem kept_joined (win : Window G R K) (pos : 0 < R) {b : ℕ}
    (mass : R^10 ≤ b * ∑ q, (good G E q).card) :
    R^6 ≤ (2*b*K^4) * ∑ q ∈ kept G E R (2*b), (children G E q).card := by
  classical
  let A := 2*b
  let g := fun q => (good G E q).card
  let S := kept G E R A
  have pt (q : V × V) : A*g q ≤ R^6 + if R^6 ≤ A*g q then A*g q else 0 := by split_ifs <;> omega
  have up : A * (∑ q, g q) ≤ Fintype.card (V × V)*R^6 + A * ∑ q ∈ S, g q := calc
    _ ≤ ∑ q, (R^6 + if R^6 ≤ A*g q then A*g q else 0) := by rw [mul_sum]; exact sum_le_sum fun q _ => pt q
    _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [S,kept,g,mul_sum]
  have sub : (∑ q ∈ S, g q) ≤ (K*R)^4 * ∑ q ∈ S, (children G E q).card := by
    rw [mul_sum]; exact sum_le_sum fun q _ => good_le win E q
  change R^10 ≤ b * ∑ q, g q at mass
  change R^6 ≤ A*K^4*∑ q ∈ S, (children G E q).card
  have keptMass : R^10 ≤ A*∑ q ∈ S, g q := by
    dsimp only [A] at up ⊢
    nlinarith only [up,mass,Nat.mul_le_mul_right (R^6) (pair_cap win)]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 4)
  nlinarith only [keptMass,Nat.mul_le_mul_left A sub]

end E713.Pack.Transport
