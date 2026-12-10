import FormalConjecturesUtil

/-! # An energy bound for a family of positive semidefinite valuation matrices -/

namespace E126

open Matrix Finset

variable {ι : Type*} [Fintype ι]

/-- Testing positive semidefiniteness against the all-ones vector. -/
private lemma total_nonneg {G : Matrix ι ι ℝ} (hG : G.PosSemidef) :
    0 ≤ ∑ i, ∑ j, G i j := by
  simpa [dotProduct, Matrix.mulVec] using hG.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))

/-- For PSD matrices their Frobenius inner product is nonnegative (Schur product theorem). -/
private lemma pair_nonneg {U V : Matrix ι ι ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    0 ≤ ∑ i, ∑ j, U i j * V i j :=
  total_nonneg (hU.hadamard hV)

private def energy (U : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, (U i j)^2

private lemma energy_add {U V : Matrix ι ι ℝ} (hU : U.PosSemidef) (hV : V.PosSemidef) :
    energy U + energy V ≤ energy (U + V) := by
  have hx := pair_nonneg hU hV
  simp only [energy, Matrix.add_apply, add_sq, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum] at *
  linarith

private lemma energy_sum (S : Finset ℕ) (K : ℕ → Matrix ι ι ℝ)
    (h : ∀ p ∈ S, (K p).PosSemidef) :
    ∑ p ∈ S, energy (K p) ≤ energy (∑ p ∈ S, K p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [energy]
  | insert p S hp ih =>
    rw [Finset.sum_insert hp, Finset.sum_insert hp]
    have hS : ∀ q ∈ S, (K q).PosSemidef := fun q hq ↦ h q (mem_insert_of_mem hq)
    exact (add_le_add_right (ih hS) _).trans
      (energy_add (h p (mem_insert_self ..)) (Matrix.posSemidef_sum S hS))

/-- Energy control from the sign of the off-diagonal in the aggregate matrix. -/
private lemma energy_upper [DecidableEq ι] {G : Matrix ι ι ℝ}
    {r T : ℝ} (hT : 0 ≤ T) (hp : G.PosSemidef)
    (hd : ∀ a, G a a ≤ r*T) (hn : ∀ a b, a ≠ b → -T ≤ G a b ∧ G a b ≤ 0) :
    energy G ≤ (Fintype.card ι : ℝ) * (r^2+r) * T^2 := by
  classical
  have he (i j : ι) : (G i j)^2 + T * G i j ≤ if i = j then (r^2+r)*T^2 else 0 := by
    by_cases h : i = j
    · subst j
      simp only [if_true]
      have h0 : 0 ≤ G i i := hp.diag_nonneg
      have h1 := pow_le_pow_left₀ h0 (hd i) 2
      have h2 := mul_le_mul_of_nonneg_left (hd i) hT
      nlinarith
    · rw [if_neg h]
      obtain ⟨h1,h2⟩ := hn i j h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h2 (show 0 ≤ G i j+T by linarith)]
  have hsum := (Finset.sum_le_sum (s := (univ : Finset ι)) fun i _ ↦
    Finset.sum_le_sum (s := (univ : Finset ι)) fun j _ ↦ he i j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hpos := mul_nonneg hT (total_nonneg hp)
  dsimp [energy]
  linarith [show (Fintype.card ι : ℝ) * (r^2+r)*T^2 = (Fintype.card ι : ℝ) * ((r^2+r)*T^2) by ring]

/-- Abstract Frobenius estimate for logarithmic kernel heights. -/
theorem frob_bound [DecidableEq ι] (S : Finset ℕ) (K : ℕ → Matrix ι ι ℝ)
    (D : ι → ι → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hPSD : ∀ p ∈ S, (K p).PosSemidef) (hdiag : ∀ p ∈ S, ∀ a, K p a a ≤ T)
    (hoff : ∀ a b, a ≠ b → -T ≤ (∑ p ∈ S, K p a b) ∧ (∑ p ∈ S, K p a b) ≤ 0)
    (hD : ∀ a b, a ≠ b → 0 ≤ D a b ∧ D a b / 4 ≤ ∑ p ∈ S, |K p a b|) :
    (∑ a, ∑ b, if a=b then 0 else (D a b)^2) ≤
      16*(Fintype.card ι : ℝ)*(S.card : ℝ)*((S.card : ℝ)^2 + (S.card : ℝ))*T^2 := by
  classical
  let r : ℝ := S.card
  let G := ∑ p ∈ S, K p
  have gr (i j : ι) : G i j = ∑ p ∈ S, K p i j := by simp [G, Matrix.sum_apply]
  have hGb : energy G ≤ (Fintype.card ι : ℝ)*(r^2+r)*T^2 := by
    refine energy_upper hT (Matrix.posSemidef_sum S hPSD) ?_ ?_
    · intro a
      rw [gr]
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (fun p hp ↦ hdiag p hp a)
    · simpa only [gr] using hoff
  have hC (i j : ι) : (if i=j then (0:ℝ) else (D i j)^2) ≤
      (16*r) * ∑ p ∈ S, (K p i j)^2 := by
    by_cases h : i = j
    · rw [if_pos h]
      dsimp [r]
      positivity
    · rw [if_neg h]
      obtain ⟨h1,h2⟩ := hD i j h
      have hc : (∑ p ∈ S, |K p i j|)^2 ≤ r * ∑ p ∈ S, (K p i j)^2 := by
        simpa [sq_abs, r] using
          (sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun p ↦ |K p i j|))
      have h3 := pow_le_pow_left₀ (show 0 ≤ D i j / 4 by positivity) h2 2
      nlinarith
  calc
    (∑ i, ∑ j, if i=j then (0:ℝ) else (D i j)^2) ≤
        ∑ i, ∑ j, (16*r)*∑ p ∈ S, (K p i j)^2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hC i j
    _ = (16*r) * ∑ p ∈ S, energy (K p) := by
      simp only [← Finset.mul_sum, energy]
      congr 1
      calc
        _ = ∑ i, ∑ p ∈ S, ∑ j, (K p i j)^2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm
    _ ≤ (16*r)*energy G := by
      exact mul_le_mul_of_nonneg_left (energy_sum S K hPSD) (by dsimp [r]; positivity)
    _ ≤ _ := by
      have hc := mul_le_mul_of_nonneg_left hGb (show 0 ≤ 16*r by dsimp [r]; positivity)
      dsimp [r] at hc
      linarith

end E126
