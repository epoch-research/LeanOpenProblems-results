import Submission.PortDefs

/-! # Port inequality and cube avoidance under odd-cycle coupling -/

open scoped BigOperators Matrix
namespace Erdos1.Port

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ℕ} [NeZero g]

private theorem mul_port_apply (R : Matrix ι ι ℚ) (p : ι) (c : ℚ)
    (z : Fin g × ι → ℚ) (j : Fin g) (i : ι) :
    (portMatrix R p c *ᵥ z) (j, i) = (R *ᵥ (fun k => z (j, k))) i +
      (if i = p then c * ∑ k, z (j + 1, k) else 0) := by
  classical
  by_cases hi : i = p <;>
    simp [Matrix.mulVec, dotProduct, portMatrix, add_mul, ite_mul, Fintype.sum_prod_type,
      Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.mul_sum, hi]
  rw [Finset.sum_comm]
  simp

private theorem next_le_aux {s t : ℤ} {c x : ℚ} (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    (hs : 0 < s) (hx : (s : ℚ) ≤ x) (hxy : x + c * t < 1) : t ≤ -s := by
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast (show (1 : ℤ) ≤ s by omega)
  have ht' : (t : ℚ) < 0 := by
    by_contra! hneg
    linarith [mul_nonneg hc₀.le hneg]
  have hct : (t : ℚ) ≤ c * t := by nlinarith [mul_nonneg (sub_nonneg.mpr hc₁) (neg_nonneg.mpr ht'.le)]
  have hst : ((s + t : ℤ) : ℚ) < 1 := by push_cast; linarith
  have hst' : s + t < 1 := by exact_mod_cast hst
  omega

private theorem capped_sum (S : Fin g → ℤ)
    (h : ∀ j ≠ 0, 0 < S j → S (j + 1) ≤ -S j) :
    ∑ j, S j ≤ max (S 0) 0 + min (S (0 + 1)) 0 := by
  classical
  have hshift : ∑ j, min (S (j+1)) 0 = ∑ j, min (S j) 0 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin g)) (fun j => min (S j) 0)
  calc
    ∑ j, S j = ∑ j, (max (S j) 0 + min (S (j+1)) 0) := by
      rw [Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
      simp only [max_add_min, add_zero]
    _ ≤ ∑ j : Fin g, (if j = 0 then max (S 0) 0 + min (S (0+1)) 0 else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = 0
      · subst j; simp
      · simp only [if_neg hj]
        by_cases hp : 0 < S j
        · have hn := h j hj hp
          omega
        · omega
    _ = _ := by simp

open scoped Fin.NatCast in
private theorem odd_cycle_zero (S : Fin g → ℤ) (hg : Odd g)
    (hpos : ∀ j, 0 < S j → S (j+1) < 0) (hneg : ∀ j, S j < 0 → 0 < S (j+1)) :
    ∀ j, S j = 0 := by
  have hnpos (j : Fin g) (hj : 0 < S j) : False := by
    have hev (k : ℕ) : 0 < S (j + ((2*k : ℕ) : Fin g)) := by
      induction k with
      | zero => simpa using hj
      | succ k ih =>
        simpa only [Nat.mul_succ, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, ← one_add_one_eq_two,
          ← add_assoc] using
          hneg _ (hpos _ ih)
    obtain ⟨k,hk⟩ := hg
    have hneg' := hpos _ (hev k)
    have heq : j + ((2*k : ℕ) : Fin g) + 1 = j := by
      calc
        _ = j + ((2*k+1 : ℕ) : Fin g) := by simp [add_assoc]
        _ = j := by rw [← hk, Fin.natCast_self, add_zero]
    rw [heq] at hneg'
    omega
  intro j
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hnpos _ (hneg j hlt)
  · exact hnpos _ hgt


private theorem next_le {R : Matrix ι ι ℚ} {p : ι} {c : ℚ}
    (hp : HasPort R p) (hc₀ : 0 < c) (hc₁ : c ≤ 1)
    {z : Fin g × ι → ℤ} {j : Fin g}
    (hup : ∀ i, (portMatrix R p c *ᵥ (fun b => (z b : ℚ))) (j,i) < 1)
    (hs : 0 < ∑ i, z (j,i)) : ∑ i, z (j+1,i) ≤ -∑ i, z (j,i) := by
  have hpriv (i : ι) (hi : i ≠ p) : (R *ᵥ (fun a => (z (j,a) : ℚ))) i < 1 := by
    simpa [mul_port_apply, hi] using hup i
  have hm := hp (fun a => z (j,a)) hs hpriv
  have htop := hup p
  rw [mul_port_apply, if_pos rfl] at htop
  apply next_le_aux hc₀ hc₁ hs
  · simpa only [Int.cast_sum] using hm
  · simpa only [Int.cast_sum] using htop

/-- A positive total forces at least its own value at the unique exceptional port. -/
theorem port_hasPort {R : Matrix ι ι ℚ} {p : ι} {c : ℚ}
    (hp : HasPort R p) (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    HasPort (portMatrix (g := g) R p c) (0,p) := by
  classical
  intro z hpos hup
  let S : Fin g → ℤ := fun j => ∑ i, z (j,i)
  have hstep (j : Fin g) (hj : j ≠ 0) (h : 0 < S j) : S (j+1) ≤ -(S j) := by
    exact next_le hp hc₀ hc₁ (fun i => hup (j,i) (by simp [hj])) h
  have hcap := capped_sum S hstep
  rw [Fintype.sum_prod_type] at hpos
  change 0 < ∑ j, S j at hpos
  have h0 : 0 < S 0 := by omega
  rw [max_eq_left h0.le] at hcap
  have hpriv (i : ι) (hi : i ≠ p) : (R *ᵥ (fun a => (z (0,a) : ℚ))) i < 1 := by
    simpa [mul_port_apply, hi] using hup (0,i) (by simp [hi])
  have hread := hp (fun a => z (0,a)) h0 hpriv
  have h0q : (S 0 : ℚ) ≤ (R *ᵥ (fun a => (z (0,a) : ℚ))) p := by
    simpa only [S, Int.cast_sum] using hread
  have hcapq : (∑ j, (S j : ℚ)) ≤ (S 0 : ℚ) + min (S (0+1) : ℚ) 0 := by exact_mod_cast hcap
  have hcshift : min (S (0+1) : ℚ) 0 ≤ c * S (0+1) := by
    rcases le_total (0 : ℚ) (S (0+1)) with h|h
    · rw [min_eq_right h]; exact mul_nonneg hc₀.le h
    · rw [min_eq_left h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hc₁) (neg_nonneg.mpr h)]
  rw [Fintype.sum_prod_type, mul_port_apply, if_pos rfl]
  change (∑ j, ∑ i, (z (j,i) : ℚ)) ≤ _
  simp only [S, Int.cast_sum] at hcapq hcshift h0q
  linarith

/-- Ternary avoidance survives odd-cycle gluing at a singleton port. -/
theorem port_admissible {R : Matrix ι ι ℚ} {p : ι} {c : ℚ}
    (ha : Admissible R) (hp : HasPort R p) (hg : Odd g) (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    Admissible (portMatrix (g := g) R p c) := by
  classical
  intro z hz
  let S : Fin g → ℤ := fun j => ∑ i, z (j,i)
  have hpos (j : Fin g) (hj : 0 < S j) : S (j+1) < 0 := by
    have h := next_le hp hc₀ hc₁ (fun i => (abs_lt.mp (hz (j,i))).2) hj
    change S (j+1) ≤ -S j at h
    omega
  have hnup (a : Fin g × ι) :
      (portMatrix R p c *ᵥ (fun b => ((-z b : ℤ) : ℚ))) a < 1 := by
    have hfun : (fun b => ((-z b : ℤ) : ℚ)) = -(fun b => (z b : ℚ)) := by ext; simp
    rw [hfun, Matrix.mulVec_neg, Pi.neg_apply]
    linarith [(abs_lt.mp (hz a)).1]
  have hneg (j : Fin g) (hj : S j < 0) : 0 < S (j+1) := by
    have hj' : 0 < ∑ i, -z (j,i) := by
      simpa [S] using (neg_pos.mpr hj)
    have h := next_le (z := fun b => -z b) hp hc₀ hc₁ (fun i => hnup (j,i)) hj'
    simp only [Finset.sum_neg_distrib, neg_neg] at h
    change -S (j+1) ≤ S j at h
    omega
  have hzero := odd_cycle_zero S hg hpos hneg
  funext a
  obtain ⟨j,i⟩ := a
  have hznext : ∑ b, (z (j+1,b) : ℚ) = 0 := by exact_mod_cast hzero (j+1)
  have hzj := ha (fun b => z (j,b)) (fun b => by
    simpa only [mul_port_apply, hznext, mul_zero, ite_self, add_zero] using hz (j,b))
  exact congrFun hzj i

end Erdos1.Port
