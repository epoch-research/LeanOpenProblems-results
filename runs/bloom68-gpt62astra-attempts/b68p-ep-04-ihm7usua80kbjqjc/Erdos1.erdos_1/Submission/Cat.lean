import Submission.Transfer

/-! # Concatenation of walk fragments -/

namespace SumWalk

private theorem dot_scaled_addCases {m n : ℕ} (e : Fin (m + n) → ℤ)
    (a b : ℤ) (u : Fin m → ℤ) (v : Fin n → ℤ) :
    dot e (Fin.addCases (motive := fun _ => ℤ) (fun i => a * u i) (fun i => b * v i)) =
      a * dot (fun i => e (Fin.castAdd n i)) u + b * dot (fun i => e (Fin.natAdd m i)) v := by
  unfold dot
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, Finset.mul_sum, mul_left_comm]

/-- Run `f` and pass its surviving tokens to `g`. -/
def cat {s t : ℤ} (f : Fragment s) (g : Fragment t) : Fragment (s + t) where
  n := f.n + g.n
  hn := Nat.add_pos_left f.hn _
  b := f.b * g.b
  bpos := mul_pos f.bpos g.bpos
  bound := by
    rw [pow_add]
    exact mul_le_mul f.bound g.bound g.bpos.le (by positivity)
  bodd := f.bodd.mul g.bodd
  d := Fin.addCases (motive := fun _ => ℤ) (fun i => g.b * f.d i) (fun i => 2 ^ f.n * g.d i)
  dbound := by
    have hU : 0 ≤ (2 : ℤ) ^ f.n := by positivity
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.addCases_left, abs_mul, abs_of_pos g.bpos, mul_comm g.b, pow_add]
      exact mul_le_mul (f.dbound j) g.bound g.bpos.le hU
    · intro j
      rw [Fin.addCases_right, abs_mul, abs_of_nonneg hU, pow_add]
      exact mul_le_mul_of_nonneg_left (g.dbound j) hU
  transfer := by
    intro h z e hh he hz
    let U := (2 : ℤ) ^ f.n
    let V := (2 : ℤ) ^ g.n
    let e₁ (i : Fin f.n) := e (Fin.castAdd g.n i)
    let e₂ (i : Fin g.n) := e (Fin.natAdd f.n i)
    have hsplit : g.b * (h * f.b + dot e₁ f.d) + U * dot e₂ g.d = z * U * V := by
      rw [dot_scaled_addCases, pow_add] at hz
      dsimp only [e₁, e₂, U, V]
      linear_combination hz

    -- Oddness lets us cancel `g.b` modulo `U`, yielding the intermediate count.
    have hcop : IsCoprime U g.b := (Int.isCoprime_two_left.mpr g.bodd).pow_left
    have hdvd : U ∣ h * f.b + dot e₁ f.d := by
      apply hcop.dvd_of_dvd_mul_left
      refine ⟨z * V - dot e₂ g.d, ?_⟩
      linear_combination hsplit
    obtain ⟨hmid, hfirst⟩ := hdvd
    have hsecond : hmid * g.b + dot e₂ g.d = z * V := by
      have hU : U ≠ 0 := pow_ne_zero _ (by decide)
      apply mul_left_cancel₀ hU
      rw [hfirst] at hsplit
      linear_combination hsplit

    obtain ⟨⟨hm0, hmh⟩, hsum₁, hzero₁⟩ := f.transfer h hmid e₁ hh
      (fun i => he (Fin.castAdd g.n i)) (hfirst.trans (mul_comm U hmid))
    obtain ⟨⟨hz0, hzm⟩, hsum₂, hzero₂⟩ := g.transfer hmid z e₂ hm0
      (fun i => he (Fin.natAdd f.n i)) hsecond
    refine ⟨⟨hz0, hzm.trans hmh⟩, ?_, ?_⟩
    · intro hzh
      have hm : hmid = h := le_antisymm hmh (hzh ▸ hzm)
      calc
        (∑ i, e i) = (∑ i, e₁ i) + ∑ i, e₂ i := Fin.sum_univ_add e
        _ = (s + t) * h := by rw [hsum₁ hm, hsum₂ (hzh.trans hm.symm), hm, add_mul]
    · intro h0 i
      have hm : hmid = 0 := le_antisymm (h0 ▸ hmh) hm0
      exact Fin.addCases (motive := fun j => e j = 0) (hzero₁ h0) (hzero₂ hm) i

@[simp] theorem cat_n {s t : ℤ} (f : Fragment s) (g : Fragment t) :
    (cat f g).n = f.n + g.n := rfl

@[simp] theorem cat_b {s t : ℤ} (f : Fragment s) (g : Fragment t) :
    (cat f g).b = f.b * g.b := rfl

end SumWalk
