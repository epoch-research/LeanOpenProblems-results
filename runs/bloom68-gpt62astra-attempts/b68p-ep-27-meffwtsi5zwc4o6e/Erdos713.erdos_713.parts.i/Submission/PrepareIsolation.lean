import Submission.FrameMoments

/-! Converting near equality of the first two degree moments into a hard
degree cap on the same vertex set. -/
namespace E713.Prepare
open Finset SimpleGraph E713.Frame
noncomputable section

theorem isolate_of_moments {n : ℕ} (G : SimpleGraph (Fin n)) {a e m : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hm : 0 < m) (he₄ : 40*e ≤ a^4) (he₂ : e ≤ a^2/2)
    (many : (1-e)*n*m ≤ arcs G)
    (second : ((∑ x, deg G x ^ 2 : ℕ) : ℝ) ≤ (1+3*e) * (n*m^2)) :
    ∃ H : SimpleGraph (Fin n), H ≤ G ∧ (∀ x, (deg H x : ℝ) ≤ (1+a)*m) ∧
      (1-a^2)*n*m ≤ arcs H := by
  have v := variance G m
  simp only [Fintype.card_fin] at v
  have vup : ∑ x, ((deg G x : ℝ)-m)^2 ≤ (5*e) * (n*m^2) := by
    nlinarith only [v,second,mul_le_mul_of_nonneg_left many hm.le]
  let D := ⌊(1+a)*m⌋₊
  let H := isolate G D
  have dh (x) : (deg H x : ℝ) ≤ (1+a)*m :=
    (Nat.cast_le.mpr (isolate_cap G D x)).trans (Nat.floor_le (by positivity))
  have cut (x : Fin n) : a^2*m*(if D < deg G x then (deg G x : ℝ) else 0) ≤
      2*((deg G x : ℝ)-m)^2 := by
    split_ifs with big
    · have hd : (1+a)*m < (deg G x : ℝ) := Nat.lt_of_floor_lt big
      have dif : a*m ≤ (deg G x : ℝ)-m := by linarith
      have sm : 0 ≤ a*m := by positivity
      have le₁ : a*(a*m) ≤ (deg G x : ℝ)-m :=
        (by simpa using mul_le_mul_of_nonneg_right ha₁ sm : a*(a*m) ≤ a*m) |>.trans dif
      nlinarith only [mul_self_le_mul_self sm dif,
        mul_le_mul_of_nonneg_right le₁ (sm.trans dif)]
    · nlinarith only [sq_nonneg ((deg G x : ℝ)-m)]
  have sc := sum_le_sum (s := univ) fun x _ => cut x
  rw [← mul_sum, ← mul_sum] at sc
  have loss : (arcs G : ℝ) ≤ arcs H + 2 * ∑ x, if D < deg G x then (deg G x : ℝ) else 0 := by
    exact_mod_cast isolate_loss G D
  have less : (arcs G : ℝ) - arcs H ≤ a^2/2*n*m := by
    apply le_of_mul_le_mul_left (a := a^2*m) _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left loss (show 0 ≤ a^2*m by positivity),sc,vup,
      mul_le_mul_of_nonneg_right he₄ (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg m))]
  refine ⟨H,isolate_le G D,dh,?_⟩
  nlinarith only [many,less,mul_le_mul_of_nonneg_right he₂ (mul_nonneg (Nat.cast_nonneg n) hm.le)]

end
end E713.Prepare
