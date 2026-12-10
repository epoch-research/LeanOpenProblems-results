import Submission.CtPay

/-! Consume the uniform router once for the combined demand, then pay only its unused graph. -/
namespace EG.Ct.Board
open SimpleGraph Finset
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} [Fintype V] (Z : Board V)

theorem routed_payment (hr : Router) (A : ℕ) {s : ℝ}
    (charge : ∀ J : SimpleGraph Z.B, Expands J ((Z.B.card : ℝ)^(0.99:ℝ)) → q J ≤ A*Z.B.card)
    (hx : Expands Z.core s) (hs : 10^6 ≤ s) (hb : s ≤ Z.B.card)
    (hM : ((links Z.F Z.B).card : ℝ) ≤ Z.M)
    (budget : 10^6 * (10*(Z.B.card : ℝ)/s+10) * (Z.M+s) ≤ s^2)
    (ports : (Z.P.card : ℝ)*s ≤ 64*Z.M)
    (lowCap : ∀ a, ((row Z.B (low Z.B (links Z.F Z.B) Z.P) a).card : ℝ) ≤ s/64)
    (strong : (Z.B.card : ℝ)^(0.99:ℝ) ≤ 3*s/4) :
    q Z.F ≤ q Z.Q + (A+3)*Z.B.card := by
  obtain ⟨T,ht⟩ := optimal_parts Z.Q
  have nonneg : 0 ≤ Z.M := (Nat.cast_nonneg _).trans hM
  have run := hr Z.core s Z.M Z.P (Z.batch T) (Z.x T) (Z.y T)
  dsimp only at run
  rw [show Fintype.card (Z.B : Set V) = Z.B.card from Fintype.card_coe Z.B] at run
  have number : (Fintype.card (Z.Req T) : ℝ) ≤ Z.M := le_trans (by exact_mod_cast Z.number T) hM
  obtain ⟨p,hp,haway,hfresh,hsep,hex⟩ := run hx hs hb nonneg budget ports number (Z.ends T)
    (fun v => le_trans (by exact_mod_cast Z.load T v) (lowCap v)) (Z.batch_cap T nonneg) (fun i j h h' => by
      have d := Z.distinct T i j h h'
      rw [Finset.disjoint_left] at d ⊢
      intro v hv hv'
      exact d (by simpa only [mem_insert,mem_singleton] using hv) (by simpa only [mem_insert,mem_singleton] using hv'))
  let R : Z.Routes T := ⟨p,hp,by simpa only [Finset.disjoint_left,List.mem_toFinset] using haway,
    by simpa only [Finset.disjoint_left,List.mem_toFinset] using hfresh,
    by simpa only [Finset.disjoint_left,List.mem_toFinset] using hsep⟩
  have pay := charge R.leftOver (fun X hX hh => (mul_le_mul_of_nonneg_right strong (Nat.cast_nonneg X.card)).trans (hex X hX hh))
  have := R.payment
  rw [Nat.add_mul]; omega
end
end EG.Ct.Board
