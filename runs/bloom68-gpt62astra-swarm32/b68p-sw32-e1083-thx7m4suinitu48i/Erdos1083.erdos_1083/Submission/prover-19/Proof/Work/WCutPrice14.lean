import Submission.Proof.Work.WitnessCut14

/-! # Uniform refinement and pricing for the witness-space cut

The integer scale is prescribed even for underfull children. Direct strict-child return
costs may depend arbitrarily on the chosen cut and format; the *recursive* coefficient
is contracted below any prescribed positive tolerance. -/

namespace Erdos1083.WitnessCut14

open Finset Filter HamCut.Partition

noncomputable section

/-- The limit and the residue `+1` are accounted for before observing an instance or its
inductive constant. -/
theorem refinement (z M H : ℕ) (hz : 0 < z) (hM : 1 ≤ M) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) : ∃ k : ℕ, let T : ℕ := 2^(z*k)
    ∀ R : ℕ, T ≤ R → let r := padded M R T
      1 ≤ r ∧ 2*r ≤ R ∧ 2*(T:ℝ)^H*(r:ℝ)^((H:ℝ)+ε) ≤ η*(R:ℝ)^((H:ℝ)+ε) := by
  let p : ℝ := H + ε
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hb : 1 < (2:ℕ)^z := one_lt_pow₀ (by decide) hz.ne'
  have htN : Tendsto (fun k : ℕ ↦ (2:ℕ)^(z*k)) atTop atTop := by
    simpa only [pow_mul] using tendsto_pow_atTop_atTop_of_one_lt hb
  have htR : Tendsto (fun k : ℕ ↦ ((2^(z*k):ℕ):ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop.comp htN)
  obtain ⟨k, hk, hk'⟩ := ((htN.eventually_ge_atTop (4*M)).and
    (htR.eventually_ge_atTop (2*(2*M:ℝ)^p/η))).exists
  refine ⟨k, ?_⟩
  dsimp only
  let T := (2:ℕ)^(z*k)
  have hT : 0 < T := by dsimp [T]; positivity
  have hTR : (0:ℝ) < T := by exact_mod_cast hT
  have hk' : 2*(2*M:ℝ)^p ≤ η * (T:ℝ)^ε := by
    have := (div_le_iff₀ hη).1 hk'; simpa only [mul_comm η] using this
  intro R hR
  let r := padded M R T
  have hrt : r*T ≤ (2*M)*R := by
    calc r*T = M*((R/T)*T+T) := by dsimp [r,padded]; ring
         _ ≤ M*(R+R) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self ..) hR)
         _ = _ := by ring
  have hr : 1 ≤ r := by dsimp [r,padded]; exact Nat.mul_pos hM (Nat.succ_pos _)
  refine ⟨hr, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right (c := T) _ hT
    calc 2*r*T = 2*(r*T) := by ring
         _ ≤ 2*((2*M)*R) := Nat.mul_le_mul_left _ hrt
         _ = R*(4*M) := by ring
         _ ≤ R*T := Nat.mul_le_mul_left _ hk
  · change 2*(T:ℝ)^H*(r:ℝ)^p ≤ η*(R:ℝ)^p
    have hrt' : (r:ℝ)*T ≤ (2*(M:ℝ))*R := by exact_mod_cast hrt
    have hprod : (r:ℝ)^p*(T:ℝ)^p ≤ (2*M:ℝ)^p*(R:ℝ)^p := by
      simpa only [Real.mul_rpow (show (0:ℝ) ≤ r by positivity) hTR.le,
        Real.mul_rpow (show 0 ≤ 2*(M:ℝ) by positivity) (show (0:ℝ) ≤ R by positivity)]
        using Real.rpow_le_rpow (by positivity) hrt' hp
    apply le_of_mul_le_mul_right (a := (T:ℝ)^ε) _ (by positivity)
    calc 2*(T:ℝ)^H*(r:ℝ)^p*(T:ℝ)^ε = 2*((r:ℝ)^p*(T:ℝ)^p) := by
           rw [show (T:ℝ)^p = (T:ℝ)^H*(T:ℝ)^ε by dsimp [p]; rw [Real.rpow_add hTR,Real.rpow_natCast]]; ring
         _ ≤ 2*((2*M:ℝ)^p*(R:ℝ)^p) := mul_le_mul_of_nonneg_left hprod (by norm_num)
         _ = (2*(2*M:ℝ)^p)*(R:ℝ)^p := by ring
         _ ≤ (η*(T:ℝ)^ε)*(R:ℝ)^p := mul_le_mul_of_nonneg_right hk' (by positivity)
         _ = _ := by ring

variable {ι α β : Type*} {z a b H k r R : ℕ} {E : Finset ι} {p : ι → Point z}
    {x : ι → α} {y : ι → β}

/-- The estimate on one low-trace branch. `C` is the cut-dependent bill for each
strict child's own peels and other nonrecursive returns. The only retained error is
the mass of the actual single polynomial wall, not the total size of an endpoint set. -/
theorem Cut.price (c : Cut E p x y a b H k r) {ε η K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hsh : 2*((2^(z*k):ℕ):ℝ)^H*(r:ℝ)^((H:ℝ)+ε) ≤ η*(R:ℝ)^((H:ℝ)+ε))
    (hchild : ∀ s ∈ c.good, ((part E p c.F s).card : ℝ) ≤
      C*(R:ℝ)^((H:ℝ)+ε) + K*(r:ℝ)^((H:ℝ)+ε)) :
    (E.card:ℝ) ≤ (2*((2^(z*k):ℕ):ℝ)^H*C + η*K)*(R:ℝ)^((H:ℝ)+ε) +
      2*((wall E p c.F).card:ℝ) := by
  let q : ℝ := H + ε
  let N : ℝ := ((2^(z*k):ℕ):ℝ)^H
  have hn : (c.good.card:ℝ) ≤ N := by dsimp [N]; exact_mod_cast c.fanout
  have hsum : (∑ s ∈ c.good, ((part E p c.F s).card:ℝ)) ≤ N*(C*(R:ℝ)^q + K*(r:ℝ)^q) := calc
    _ ≤ ∑ _s ∈ c.good, (C*(R:ℝ)^q + K*(r:ℝ)^q) := sum_le_sum hchild
    _ = (c.good.card:ℝ) * (C*(R:ℝ)^q + K*(r:ℝ)^q) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)
  have hmass : 3*(E.card:ℝ) ≤ 4*(((wall E p c.F).card:ℝ)+ ∑ s ∈ c.good,((part E p c.F s).card:ℝ)) :=
    by exact_mod_cast c.mass
  have hs' : 2*N*(r:ℝ)^q*K ≤ η*(R:ℝ)^q*K := mul_le_mul_of_nonneg_right hsh hK
  change (E.card:ℝ) ≤ (2*N*C+η*K)*(R:ℝ)^q + 2*((wall E p c.F).card:ℝ)
  have hh : (0:ℝ) ≤ (wall E p c.F).card + ∑ s ∈ c.good, ((part E p c.F s).card:ℝ) := by positivity
  nlinarith only [hmass,hsum,hs',hh]

end
end Erdos1083.WitnessCut14
