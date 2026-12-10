import Submission.Proof.BalanceSwitch

/-! Cap-preserving specialisation, with a newly proved fund cap rather than
any claim that the old 1/M cap is preserved. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

 theorem inv_square (N : ℝ) : 1 / N^2 = (1/N)^2 := by ring
 theorem inv_square_step {N : ℝ} (hN : 0 < N) : 1/(N^2*(1/N)) = 1/N := by
  field_simp

 theorem step_scalar {b M N : ℝ} (hb : 0 ≤ b) (hN : 8 ≤ N) (hM : M = N^2) :
    lambda*(1+8/(M*(1/N)))*b ≤ b ∧
    lambda*((1/N)/2+1/M+1/(M*(1/N))) ≤ 1/N ∧
    lambda*((1/N)/2+1/M+2/(M*(1/N))) ≤ 6/(5*N) := by
  have hNp : 0 < N := by linarith
  have hp : 0 ≤ 1/N := by positivity
  have hu : 1/N ≤ (1:ℝ)/8 := (div_le_div_iff₀ hNp (by norm_num)).mpr (by linarith)
  have hsq : (1/N)^2 ≤ 1/N := by nlinarith
  have hsq' : (1/N)^2 ≤ (1/N)/2 := by nlinarith
  rw [hM]
  have h2 : 2/(N^2*(1/N)) = 2*(1/N) := by rw [div_eq_mul_one_div,inv_square_step hNp]
  have h8 : 8/(N^2*(1/N)) = 8*(1/N) := by rw [div_eq_mul_one_div,inv_square_step hNp]
  rw [h8,inv_square,inv_square_step hNp,h2]
  constructor
  · have hh : lambda*(1+8*(1/N)) ≤ 1 := by dsimp [lambda]; linarith
    exact mul_le_of_le_one_left hb hh
  constructor
  · dsimp [lambda]; nlinarith only [hsq]
  · have he : 6/(5*N) = (6/5)*(1/N) := by ring
    rw [he]; dsimp [lambda]; nlinarith only [hsq']

namespace FundedPack
variable {G : SimpleGraph V} {b M N : ℝ} (F : FundedPack G b M)

/-- Index weakening changes neither weights nor funds. -/
def withParameter (hN : 0 < N) (hNM : N ≤ M) : FundedPack G b N where
  pack := F.pack
  mu := F.mu
  mu_nonneg := F.mu_nonneg
  square_off := F.square_off
  wedge_off := F.wedge_off
  square_cap := F.square_cap
  wedge_cap r hr := (F.wedge_cap r hr).trans (one_div_le_one_div_of_le hN hNM)
  budget := F.budget
  funded := F.funded

 theorem withParameter_tight (ht : F.Tight) (hN : 0 < N) (hNM : N ≤ M) :
    (F.withParameter hN hNM).Tight := ht

/-- The selective choice and every generated weight/fund are actual definitions. -/
def step (ht : F.Tight) (hb : 0 ≤ b) (hN : 8 ≤ N) (hMN : M = N^2) : FundedPack G b N :=
  Selective.packWithCaps F (Ownership.choose F.pack (1/N)) ht hb
    (by rw [hMN]; have hNp : 0 < N := lt_of_lt_of_le (by norm_num) hN; positivity)
    (one_div_pos.mpr (lt_of_lt_of_le (by norm_num) hN)) b N
    (step_scalar hb hN hMN).1 (step_scalar hb hN hMN).2.1

 theorem step_tight (ht : F.Tight) (hb : 0 ≤ b) (hN : 8 ≤ N) (hMN : M = N^2) :
    (F.step ht hb hN hMN).Tight := Selective.tight F _ ht

 theorem step_activity (ht : F.Tight) (hb : 0 ≤ b) (hN : 8 ≤ N) (hMN : M = N^2) (e : Sym2 V) :
    activity (F.step ht hb hN hMN).pack (F.step ht hb hN hMN).mu e ≤ activity F.pack F.mu e :=
  Selective.activity_le F _ ht e

 theorem step_mass_lower (ht : F.Tight) (hb : 0 ≤ b) (hN : 8 ≤ N) (hMN : M = N^2) :
    lambda*(1-1/N)*F.pack.mass ≤ (F.step ht hb hN hMN).pack.mass := by
  have hNp : 0 < N := by linarith
  have h := Selective.mass_lower F (Ownership.choose F.pack (1/N)) ht
    (show 0 < M by rw [hMN]; positivity) (by positivity)
  have hid : 1/(M*(1/N)) = 1/N := by rw [hMN,inv_square_step hNp]
  rw [hid] at h
  exact h

 theorem step_mass_upper (ht : F.Tight) (hb : 0 ≤ b) (hN : 8 ≤ N) (hMN : M = N^2) :
    (F.step ht hb hN hMN).pack.mass ≤ lambda*F.pack.mass := Selective.mass_upper F _ ht

 theorem step_q (ht : F.Tight) (hb : 0 ≤ b) (hN : 8 ≤ N) (hMN : M = N^2) (p : Sym2 V) (v : V) :
    (F.step ht hb hN hMN).pack.q p v ≤ F.pack.q p v/5 + 6/(5*N) := by
  have hNp : 0 < N := by linarith
  have h := Selective.q_bound F (Ownership.choose F.pack (1/N)) ht
    (show 0 < M by rw [hMN]; positivity) (by positivity) p v
  exact h.trans (add_le_add le_rfl (step_scalar hb hN hMN).2.2)

/-- The stated M≥64, eta=1/sqrt(M) form. The output parameter is sqrt(M). -/
theorem sqrt_step (ht : F.Tight) (hb : 0 ≤ b) (hM : 64 ≤ M) :
    ∃ F' : FundedPack G b (Real.sqrt M), F'.Tight ∧
      (∀ e, activity F'.pack F'.mu e ≤ activity F.pack F.mu e) ∧
      lambda*(1-1/Real.sqrt M)*F.pack.mass ≤ F'.pack.mass ∧
      F'.pack.mass ≤ lambda*F.pack.mass ∧
      (∀ r, F'.mu r ≤ 1/Real.sqrt M) ∧
      ∀ p v, F'.pack.q p v ≤ F.pack.q p v/5 + 6/(5*Real.sqrt M) := by
  have hM0 : 0 ≤ M := by linarith
  have hN : 8 ≤ Real.sqrt M := (Real.le_sqrt (by norm_num) hM0).mpr (by norm_num; exact hM)
  have hs : M = (Real.sqrt M)^2 := (Real.sq_sqrt hM0).symm
  refine ⟨F.step ht hb hN hs,F.step_tight ht hb hN hs,F.step_activity ht hb hN hs,
    F.step_mass_lower ht hb hN hs,F.step_mass_upper ht hb hN hs,?_,F.step_q ht hb hN hs⟩
  intro r
  exact (F.step ht hb hN hs).mu_le (by positivity) r
end FundedPack
end
end Balance713
