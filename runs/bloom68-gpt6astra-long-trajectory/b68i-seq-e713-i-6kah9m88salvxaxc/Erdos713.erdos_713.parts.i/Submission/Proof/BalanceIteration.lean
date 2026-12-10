import Submission.Proof.BalanceStep

/-! A genuinely finite sequence of constructed steps. The parameter schedule
is fixed before the arbitrary square cap b. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

 theorem product_loss {A : Type*} (S : Finset A) (f : A → ℝ)
    (h0 : ∀ i ∈ S, 0 ≤ f i) (h1 : ∀ i ∈ S, f i ≤ 1) :
    1 - (∑ i ∈ S, f i) ≤ ∏ i ∈ S, (1-f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have hs0 := sum_nonneg (fun j hj => h0 j (mem_insert_of_mem hj))
    have hi0 := h0 i (mem_insert_self _ _)
    have hi1 := h1 i (mem_insert_self _ _)
    have hh := ih (fun j hj => h0 j (mem_insert_of_mem hj)) (fun j hj => h1 j (mem_insert_of_mem hj))
    calc
      _ ≤ (1-f i) * (1-∑ j ∈ S, f j) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by linarith)

/-- The exact schedule in R106; values are real powers of two with natural exponents. -/
def ladder (r j : ℕ) : ℝ := (2:ℝ)^(3*r*2^(r-j))
def etaAt (r j : ℕ) : ℝ := 1/ladder r (j+1)
def delta (r : ℕ) : ℝ := 1/(8:ℝ)^r

theorem ladder_pos (r j : ℕ) : 0 < ladder r j := by unfold ladder; positivity

theorem ladder_start (r : ℕ) : ladder r 0 = (2:ℝ)^(3*r*2^r) := by simp [ladder]

theorem ladder_end (r : ℕ) : ladder r r = (8:ℝ)^r := by
  simp only [ladder,Nat.sub_self,pow_zero,mul_one]
  rw [pow_mul]
  norm_num

theorem ladder_square (r j : ℕ) (hj : j < r) : ladder r j = (ladder r (j+1))^2 := by
  have he : r-j = (r-(j+1))+1 := by omega
  unfold ladder
  rw [he,pow_succ,← pow_mul]
  congr 1
  ring

theorem ladder_lower (r j : ℕ) : (8:ℝ)^r ≤ ladder r j := by
  rw [show (8:ℝ)^r = (2:ℝ)^(3*r) by rw [pow_mul]; norm_num]
  apply pow_le_pow_right₀ (by norm_num)
  have hp : 1 ≤ (2:ℕ)^(r-j) := one_le_pow₀ (by norm_num)
  nlinarith

theorem ladder_eight (r j : ℕ) (hr : 1 ≤ r) : 8 ≤ ladder r j := by
  calc
    (8:ℝ) = 8^1 := by norm_num
    _ ≤ 8^r := pow_le_pow_right₀ (by norm_num) hr
    _ ≤ _ := ladder_lower r j

theorem etaAt_nonneg (r j : ℕ) : 0 ≤ etaAt r j := one_div_nonneg.mpr (ladder_pos r (j+1)).le

theorem etaAt_le_delta (r j : ℕ) : etaAt r j ≤ delta r :=
  one_div_le_one_div_of_le (by positivity) (ladder_lower r (j+1))

theorem etaAt_le_one (r j : ℕ) (hr : 1 ≤ r) : etaAt r j ≤ 1 := by
  apply (div_le_one (ladder_pos r (j+1))).mpr
  linarith [ladder_eight r (j+1) hr]

theorem twice_nat_le_eight_pow (r : ℕ) : 2*(r:ℝ) ≤ (8:ℝ)^r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ,Nat.cast_succ]
    have hp : (1:ℝ) ≤ 8^r := one_le_pow₀ (by norm_num)
    nlinarith

theorem ladder_product (r : ℕ) (hr : 1 ≤ r) :
    (1/2:ℝ) ≤ ∏ j ∈ range r, (1-etaAt r j) := by
  have hs : (∑ j ∈ range r, etaAt r j) ≤ (r:ℝ) * delta r := by
    calc
      _ ≤ ∑ _j ∈ range r, delta r := sum_le_sum (fun j _ => etaAt_le_delta r j)
      _ = _ := by simp
  have hsmall : (r:ℝ) * delta r ≤ 1/2 := by
    unfold delta
    have hp : (0:ℝ) < 8^r := by positivity
    have h := twice_nat_le_eight_pow r
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    have he : (r:ℝ)*(1/8^r)*2 = (2*(r:ℝ))/8^r := by ring
    rw [he]
    exact (div_le_one hp).mpr h
  have hprod := product_loss (range r) (etaAt r) (fun j _ => etaAt_nonneg r j)
    (fun j _ => etaAt_le_one r j hr)
  linarith

theorem delta_error (r : ℕ) (hr : 1 ≤ r) : (3/2:ℝ)*delta r ≤ (1/5:ℝ)^r := by
  have hp : ∀ n : ℕ, (3:ℝ)*5^(n+1) ≤ 2*8^(n+1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ (5:ℝ) (n+1),pow_succ (8:ℝ) (n+1)]
      have hn : (0:ℝ) ≤ 8^(n+1) := by positivity
      nlinarith
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h := hp n
  calc
    (3/2:ℝ)*delta (n+1) = 3/(2*8^(n+1)) := by unfold delta; ring
    _ ≤ 1/5^(n+1) := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [h])
    _ = _ := by rw [one_div_pow]

namespace FundedPack
variable {G : SimpleGraph V} {b : ℝ}

/-- Every intermediate pack is produced by the actual step, not supplied. -/
theorem iterate_prefix (r : ℕ) (hr : 1 ≤ r) (hb : 0 ≤ b)
    (F : FundedPack G b (ladder r 0)) (ht : F.Tight) (j : ℕ) (hj : j ≤ r) :
    ∃ H : FundedPack G b (ladder r j), H.Tight ∧
      (∀ e, activity H.pack H.mu e ≤ activity F.pack F.mu e) ∧
      lambda^j * (∏ i ∈ range j, (1-etaAt r i)) * F.pack.mass ≤ H.pack.mass ∧
      H.pack.mass ≤ lambda^j * F.pack.mass ∧
      ∀ p v, H.pack.q p v ≤ (1/5:ℝ)^j + (3/2)*delta r*(1-(1/5:ℝ)^j) := by
  induction j with
  | zero =>
    refine ⟨F,ht,fun _ => le_rfl,?_,?_,?_⟩
    · simp
    · simp
    · intro p v; simpa using F.q_le_one p v
  | succ j ih =>
    have hjr : j < r := by omega
    obtain ⟨H,hHt,ha,hm,hu,hq⟩ := ih (by omega)
    have hN := ladder_eight r (j+1) hr
    have hsq := ladder_square r j hjr
    let K := H.step hHt hb hN hsq
    refine ⟨K,H.step_tight hHt hb hN hsq,?_,?_,?_,?_⟩
    · intro e
      exact (H.step_activity hHt hb hN hsq e).trans (ha e)
    · have hl := H.step_mass_lower hHt hb hN hsq
      have hc : 0 ≤ lambda * (1-etaAt r j) := mul_nonneg (by norm_num) (sub_nonneg.mpr (etaAt_le_one r j hr))
      have hm' := mul_le_mul_of_nonneg_left hm hc
      have he : lambda^(j+1) * (∏ i ∈ range (j+1), (1-etaAt r i)) * F.pack.mass =
          (lambda * (1-etaAt r j)) * (lambda^j*(∏ i ∈ range j, (1-etaAt r i))*F.pack.mass) := by
        rw [pow_succ,prod_range_succ]; ring
      rw [he]
      exact hm'.trans hl
    · have hupper := H.step_mass_upper hHt hb hN hsq
      calc
        K.pack.mass ≤ lambda*H.pack.mass := hupper
        _ ≤ lambda*(lambda^j*F.pack.mass) := mul_le_mul_of_nonneg_left hu (by norm_num)
        _ = _ := by rw [pow_succ]; ring
    · intro p v
      have hs := H.step_q hHt hb hN hsq p v
      have hd := etaAt_le_delta r j
      have hqe := hq p v
      have he : 6/(5*ladder r (j+1)) = (6/5)*etaAt r j := by unfold etaAt; ring
      rw [he] at hs
      change K.pack.q p v ≤ _
      rw [pow_succ]
      linarith

/-- Unpruned balanced-entry precursor; no edge-density hypothesis is needed. -/
theorem finite_iteration {M : ℝ} (F : FundedPack G b M) (ht : F.Tight)
    (hb : 0 ≤ b) (r : ℕ) (hr : 1 ≤ r) (hM : (2:ℝ)^(3*r*2^r) ≤ M) :
    ∃ H : FundedPack G b ((8:ℝ)^r), H.Tight ∧
      (∀ e, activity H.pack H.mu e ≤ activity F.pack F.mu e) ∧
      lambda^r*F.pack.mass/2 ≤ H.pack.mass ∧
      H.pack.mass ≤ lambda^r*F.pack.mass ∧
      ∀ p v, H.pack.q p v ≤ 2*(1/5:ℝ)^r := by
  have hM' : ladder r 0 ≤ M := by simpa only [ladder_start] using hM
  let F0 := F.withParameter (ladder_pos r 0) hM'
  obtain ⟨H,hHt,ha,hm,hu,hq⟩ := iterate_prefix r hr hb F0
    (F.withParameter_tight ht _ _) r le_rfl
  have hh : lambda^r*F.pack.mass/2 ≤ H.pack.mass := by
    have hp := ladder_product r hr
    have hn : 0 ≤ lambda^r * F.pack.mass := mul_nonneg (by positivity) F.pack.mass_nonneg
    have hm' := mul_le_mul_of_nonneg_left hp hn
    change lambda^r * (∏ i ∈ range r, (1-etaAt r i)) * F.pack.mass ≤ H.pack.mass at hm
    nlinarith only [hm,hm']
  have hqq : ∀ p v, H.pack.q p v ≤ 2*(1/5:ℝ)^r := by
    intro p v
    have h := hq p v
    have hd := delta_error r hr
    have hn : 0 ≤ (3/2:ℝ)*delta r*(1/5:ℝ)^r := by unfold delta; positivity
    nlinarith
  exact ⟨H.withParameter (by positivity) (le_of_eq (ladder_end r).symm),
    H.withParameter_tight hHt _ _,ha,hh,hu,hqq⟩
end FundedPack
end
end Balance713
