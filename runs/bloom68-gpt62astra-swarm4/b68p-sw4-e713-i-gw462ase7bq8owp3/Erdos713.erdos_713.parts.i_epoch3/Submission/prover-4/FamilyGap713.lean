import Submission.FamilyExt713
import Submission.LatinOrder713
import Submission.LatinPad713
import Submission.PencilCharge713
import Submission.PencilChoice713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# A family of two forbidden bipartite graphs without a power asymptotic

This result is about *simultaneously* excluding C₄ and the incidence graph `Polarity.H`.
`CodegUnique` is the C₄ exclusion. This is not a one-forbidden-graph counterexample.
-/

namespace Erdos713.FamilyGap

open Finset SimpleGraph Filter Asymptotics
open scoped Classical Topology

noncomputable section

/-- Near equality at a square order forces the square root close to a power of two. -/
theorem square_near_power {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hU : CodegUnique G) (hF : Polarity.H.Free G) {q : ℕ} (hV : Fintype.card V = q ^ 2)
    (hq : 10 ^ 40 ≤ q)
    (hd : (1 - 1 / 10^40) * (q : ℝ)^3 ≤ ∑ v, (G.degree v : ℝ)) :
    ∃ k : ℕ, (9/10 : ℝ)*q ≤ (2 : ℝ)^k ∧ (2 : ℝ)^k ≤ (6/5 : ℝ)*q := by
  let Q : ℝ := q
  have hQ : 10 ^ 40 ≤ Q := by dsimp [Q]; exact_mod_cast hq
  have hQ₀ : 0 < Q := by linarith only [hQ]
  let D : ℝ := (1+1/10^12)*Q
  let B : ℝ := (1/10^24)*Q^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨S, hvS, hmS⟩ := PencilCharge.exists_good G hU hV hq hd
  have mass : 2 * (Fintype.card V:ℝ) + 2 * (∑ v ∈ univ \ S, (G.degree v:ℝ)) < ∑ v, (G.degree v:ℝ) := by
    rw [hV,Nat.cast_pow]
    change (∑ v ∈ _, _) ≤ Q^3 / 100 at hmS
    change (1 - 1/10^40) * Q^3 ≤ _ at hd
    change 2*Q^2 + _ < _
    have hx : 10*Q^2 ≤ Q^3 := by nlinarith only [mul_nonneg (show 0 ≤ Q-10 by linarith only [hQ]) (sq_nonneg Q)]
    linarith only [hmS, hd, hx, pow_pos hQ₀ 3]
  obtain ⟨P, _, _, hp, hc⟩ := PencilChoice.exists_pencil G S (D:=D) (B:=B)
    (fun v hv => by rw [← PencilCharge.missing_eq_card_filter]; exact hvS v hv) mass
  let m := ⌈D⌉₊
  have hm0 : D ≤ (m:ℝ) := Nat.le_ceil _
  have hmlo : Q ≤ m := by dsimp [D] at hm0; linarith only [hm0, hQ₀]
  have hmhi : (m:ℝ) ≤ (1+2/10^12)*Q := by
    have h := Nat.ceil_lt_add_one hD
    change (m:ℝ) < (1+1/10^12)*Q+1 at h
    linarith only [h,hQ]
  have hmpos : 0 < m := by exact_mod_cast hQ₀.trans_le hmlo
  let : NeZero m := ⟨hmpos.ne'⟩
  have hsize (i : LatinExtract.Axis) : Fintype.card (P.Part i) ≤ m := by exact_mod_cast (hp i).trans hm0
  obtain ⟨cell, hL, heq⟩ := P.exists_padded_cell hU hF m (hsize _) (hsize _) (hsize _)
  have hholes : LatinRows.HoleBound cell (1/10^8) := by
    rw [LatinRows.HoleBound,Fintype.card_fin]
    have he : (LatinRows.totalHoles cell:ℝ) + P.cleanFinset.card = (m:ℝ)^2 := by exact_mod_cast heq
    rw [hV,Nat.cast_pow] at hc
    change (P.cleanFinset.card:ℝ)+1+4*((1+1/10^12)*Q)+3*((1/10^24)*Q^2) ≥ Q^2 at hc
    have hm2 : (m:ℝ)^2 ≤ ((1+2/10^12)*Q)^2 := by gcongr
    have hQ2 : Q^2 ≤ (m:ℝ)^2 := by gcongr
    have hsmall : 10^12*Q ≤ Q^2 := by nlinarith only [mul_nonneg (show 0 ≤ Q - 10^12 by linarith only [hQ]) hQ₀.le]
    nlinarith only [he,hc,hQ,hQ2,hm2,hsmall]
  obtain ⟨k,hk,hk'⟩ := LatinOrder.exists_pow_two hL hholes
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hk hk'
  exact ⟨k, by linarith only [hk,hmlo], by linarith only [hk',hmhi,hQ₀]⟩

/-- A fixed gap from the optimal coefficient holds at orders `(3·2^j)^2`. -/
theorem missing_orders_gap (j : ℕ) (hQ : 10^40 ≤ 3*2^j) :
    2*(FamilyExt.fe ((3*2^j)^2) : ℝ) < (1-1/10^40)*((3:ℝ)*2^j)^3 := by
  by_contra! hf
  let q := 3*2^j
  obtain ⟨G,hU,hF,hG⟩ := FamilyExt.exists_maximizer (q^2)
  have hd : (1 - 1/10^40)*(q:ℝ)^3 ≤ ∑ v, (G.degree v:ℝ) := by
    rw [← Nat.cast_sum,G.sum_degrees_eq_twice_card_edges,hG,Nat.cast_mul,Nat.cast_ofNat]
    simpa [q] using hf
  obtain ⟨k,hlo,hhi⟩ := square_near_power G hU hF (Fintype.card_fin _) hQ hd
  simp only [q, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hlo hhi
  by_cases hk : k ≤ j+1
  · have hpow : (2:ℝ)^k ≤ 2^(j+1) := by exact pow_le_pow_right₀ (by norm_num) hk
    rw [pow_succ] at hpow
    linarith only [hpow, hlo, pow_pos (by norm_num : (0:ℝ)<2) j]
  · have hpow : (2:ℝ)^(j+2) ≤ 2^k := by exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at hpow
    linarith only [hpow, hhi, pow_pos (by norm_num : (0:ℝ)<2) j]

/-- There is no positive monomial to which this **two-pattern** extremal function is equivalent. -/
theorem family_no_power_law : ¬∃ a c : ℝ, 0<c ∧
    (fun n : ℕ => (FamilyExt.fe n:ℝ)) ~[atTop] (fun n:ℕ => c*(n:ℝ)^a) := by
  rintro ⟨a,c,hc,ha⟩
  have he := FamilyExt.eventually_lower_of_power_law hc ha (ε:=1/10^40) (by norm_num)
  have hq : Tendsto (fun j : ℕ => 3*2^j) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
    omega
  have hn := (tendsto_pow_atTop (α:=ℕ) (n:=2) (by decide)).comp hq
  obtain ⟨j,hQ,hje⟩ := ((hq.eventually (eventually_ge_atTop (10^40))).and (hn.eventually he)).exists
  have eqpow : (((3*2^j)^2:ℕ):ℝ) ^ (3/2:ℝ) = ((3:ℝ)*2^j)^3 := by
    simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  change (1-1/10^40)*(((3*2^j)^2:ℕ):ℝ) ^ (3/2:ℝ) ≤ 2*(FamilyExt.fe ((3*2^j)^2):ℝ) at hje
  rw [eqpow] at hje
  exact (missing_orders_gap j hQ).not_ge hje

end
end Erdos713.FamilyGap

#print axioms Erdos713.FamilyGap.family_no_power_law
