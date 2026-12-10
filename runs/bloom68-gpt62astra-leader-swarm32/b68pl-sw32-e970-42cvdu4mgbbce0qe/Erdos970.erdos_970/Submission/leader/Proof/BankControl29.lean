import Submission.Proof.HostFreeze29
import Submission.Proof.ResMobId2
import Submission.Proof.ClippedAP29

/-! Identifying the actual cofactor coefficients of a frozen Selberg square with
the standard arbitrary-prime-set Möbius weight on one interval. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.BankControl29
open Finset HostFreeze29 ResMob2 ClippedAP29 ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical
noncomputable section

def allowed (C : Palette) (A : Arm) (j K : ℕ) : Set ℕ :=
  {q | q ∈ C.F ∧ q ∉ tagSet C A ∧ q ∈ A.allowed ∧ ¬q ∣ j*K}

/-- The weighted Möbius summand for an arbitrary allowed prime set; the
unary factor in f256/Restrict30/ResMob2. -/
def rho (S : Set ℕ) (n : ℕ) : ℝ := muS S n * n / n.totient

private lemma mem_rest {C : Palette} {A : Arm} {j K X n : ℕ} (hn : 0 < n) :
    n ∈ restBank C A j K X ↔ n ≤ X ∧ Squarefree n ∧ supp (allowed C A j K) n := by
  unfold restBank
  rw [Finset.mem_filter,Finset.mem_Icc]
  unfold FactorOK Eligible
  constructor
  · rintro ⟨⟨_, h2⟩, ⟨_,h4⟩, ⟨hsf,⟨_,h6⟩⟩,hc⟩
    refine ⟨h2,hsf,fun p hp ↦ ?_⟩
    obtain ⟨prime,hd⟩ := Nat.mem_primeFactors_of_ne_zero hn.ne' |>.mp hp
    obtain ⟨hin,hout⟩ := h4 p prime hd
    exact ⟨hin,hout,h6 p prime hd, fun hdiv ↦ Nat.not_coprime_of_dvd_of_dvd prime.one_lt hdiv hd hc⟩
  · rintro ⟨hle,hsf,H⟩
    have hm (p : ℕ) (hp : p.Prime) (hd : p ∣ n) := H p (hp.mem_primeFactors hd hn.ne')
    exact ⟨⟨hn,hle⟩,⟨hn, fun p hp hd ↦ ⟨(hm p hp hd).1,(hm p hp hd).2.1⟩⟩,
      ⟨hsf,⟨hn,fun p hp hd ↦ (hm p hp hd).2.2.1⟩⟩,
      Nat.coprime_of_dvd fun p hp h1 h2 ↦ (hm p hp h2).2.2.2 h1⟩

/-- The square-free support in `restBank` imposes NO extra cancellation hypothesis. -/
theorem rest_weight (C : Palette) (A : Arm) (j K X n : ℕ) :
    (if n ∈ restBank C A j K X then weight n else 0) =
      if n≤X then rho (allowed C A j K) n else 0 := by
  by_cases hn : n=0
  · simp [hn,weight,rho]
  simp only [mem_rest (Nat.pos_of_ne_zero hn)]
  by_cases hX : n≤X <;> by_cases hs : Squarefree n <;> by_cases ha : supp (allowed C A j K) n <;>
    simp [hX,hs,ha,weight,rho,muS,muR,moebius_eq_zero_of_not_squarefree]

def low (A : Arm) (j K E p : ℕ) := slabLo A j K E / p + 1

def high (A : Arm) (j K X E p : ℕ) := min X (slabHi A j K X E / p)

private theorem slab_one {A : Arm} {j K X E p n : ℕ} (hj : 0<j) (hK : 0<K) (hE : 0<E)
    (hp : 0<p) : Slab A j K X E (p*n) ↔ low A j K E p ≤ n ∧ n ≤ slabHi A j K X E / p := by
  rw [slab_iff A ..]
  · simp only [low,Nat.succ_le_iff,Nat.le_div_iff_mul_le hp,Nat.div_lt_iff_lt_mul hp]
    rw [mul_comm]
  all_goals assumption

def coeff (C : Palette) (A : Arm) (j K X E p n : ℕ) : ℝ :=
  if n ∈ restBank C A j K X ∧ Slab A j K X E (p*n) then weight n else 0

/-- Freeze one p-tag and BOTH size cuts. The coefficient on any integer dyad
then has precisely one further interval cut on the standard μ_S·id/φ sequence. -/
theorem coeff_eq (C : Palette) (A : Arm) {j K X E p : ℕ} (hj : 0<j) (hK : 0<K)
    (hE : 0<E) (hp : 0<p) (n : ℕ) : coeff C A j K X E p n =
      if low A j K E p ≤ n ∧ n ≤ high A j K X E p then rho (allowed C A j K) n else 0 := by
  unfold coeff
  have h := rest_weight C A j K X n
  have hs := slab_one (A:=A) (X:=X) (n:=n) hj hK hE hp
  simp only [high,le_min_iff]
  split_ifs at h ⊢ <;> tauto

/-- Literal rewrite of the inner cofactor sum for ANY arithmetic kernel. -/
theorem pnSum_coeff (C : Palette) (A : Arm) (j K X E : ℕ) (Z : ℕ → ℕ → ℝ) :
    pnSum C A j K X E Z = ∑ p ∈ tagBank C A j K, weight p *
      ∑ n ∈ Icc 1 X, coeff C A j K X E p n * Z p n := by
  rw [pnSum_rect]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  unfold restBank coeff
  rw [sum_filter]
  apply sum_congr rfl
  intro n hn
  simp only [restBank,mem_filter,hn,true_and]
  split_ifs <;> simp [mul_assoc] <;> tauto

/-- Any signed-interval APControl persists unchanged under an arbitrary
interval mask; empty intervals included. -/
theorem control_Icc {u : ℤ → ℝ} {lo hi P : ℤ} {d e : ℝ} (hd : 0≤d) (he : 0≤e)
    (h : APControl u lo hi P d e) (a b : ℤ) :
    APControl (fun n ↦ if a≤n ∧ n≤b then u n else 0) lo hi P d e := by
  intro i j c hlo hij hhi hcop
  rw [←Finset.sum_filter]
  have hset : ((Icc i j).filter fun n ↦ n ≡ c [ZMOD P]).filter (fun n ↦ a≤n ∧ n≤b) =
      (Icc (max i a) (min j b)).filter (fun n ↦ n ≡ c [ZMOD P]) := by
    ext n
    simp only [mem_filter, mem_Icc,max_le_iff,le_min_iff]
    tauto
  rw [hset]
  by_cases hab : max i a ≤ min j b
  · apply (h _ _ c (hlo.trans (le_max_left ..)) hab ((min_le_left ..).trans hhi) hcop).trans
    gcongr <;> omega
  · simp only [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hab), Finset.filter_empty,
      Finset.sum_empty,abs_zero]
    exact add_nonneg (mul_nonneg hd (by exact_mod_cast sub_nonneg.mpr hij)) he

/-- Plugs the arbitrary-prime-set AP estimate directly into one absolute,
windowed, frozen signed coefficient. All integer endpoints include overlap
with the original dyad plus baseline/extended support. -/
theorem bank_control {C : Palette} {A : Arm} {j K X E p : ℕ} (hj : 0<j) (hK : 0<K)
    (hE : 0<E) (hp : 0<p) {M M' P : ℤ} {d e : ℝ} (hd : 0≤d) (he : 0≤e)
    (h : APControl (fun n ↦ rho (allowed C A j K) n.toNat) M M' P d e) :
    APControl (fun n ↦ coeff C A j K X E p n.toNat) M M' P d e := by
  convert control_Icc hd he h (low A j K E p : ℕ) (high A j K X E p : ℕ) using 1
  ext n
  rw [coeff_eq C A hj hK hE hp]
  by_cases hn : 0≤n
  · have hn' := Int.toNat_of_nonneg hn
    have htest : low A j K E p ≤ n.toNat ∧ n.toNat ≤ high A j K X E p ↔
      ((low A j K E p : ℕ):ℤ) ≤ n ∧ n ≤ ((high A j K X E p : ℕ):ℤ) := by omega
    simp only [htest]
  · have hn' : n.toNat=0 := Int.toNat_eq_zero.mpr (by omega)
    simp [hn',rho, show ¬((low A j K E p : ℕ):ℤ)≤n by omega]

end
end Erdos970.BankControl29
#print axioms Erdos970.BankControl29.bank_control
