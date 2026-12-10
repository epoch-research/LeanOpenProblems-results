import Submission.CollapsePattern
import Submission.FailureToCell

/-! A uniform family of heavy, Euclidean-coalescent finite incidence patterns. -/
namespace Erdos104.CircleSweep
open Finset Collapse

/-- This quantifies only over proper (injective) snapshots. At their boundary different site
labels may converge to the same unit direction. -/
def CoalescentDense : Prop := ∃ δ : ℝ, 0<δ ∧ ∀ m : ℕ, ∃ N M : ℕ, ∃ A : Collapse.Pattern N M,
  m ≤ M ∧ δ*(A.1.val:ℝ)^2 ≤ M ∧ Populated A ∧ HasLimit A

/-- Every violation produces a quadratic family with a coalescent realization for each
fixed incidence pattern at finite size. -/
theorem coalescentDense_of_not_upper (hfail : ¬Upper) : CoalescentDense := by
  classical
  obtain ⟨a,b,ha,hb,K0,hc⟩:=bounded_cells_of_not_upper hfail
  refine ⟨b/(a+1)^2,by positivity,?_⟩
  intro m
  obtain ⟨l,hl⟩:=exists_nat_ge ((m:ℝ)/b)
  let K := max K0 l + 1
  have hk : K0≤K := by dsimp [K]; omega
  have hlK : l≤K := by dsimp [K]; omega
  have hKr : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1≤K by dsimp [K]; omega)
  let N := ⌈a * (K:ℝ)⌉₊
  let M := ⌈b * (K:ℝ)^2⌉₊
  have hm : 0 < M := Nat.ceil_pos.mpr (mul_pos hb (sq_pos_of_pos (by linarith)))
  have hmk : (m:ℝ)≤(K:ℝ)*b := (div_le_iff₀ hb).mp (hl.trans (Nat.cast_le.mpr hlK))
  have hlower : b*(K:ℝ)^2 ≤ M := Nat.le_ceil _
  have hsmall (η:ℝ) (hη:0<η) : SmallConfiguration N M η := by
    obtain ⟨P,Q,hP,hQ,hrich,hdiam⟩:=hc K hk η hη
    refine ⟨P,Q,Nat.cast_le.mp (hP.trans (Nat.le_ceil _)),Nat.ceil_le.mpr hQ,hdiam,?_⟩
    intro q hq
    suffices he : P.filter (fun p => Collapse.circum p q) = points P q by rw [he]; exact hrich q hq
    ext p; change (p∈P.filter _) ↔ (p∈P.filter _)
    rw [mem_filter,mem_filter]; apply and_congr_right; intro _
    unfold Collapse.circum CircleSweep.circum
    rw [show (p.1-q.1)^2=(q.1-p.1)^2 by ring,show (p.2-q.2)^2=(q.2-p.2)^2 by ring]
  obtain ⟨A,hp,hL⟩:=limiting_pattern hm hsmall
  have hAK : (A.1.val:ℝ)≤(a+1)*(K:ℝ) := by
    have h : ((Nat.ceil (a*(K:ℝ)) :ℕ):ℝ) < a*K + 1 := Nat.ceil_lt_add_one (by positivity)
    have haN : (A.1.val:ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ A.1.isLt)
    dsimp only [N] at haN
    nlinarith only [haN,h,hKr]
  refine ⟨N,M,A,(Nat.cast_le (α:=ℝ)).mp ?_,?_,hp,hL⟩
  · have hK := mul_le_mul_of_nonneg_left hKr (show 0≤(K:ℝ) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hK hb.le]
  · have hsq := pow_le_pow_left₀ (by positivity) hAK 2
    have hz : 0<(a+1)^2 := by positivity
    rw [div_mul_eq_mul_div,div_le_iff₀ hz]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hb.le, mul_le_mul_of_nonneg_right hlower hz.le]

end Erdos104.CircleSweep
#print axioms Erdos104.CircleSweep.coalescentDense_of_not_upper
