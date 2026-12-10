import Submission.ApexDegree
import Submission.ApexClean
import Submission.ApexPack
import Submission.ApexLift

/-! # Upper bound transfer for subdividing each edge and adjoining the two apices -/

open Filter Asymptotics SimpleGraph Finset Fintype

namespace Erdos571

/-- Convert the eventual bound for the base into a bound valid at all link sizes,
with the power evaluated at an upper bound on the link size. -/
private theorem uniform_ex_le {W : Type*} (B : SimpleGraph W) {z : ℝ} (hz : 0 ≤ z)
    (h : IsBigO atTop (fun n : ℕ ↦ (extremalNumber n B : ℝ)) (fun n : ℕ ↦ (n:ℝ)^z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ m M : ℕ, m ≤ M → 1 ≤ M → (extremalNumber m B : ℝ) ≤ C * (M:ℝ)^z := by
  obtain ⟨c, hc, he⟩ := isBigO_iff'.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let s := (range N).sup (fun n ↦ extremalNumber n B)
  refine ⟨c+s, by positivity, fun m M hm hM ↦ ?_⟩
  have h₁ : (1 : ℝ) ≤ (M:ℝ)^z := Real.one_le_rpow (by exact_mod_cast hM) hz
  by_cases hh : N ≤ m
  · have htt := hN m hh
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at htt
    exact htt.trans (mul_le_mul (by simp) (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) hz)
      (by positivity) (by positivity))
  · have hs : extremalNumber m B ≤ s := Finset.le_sup (f := fun n ↦ extremalNumber n B)
      (by simpa using Nat.lt_of_not_ge hh : m ∈ range N)
    calc (extremalNumber m B : ℝ) ≤ s := by exact_mod_cast hs
         _ ≤ c+s := by linarith
         _ ≤ _ := le_mul_of_one_le_right (by positivity) h₁

/-- The two-apex transfer, with the separately proved heavy-path exclusion
as its combinatorial input. -/
theorem apex_upper_of_heavy {U : Type} (B : SimpleGraph U) (c : U → Bool)
    (hB : B.Connected) (hc : ∀ {u v}, B.Adj u v → c u ≠ c v) (j : ℕ) (hj : 1 ≤ j)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1)
    (h : IsBigO atTop (fun n : ℕ ↦ (extremalNumber n B : ℝ))
              (fun n : ℕ ↦ (n:ℝ)^(1+x)))
    (hheavy : ∀ K : ℕ, 1 ≤ K → ApexPaths.HeavyLaw (apexGraph B c j) j K) :
    IsBigO atTop (fun n : ℕ ↦ (extremalNumber n (apexGraph B c j) : ℝ))
              (fun n : ℕ ↦ (n:ℝ)^(1+1/((j:ℝ)+1-x))) := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  set b := (j:ℝ)+1-x with hb
  have hbpos : 0 < b := by linarith
  obtain ⟨M,hM,hbound⟩ := uniform_ex_le B (by linarith : 0 ≤ 1+x) h
  apply extremalNumber_isBigO_of_degreeBounds _ (by positivity : 0 < 1/b)
  intro K hK
  obtain ⟨F,D,L,hF,hL,clean⟩ := ApexPaths.exists_clean_paths _ j K hj hK (hheavy K hK)
  obtain ⟨S,hS,packed⟩ := ApexPaths.exists_packed j F hj hF
  let C : ℝ := L*S*M*(2*(K:ℝ))^(1+x)
  have hK' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K from hK)
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L from hL)
  have hS' : 0 < (S:ℝ) := by exact_mod_cast (show 0 < S from hS)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max 1 D, C^(1/b), Real.rpow_pos_of_pos hC _, ?_⟩
  intro V _ _ G _ d hd hg hmin hmax
  classical
  have hd₁ : 1 ≤ d := (le_max_left _ _).trans hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd₁)
  obtain ⟨P,hP,hsP,hn⟩ := clean G d ((le_max_right _ _).trans hd) hg hmin hmax
  obtain ⟨p,q,Q,hQ,hhQ⟩ := packed G P hP hsP
  obtain ⟨m,hm,hm'⟩ := ApexPaths.packed_card_le_ex B c j hB hc hj G (K*d) hmax hg hQ
  let n := Fintype.card V
  have hlim : n * d ^ (j+2) ≤ n * (L*S*n*extremalNumber m B) :=
    calc n * d ^ (j+2) ≤ L*P.card := hn
         _ ≤ L*(S*n^2*Q.card) := Nat.mul_le_mul_left _ hhQ
         _ ≤ L*(S*n^2*extremalNumber m B) := Nat.mul_le_mul_left L <| Nat.mul_le_mul_left _ hm'
         _ = _ := by ring
  have hdj : d^(j+2) ≤ L*S*n*extremalNumber m B := Nat.le_of_mul_le_mul_left hlim Fintype.card_pos
  have hme := hbound m (2*(K*d)) hm (by have : 0 < K*d := Nat.mul_pos hK hd₁; omega)
  push_cast at hme
  rw [← mul_assoc, Real.mul_rpow (by positivity) hd'.le] at hme
  have hpow : (d:ℝ)^b ≤ C*n := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hd' (1+x))).mp
    calc (d:ℝ)^b * (d:ℝ)^(1+x) = (d:ℝ)^(j+2) := by
           rw [← Real.rpow_add hd', show b+(1+x) = ((j+2:ℕ):ℝ) by push_cast; linarith, Real.rpow_natCast]
         _ ≤ (L:ℝ)*S*n*(extremalNumber m B : ℝ) := by exact_mod_cast hdj
         _ ≤ (L:ℝ)*S*n*(M*((2*(K:ℝ))^(1+x) * (d:ℝ)^(1+x))) := by gcongr
         _ = _ := by dsimp [C]; ring
  have hroot := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1/b)
  rwa [← Real.rpow_mul hd'.le, mul_one_div_cancel hbpos.ne', Real.rpow_one,
    Real.mul_rpow hC.le (Nat.cast_nonneg _)] at hroot

end Erdos571
