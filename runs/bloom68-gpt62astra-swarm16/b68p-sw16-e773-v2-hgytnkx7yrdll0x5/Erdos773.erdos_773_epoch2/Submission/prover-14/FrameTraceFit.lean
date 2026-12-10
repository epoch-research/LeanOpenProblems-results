import Submission.FrameRectMoments

/-! # Normalized physical trace budgets at the power scale

The two coefficients below are independent of the bad cutoff and of the actual
word, Fourier selector and slot. This file spends the three divisor estimates
of `f118_trace_moments` at just one polynomial height. -/
namespace Erdos773.FrameTraceFit
open Finset FrameLag FrameRectGood
open scoped BigOperators
noncomputable section

abbrev N (M : ℕ) : ℕ := M^1000
abbrev H (M : ℕ) : ℕ := M^998
abbrev J (M : ℕ) (K : ℝ) : ℕ := ⌈K*(M:ℝ)^2⌉₊
abbrev Z (M : ℕ) (K : ℝ) : ℕ := ⌈K*(H M:ℝ)⌉₊
abbrev T (M : ℕ) : ℝ := (maxTau ((N M)^2) : ℝ)

def goodCost (K t : ℝ) := 19683*K^17*t^12
def badCost (K t : ℝ) := 1296*K^5*t^6
def Cg (M : ℕ) (K : ℝ) := 324*goodCost K (T M)
def Cb (M : ℕ) (K : ℝ) := 243*badCost K (T M)

set_option exponentiation.threshold 4096 in
/-- The common period is an lcm of FOUR products of TWO determinant heights;
its *squared* error must fit. The bounds here cost no divisor-distribution loss. -/
theorem room {M : ℕ} {K : ℝ} (hm : 2 ≤ M) (hk : K ≤ M) :
    4 * ((J M K)^2)^8 ≤ N M ∧ ((J M K)^2)^4 ≤ (N M)^2 ∧
    (J M K)^3 ≤ (N M)^2 ∧ J M K * Z M K ≤ (N M)^2 := by
  have hmp : 0 < M := by omega
  have hJ : J M K ≤ M^3 := Nat.ceil_le.mpr (by
    push_cast
    simpa only [pow_succ' (M:ℝ) 2] using mul_le_mul_of_nonneg_right hk (sq_nonneg (M:ℝ)))
  have hZ : Z M K ≤ M^999 := Nat.ceil_le.mpr (by
    push_cast
    simpa only [H,Nat.cast_pow,show 999=998+1 by rfl,pow_succ' (M:ℝ) 998] using
      mul_le_mul_of_nonneg_right hk (pow_nonneg (Nat.cast_nonneg M) 998))
  have h4 : 4 ≤ M^2 := Nat.pow_le_pow_left hm 2
  have h2000 : (N M)^2 = M^2000 := (pow_mul M 1000 2).symm
  constructor
  · calc 4 * ((J M K)^2)^8 ≤ M^2 * ((M^3)^2)^8 := by gcongr
         _ = M^50 := by simp only [← pow_mul, ← pow_add]
         _ ≤ _ := Nat.pow_le_pow_right hmp (by decide : 50 ≤ 1000)
  rw [h2000]
  refine ⟨?_,?_,?_⟩
  · exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left hJ 2) 4).trans (by
      rw [← pow_mul,← pow_mul]; exact Nat.pow_le_pow_right hmp (by decide))
  · exact (Nat.pow_le_pow_left hJ 3).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right hmp (by decide))
  · exact (Nat.mul_le_mul hJ hZ).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right hmp (by decide))

/-- Grid and scalar-period fits used in the adjacent bounded-word CRT call. -/
theorem modulus_room {M : ℕ} {K : ℝ} (hm : 2 ≤ M) (hK : 0 ≤ K) (hk : K ≤ M) :
    (J M K)^2 ≤ N M ∧ (K*(M:ℝ)^2)^2 ≤ N M := by
  have h := (room hm hk).1
  have hp : (J M K)^2 ≤ N M :=
    (Nat.le_pow (by decide : 0 < 8)).trans (by omega)
  refine ⟨hp, ?_⟩
  have hpc := (Nat.cast_le (α := ℝ)).mpr hp
  rw [Nat.cast_pow] at hpc
  exact (pow_le_pow_left₀ (by positivity) (Nat.le_ceil (K*(M:ℝ)^2)) 2).trans hpc

/-- Supported native periods fit in the word normalization (`weighted_tail_fourth_le.hs`). -/
theorem period_le_N {M : ℕ} {K : ℝ} (hm : 2 ≤ M) (hK : 0 < K) (hk : K ≤ M)
    (u : Row) (i : Fin 3)
    (hd : ∀ j, (M:ℝ)^2/K ≤ (mag j u:ℝ) ∧ (mag j u:ℝ) ≤ K*(M:ℝ)^2) : period i u ≤ N M := by
  have hm0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  apply (period_bounds (J := J M K) u _ i).2.trans (modulus_room hm hK.le hk).1
  intro j
  refine ⟨?_, Nat.cast_le.mp ((hd j).2.trans (Nat.le_ceil _))⟩
  exact_mod_cast (div_pos (sq_pos_of_pos hm0) hK).trans_le (hd j).1

theorem maxTau_mono : Monotone maxTau := fun _ _ h => sup_mono (Icc_subset_Icc_right h)

/-- `f118_trace_moments` applied to the SAME signed triples in both events. In
particular `badCost` excludes the variable cutoff, which occurs just once as `/B`. -/
theorem moments {U : Finset Row} {A : Row → Finset ℤ} {p : Row → ℝ} {q : Row → ℤ → ℝ}
    {M R B : ℕ} {K : ℝ} (L : FrameRectBad.DrawLaw U A p q K ((M:ℝ)^2) (H M) (N M))
    (i : Fin 3) (hm : 2 ≤ M) (hK : 1 ≤ K) (hk : K ≤ M) (hB : 0 < B)
    (hBM : B^4 ≤ M) (hBR : B^2 ≤ R) (hbox : U ⊆ FrameBox.box R ×ˢ FrameBox.box R)
    (hg : ∀ u ∈ U, FrameBox.Good u) (hR : (R:ℝ) ≤ K*M)
    (hd : ∀ u ∈ U, ∀ j, (M:ℝ)^2/K ≤ (mag j u:ℝ) ∧ (mag j u:ℝ) ≤ K*(M:ℝ)^2)
    (ha : ∀ u ∈ U, ∀ a ∈ A u, a ≠ 0 ∧ (a.natAbs:ℝ) ≤ K*(H M)) :
    let X := triplesOf U A; let m := FrameRectBad.joint p q
    let E := FlatCycleMix.rectangle (lag i); let good := allGood (FrameBox.key ∘ row) B
    FlatCycleMix.moment4 X m (fun v ↦ E v ∧ good v) (tupleRatio (period i ∘ row)) ≤ goodCost K (T M)/N M ∧
    FlatCycleMix.mass4 X m (fun v ↦ E v ∧ ¬good v) ≤ (badCost K (T M)/B)/N M := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hDH : (M:ℝ)^2 ≤ H M := by
    simp only [H, Nat.cast_pow]; exact pow_le_pow_right₀ hm' (by decide)
  obtain ⟨hgood,hbad⟩ := f118_trace_moments L i hK hB hBM hBR hbox hg hR hd
    (fun u hu => (hd u hu i).2.trans (mul_le_mul_of_nonneg_left hDH hK0)) ha
  obtain ⟨_,ht,hj,hz⟩ := room hm hk
  have t1 : (maxTau (((J M K)^2)^4) : ℝ) ≤ T M := by exact_mod_cast maxTau_mono ht
  have t2 : (maxTau ((J M K)^3) : ℝ) ≤ T M := by exact_mod_cast maxTau_mono hj
  have t3 : (maxTau (J M K*Z M K) : ℝ) ≤ T M := by exact_mod_cast maxTau_mono hz
  constructor
  · apply hgood.trans; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc _ ≤ 27*K^8 * (T M * (9*K^2*K*(T M)^3))^3 := by gcongr
         _ = _ := by unfold goodCost; ring
  · apply hbad.trans; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    calc _ ≤ 1296*K^5*(T M)^4*(T M)^2 := by gcongr
         _ = _ := by unfold badCost; ring

/-- Remove the normalization of `trace_fourth` for a 1-bounded word on the
actual signed window, not the uniform mean using its cardinality. `D` is the
squared-period sampling error, and the bad event is paid at the SUP cap `b`. -/
theorem normalize {n B : ℕ} {D τ b g h : ℝ} (hn : 0<n) (hD : D ≤ n) (hB : 0<B)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (f : ℤ → ℂ) (hf : ∀ x ∈ Icc (-(n:ℤ)) n, ‖f x‖ ≤ 1) :
    let I := Icc (-(n:ℤ)) n
    ((∑ x ∈ I, ‖f x‖^2)/(n:ℝ))^4 *
      (((I.card:ℝ)+D)*τ^4*(g/n) + (I.card:ℝ)*b^4*((h/B)/n)) ≤
      (324*g)*τ^4 + (243*h)/B*b^4 := by
  let I := Icc (-(n:ℤ)) n
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hc : (I.card:ℝ) ≤ 3*n := by
    have hc' : I.card = 2*n+1 := by simp only [I, Int.card_Icc]; omega
    rw [hc']; push_cast; linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have he : (∑ x ∈ I, ‖f x‖^2)/(n:ℝ) ≤ 3 := by
    apply (div_le_iff₀ hn').mpr
    have h : (∑ x ∈ I, ‖f x‖^2) ≤ ∑ _x ∈ I, (1:ℝ) := sum_le_sum fun x hx => by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf x hx) 2
    exact h.trans (by simpa using hc)
  change ((∑ x ∈ I, ‖f x‖^2)/(n:ℝ))^4 * _ ≤ _
  have hgc : (I.card:ℝ)+D ≤ 4*n := by linarith
  have hcst : 0 ≤ h/(B:ℝ)/(n:ℝ) := by positivity
  have haux : (((I.card:ℝ)+D)*τ^4*(g/n) + (I.card:ℝ)*b^4*((h/B)/n)) ≤
      (4*(n:ℝ))*τ^4*(g/n) + (3*(n:ℝ))*b^4*((h/B)/n) := by gcongr
  calc _ ≤ ((∑ x ∈ I, ‖f x‖^2)/(n:ℝ))^4 *
           ((4*(n:ℝ))*τ^4*(g/n) + (3*(n:ℝ))*b^4*((h/B)/n)) :=
             mul_le_mul_of_nonneg_left haux (by positivity)
       _ ≤ (3:ℝ)^4 * ((4*(n:ℝ))*τ^4*(g/n) + (3*(n:ℝ))*b^4*((h/B)/n)) := by
          apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (by positivity)
       _ = _ := by field_simp; ring

end
end Erdos773.FrameTraceFit
