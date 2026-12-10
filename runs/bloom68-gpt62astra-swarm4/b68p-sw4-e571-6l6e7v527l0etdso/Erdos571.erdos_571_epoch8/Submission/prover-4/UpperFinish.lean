import Submission.ApexCountBridge
import Submission.ApexCountPathBridge
import Submission.PathPrune
import Submission.DenseBridge
import Submission.Regularize
import Submission.RootClose

/-! The extremal upper estimate for the apex subdivision. From the light paths
in an almost-regular graph we extract a shadow on `O(d)` vertices. Its density
is controlled by the extremal hypothesis on the old skeleton. -/

open Filter SimpleGraph Asymptotics Fintype

namespace Erdos571.Apex

private lemma uniform_estimate {V : Type} {H : SimpleGraph V} {r : ℝ} (hr : 0 ≤ r)
    (h : Upper H r) : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ A * ((n:ℝ)+1)^r := by
  obtain ⟨c,hc,hall⟩ := h.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall.bound
  let M : ℕ := (Finset.range N).sum (fun n => extremalNumber n H)
  refine ⟨max c M, hc.trans_le (le_max_left ..), fun n => ?_⟩
  have hn : 0 ≤ (n:ℝ) := by positivity
  by_cases hnN : N ≤ n
  · have h := hN n hnN
    simp only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg hn r)] at h
    refine h.trans <| mul_le_mul (le_max_left ..) (Real.rpow_le_rpow hn (by linarith) hr)
      (Real.rpow_nonneg hn _) (hc.trans_le (le_max_left ..)).le
  · have hM : extremalNumber n H ≤ M := Finset.single_le_sum (fun i _ => Nat.zero_le (extremalNumber i H))
      (Finset.mem_range.mpr (by omega))
    exact (show (extremalNumber n H:ℝ) ≤ M by exact_mod_cast hM).trans ((le_max_right ..).trans
      (le_mul_of_one_le_right (hc.trans_le (le_max_left ..)).le (Real.one_le_rpow (by linarith) hr)))

/-- The step `β ↦ 1/(m+2−β)`, where each edge of the skeleton is replaced by
an `(m+1)`-edge path and the two apices touch the old vertices only. -/
theorem coneUpper : ConeUpper := by
  classical
  intro V _ S hconn m β hβ₀ hβ₁ hOld
  let γ : ℝ := 1 / ((m:ℝ)+2-β)
  have hm : 0 ≤ (m:ℝ) := by positivity
  have hden : 0 < (m:ℝ)+2-β := by linarith
  have hγ : 0 < γ := one_div_pos.mpr hden
  have hr : 0 ≤ 1+β := by linarith
  obtain ⟨A,hA,hunif⟩ := uniform_estimate hr hOld
  let K := Regularize.degreeRatio γ * (m+4) + 1
  have hK : 1 ≤ K := by dsimp only [K]; omega
  obtain ⟨C,L,D₀,hC,hgood⟩ := PathCount.exists_light (show 1 ≤ m+1 by omega) hK (S.noDense m K hK)
  let B : ℕ := C * ApexCount.loss m (max 1 L) (L*L)
  let c : ℝ := (B:ℝ) * A * (2*(K:ℝ)+1)^(1+β)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let W : ℝ := (m+4:ℕ) * c^γ + (D₀+m+4 : ℕ)
  have hW : 0 < W := by dsimp only [W]; positivity
  apply Regularize.isBigO_extremalNumber_of_almostRegular (S.cone m) hγ hW
  filter_upwards [eventually_ge_atTop 1] with n hn G inst hf hΔ
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (1:ℝ) ≤ (n:ℝ)^γ := Real.one_le_rpow hnR hγ.le
  by_cases hδ : D₀+m+4 ≤ G.minDegree
  · let d := G.minDegree - (m+3)
    have hsub : d+(m+3) = G.minDegree := by dsimp only [d]; omega
    have hd : 0 < d := by omega
    have hd₀ : D₀ ≤ d := by omega
    have hmin : G.minDegree ≤ (m+4)*d := by
      have hl := Nat.mul_le_mul_left (m+3) hd
      simpa only [Nat.mul_one, Nat.succ_mul] using (show G.minDegree ≤ (m+3)*d + d by omega)
    have hmax : G.maxDegree ≤ K*d := hΔ.trans ((Nat.mul_le_mul_left _ hmin).trans
      (by dsimp only [K]; rw [← Nat.mul_assoc, Nat.succ_mul]; omega))
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨P,hP,hcount,hl⟩ := hgood G d hd₀ hmax hsub.le hf
    obtain ⟨a,b,X,_,hcard,hmass⟩ := PathCount.exists_light_shadow hd hP hcount hl
    have hF := card_edgeFinset_le_extremalNumber (S.free_shadow hconn hf X)
    rw [edgeFinset_card, ← Nat.card_eq_fintype_card] at hF
    have hedge : (Nat.card X.graph.edgeSet : ℝ) ≤ A*((card X.Vertex:ℝ)+1)^(1+β) :=
      (show (Nat.card X.graph.edgeSet : ℝ) ≤ extremalNumber (card X.Vertex) S.G by exact_mod_cast hF).trans (hunif _)
    have hsize : (card X.Vertex:ℝ)+1 ≤ (2*(K:ℝ)+1)*d := by
      have := hcard.trans (Nat.mul_le_mul_left _ hmax)
      have hle : (card X.Vertex:ℝ) ≤ 2*((K:ℝ)*d) := by exact_mod_cast this
      have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hed := hedge.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsize hr) hA.le)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hed
    rw [Fintype.card_fin] at hmass
    have hmR : (d:ℝ)^(m+3) ≤ (n:ℝ)*B*(Nat.card X.graph.edgeSet:ℝ) := by exact_mod_cast hmass
    have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
    have hs : (d:ℝ)^((m:ℝ)+2-β) ≤ (n:ℝ)*c := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hdR (1+β))
      calc
        _ = (d:ℝ)^(m+3) := by rw [← Real.rpow_add hdR, ← Real.rpow_natCast]; congr 1; push_cast; ring
        _ ≤ (n:ℝ)*B*(Nat.card X.graph.edgeSet:ℝ) := hmR
        _ ≤ _ := by dsimp only [c]; nlinarith only [mul_le_mul_of_nonneg_left hed (show 0 ≤ (n:ℝ)*B by positivity)]
    have hf := Real.rpow_le_rpow (Real.rpow_nonneg hdR.le _) hs hγ.le
    rw [← Real.rpow_mul hdR.le, show ((m:ℝ)+2-β)*γ = 1 by dsimp only [γ]; field_simp,
      Real.rpow_one, Real.mul_rpow (by positivity) hc] at hf
    have hmin' : (G.minDegree:ℝ) ≤ ((m:ℝ)+4)*d := by exact_mod_cast hmin
    refine hmin'.trans ((mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_)
    dsimp only [W]; push_cast
    nlinarith only [mul_nonneg (show 0 ≤ (D₀:ℝ)+(m:ℝ)+4 by positivity) (Real.rpow_nonneg (Nat.cast_nonneg n) γ)]
  · have hsmall : G.minDegree ≤ D₀+m+4 := by omega
    have hsmall' : (G.minDegree:ℝ) ≤ (D₀+m+4:ℕ) := by exact_mod_cast hsmall
    have hWle : (D₀+m+4:ℕ) ≤ W := le_add_of_nonneg_left (by positivity)
    exact hsmall'.trans (hWle.trans (le_mul_of_one_le_right hW.le hpow))

end Erdos571.Apex
