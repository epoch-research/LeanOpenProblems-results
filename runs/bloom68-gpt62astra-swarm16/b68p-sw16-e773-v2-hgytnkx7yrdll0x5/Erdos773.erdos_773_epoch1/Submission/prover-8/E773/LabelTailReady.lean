import Submission.E773.LabelTail
import Submission.E773.TailReady5

/-! # The two physical chart tails at the extraction budget
Only the original wave in the tested bounded slot is needed; no assumption on
the heavy wave or the other slot. Both estimates in `chart_tails_pair` hold on
the original unpruned label set, with the same parity and arbitrary offsets. -/
noncomputable section
namespace E773.LabelTailReady
open Finset TrianglePeaks15 LabelTail

/-- One physical slot. The scalar analytic theorem is used with `J=4N`,
`M=K` and `C=102 K^4`; only the *energy* sum is charged for multiplicity. -/
theorem chart_tail {Y P K : ℕ} (S : Finset Label) (F : Label → Chart) (i : Fin 3) (u : Wave)
    (hP : 2 ≤ P) (hheight : P^11120 ≤ Y) (hK : K ≤ P) (hlog : 3+Real.log Y ≤ (P:ℝ))
    (hY : 5 ≤ Y) (hS : S ⊆ GapMult.labels Y) (hτ : ∀ n ≤ Y^8, n.divisors.card ≤ K)
    (hM : ∀ n : ℕ, n ≤ 2*rootN Y → 4*n.divisors.card^2 ≤ K)
    (hq : ∀ l ∈ S, (F l).q i = faceQ i l)
    (hw : ∀ l ∈ S, ∀ p, (F l).w i p = part p (fun z => u (z+shift i l)*star (u z)))
    (hsu : Supported Y u) (hu : UnitBound u) (p : Fin 2) (θ : Label → ℝ) :
    ∑ l ∈ S, (F l).tailSq (rootN Y) (rootBox Y) (1/((P^1112:ℕ):ℝ)) i p (θ l) ≤
      (rootN Y:ℝ)/(P:ℝ)^50 := by
  let V := live Y S i
  have hVS : V ⊆ S := filter_subset ..
  obtain ⟨hr,hI,hf,hqY⟩ := scatterData V F i hY (hVS.trans hS)
    (fun l hl => hq l (hVS hl)) (fun _ hl => (mem_filter.mp hl).2) hτ hM
  have hY0 : 0 < Y := by omega
  have hK1 : 1 ≤ K := by simpa using hτ 1 (pow_pos hY0 8)
  have hKN : 1 ≤ 102*K^4 := Nat.mul_pos (by decide) (pow_pos hK1 4)
  have hC : 1 ≤ ((102*K^4:ℕ):ℝ) := by exact_mod_cast hKN
  have hC' : ((102*K^4:ℕ):ℝ) ≤ (P:ℝ)^11 := by exact_mod_cast TailReady5.rarity_pow hP hK
  rw [sum_live S F i p u _ θ hsu (fun l hl => hw l hl p),
    sum_chart_tailSq V F _ i p u θ (fun l hl => hw l (hVS hl) p)]
  exact TailReady5.scatter50 V (shift i) (fun l => (F l).q i) hP hheight hK
    (show 4*rootN Y ≤ 64*rootN Y by omega) hC' hlog hr hC hI hf hqY
    u (part p u) (fun l => (F l).flip i) θ hsu (supported_part hsu p) hu (unitBound_part hu p)

/-- Exactly `PeakBudget15.plane_peaks_poly`'s `hsieve` for `A=P, S'=P^1112`;
no rarity, fibre, chart tail, or local/modulated Fourier estimate as an input. -/
theorem chart_tails_pair {Y P K : ℕ} (S : Finset Label) (F : Label → Chart) (h k : Wave)
    (hP : 2 ≤ P) (hheight : P^11120 ≤ Y) (hK : K ≤ P) (hlog : 3+Real.log Y ≤ (P:ℝ))
    (hY : 5 ≤ Y) (hS : S ⊆ GapMult.labels Y) (hτ : ∀ n ≤ Y^8, n.divisors.card ≤ K)
    (hM : ∀ n : ℕ, n ≤ 2*rootN Y → 4*n.divisors.card^2 ≤ K)
    (hq : ∀ l ∈ S, ∀ i, (F l).q i = faceQ i l)
    (hw1 : ∀ l ∈ S, ∀ p, (F l).w 1 p = part p (fun z => h (z+shift 1 l)*star (h z)))
    (hw2 : ∀ l ∈ S, ∀ p, (F l).w 2 p = part p (fun z => k (z+shift 2 l)*star (k z)))
    (hsh : Supported Y h) (hsk : Supported Y k) (huh : UnitBound h) (huk : UnitBound k) :
    ∀ (p : Fin 2) (θ : Label → ℝ),
    (∑ l ∈ S, (F l).tailSq (rootN Y) (rootBox Y) (1/((P^1112:ℕ):ℝ)) 1 p (θ l)) ≤
        (rootN Y:ℝ)/(P:ℝ)^50 ∧
    (∑ l ∈ S, (F l).tailSq (rootN Y) (rootBox Y) (1/((P^1112:ℕ):ℝ)) 2 p (θ l)) ≤
        (rootN Y:ℝ)/(P:ℝ)^50 := fun p θ =>
  ⟨chart_tail S F 1 h hP hheight hK hlog hY hS hτ hM (fun l hl => hq l hl 1) hw1 hsh huh p θ,
   chart_tail S F 2 k hP hheight hK hlog hY hS hτ hM (fun l hl => hq l hl 2) hw2 hsk huk p θ⟩

end E773.LabelTailReady
