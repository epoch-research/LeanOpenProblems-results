import Submission.NonFano.FixedTail
import Submission.NonFano.GroupWireCapped
import Submission.NonFano.ValleyTrim

/-! # Accurate fixed-cap witnesses at large valley orders

Choose the small error, then the first cap, *then* the order threshold for
the fixed-cap sampling theorem. Both trims isolate vertices on the same `Fin n`.
In particular the second invocation of the finite moment inequalities still
uses the original valley order.
-/

namespace NonFano
open SimpleGraph StarTest Filter Valley

abbrev valleyOrder (j : ℕ) : ℕ := 18 * 4^j

theorem valleyOrder_pos (j : ℕ) : 0 < valleyOrder j := by unfold valleyOrder; positivity

theorem valleyOrder_strictMono : StrictMono valleyOrder := by
  apply strictMono_nat_of_lt_succ; intro j
  have hp : 0 < (4:ℕ)^j := by positivity
  simp only [valleyOrder, pow_succ]; omega

/-- Only a lower bound along the specified orders, with no limsup assumption. -/
def ValleyLower {W : Type*} (F : SimpleGraph W) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    (3-ε) * scale32 (valleyOrder j) ≤ 2 * (extremalNumber (valleyOrder j) F : ℝ)

namespace Valley
variable {W : Type*} (F : SimpleGraph W)

/-- The first cap depends on the error but not on the order. This statement
applies only where an edge lower bound is supplied, and retains that order. -/
theorem exists_dense_trim
    (hF : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], F.Free G → NoGroupWire 23 4 1000 G)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/8) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → (3-δ)*scale32 n ≤ 2*(extremalNumber n F : ℝ) →
      ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj,
        F.Free H ∧ (H.maxDegree : ℝ) ≤ K*Real.sqrt n ∧ 3-4*δ ≤ edgeRatio H := by
  obtain ⟨K,hK,hcap⟩ := exists_uniform_cap_of_noGroupWire.{0} 23 4 1000 hδ
  refine ⟨K,hK,fun n hn hl => ?_⟩
  have hs := scale32_pos hn
  have hgt : ((3-2*δ)/2)*scale32 n < (extremalNumber (Fintype.card (Fin n)) F : ℝ) := by
    rw [Fintype.card_fin]; linarith only [hl, mul_pos hδ hs]
  have hp : 0 ≤ ((3-2*δ)/2)*scale32 n := mul_nonneg (by linarith) hs.le
  obtain ⟨G,i,hfree,he⟩ := (lt_extremalNumber_iff_of_nonneg F hp).mp hgt
  let H := trimmed G (K*Real.sqrt n)
  have ht := hcap G (hF n G hfree)
  -- Abstract the edge count before rewriting card_fin in the dependent trim.
  let e (m : ℕ) := ((trimmed G (K*Real.sqrt m)).edgeFinset.card : ℝ)
  change _ ≤ e (Fintype.card (Fin n)) + _ at ht
  simp only [Fintype.card_fin, ← scale32_eq_rpow] at ht
  change (G.edgeFinset.card : ℝ) ≤ H.edgeFinset.card + δ * scale32 n at ht
  refine ⟨H,inferInstance,free_trimmed G F hfree _,trimmed_maxDegree_le G (by positivity),?_⟩
  exact (le_div_iff₀ hs).mpr (by linarith only [ht, he])

/-- For each accuracy, **every sufficiently large valley exponent** admits
a same-order witness with actual cap 6 and all five moment errors small. -/
theorem eventually_exists_close
    (hF : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      F.Free G → NoGroupWire 23 4 1000 G ∧ NoRichSample G)
    (hl : ValleyLower F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∃ H : SimpleGraph (Fin (valleyOrder j)), ∃ _ : DecidableRel H.Adj,
      F.Free H ∧ (H.maxDegree : ℝ) ≤ 6*Real.sqrt (valleyOrder j) ∧ Close H ε := by
  let δ : ℝ := min (ε/400) (1/8)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd : δ ≤ 1/8 := min_le_right ..
  have herr : 400*δ ≤ ε := by have : δ ≤ ε/400 := min_le_left ..; linarith
  obtain ⟨K,_,Hcap⟩ := exists_dense_trim F (fun n G _ hf => (hF n G hf).1) hδ hd
  obtain ⟨N,Htail⟩ := fixedCap_excess_small.{0} K 1 δ zero_lt_one hδ
  have hn := valleyOrder_strictMono.tendsto_atTop
  have hs : Tendsto (fun j => Real.sqrt (valleyOrder j)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  filter_upwards [hl δ hδ, hn.eventually_ge_atTop N, hs.eventually_ge_atTop (K/δ)]
    with j hj hnN hlarge
  let n := valleyOrder j
  have hn0 : 0 < n := valleyOrder_pos j
  have hn2 : 0 < (n : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hn0) _
  obtain ⟨G,i,hfree,hD,he⟩ := Hcap n hn0 hj
  obtain ⟨hw,hnr⟩ := hF n G hfree
  have hz : 1 ≤ zRatio G := by
    linarith only [varianceRatio_nonneg G, varianceRatio_eq G hn0, he, hd]
  have hz' : 1*(n : ℝ)^2 ≤ Z G := (le_div_iff₀ hn2).mp hz
  have hx : excessRatio G ≤ δ := (div_le_iff₀ hn2).mpr <| by
    simpa only [Fintype.card_fin] using Htail G (by simpa only [Fintype.card_fin] using hnN) hw hnr
      (by simpa only [Fintype.card_fin] using hD) (by simpa only [Fintype.card_fin] using hz')
  have hdiag := diagRatio_le G hn0 hD (show K ≤ δ*Real.sqrt n by
    rw [mul_comm δ]; exact (div_le_iff₀ hδ).mp hlarge)
  exact ⟨trimmed G (6*Real.sqrt n),inferInstance,free_trimmed G F hfree _,
    trimmed_maxDegree_le G (by positivity), close_fixedTrim G hn0 hδ.le herr he hx hdiag⟩

end Valley
end NonFano
