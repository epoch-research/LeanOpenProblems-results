import Submission.HubPrune
import Submission.HubLight
import Submission.HubRegular

/-! # Upper bound for the two-hub operation with length-`m+1` edge replacements -/

namespace Hub
open SimpleGraph Finset Filter
variable {U I E : Type} {H : SimpleGraph U}

/-- Convert the eventual bound to a bound for *all orders up to* `L`. This avoids
any assumption of monotonicity of extremal numbers under isolate padding. -/
private lemma uniform_envelope {p : ℝ} (hp : 0 ≤ p)
    (old : (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] fun n => (n : ℝ) ^ p) :
    ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ l ≤ L,
      (extremalNumber l H : ℝ) ≤ C * (L : ℝ) ^ p := by
  obtain ⟨c, hc, ho⟩ := old.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 ho.bound
  let B := (range N).sup (fun n => extremalNumber n H)
  let C := max c (B : ℝ)
  have hC : 0 < C := hc.trans_le (le_max_left ..)
  refine ⟨C, hC, fun L hL l hl => ?_⟩
  by_cases h : N ≤ l
  · have he : (extremalNumber l H : ℝ) ≤ c * (l : ℝ) ^ p := by
      simpa only [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg l) _)]
        using hN l h
    exact he.trans (mul_le_mul (le_max_left ..)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hl) hp)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hC.le)
  · have hB : extremalNumber l H ≤ B := le_sup (f := fun n => extremalNumber n H)
      (mem_range.mpr (Nat.lt_of_not_ge h))
    calc
      _ ≤ (B : ℝ) := by exact_mod_cast hB
      _ ≤ C := le_max_right ..
      _ ≤ _ := le_mul_of_one_le_right hC.le (Real.one_le_rpow (by exact_mod_cast hL) hp)

/-- The two-hub transfer needs only the ordinary extremal upper estimate for the old core. -/
theorem transfer [Fintype I] [Fintype E] (D : Diagram I E) (hc : D.graph.Connected) (m : ℕ)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1)
    (hu : (fun n : ℕ => (extremalNumber n D.graph : ℝ)) =O[atTop] fun n : ℕ => (n:ℝ)^(1+x)) :
    ∃ C : ℝ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ Nonempty (Placement G D m) →
      (G.edgeFinset.card : ℝ) ≤ C * (Fintype.card V : ℝ) ^ (1 + 1/((m:ℝ)+2-x)) := by
  let q : ℝ := m+2-x
  let y : ℝ := 1/q
  have hq : 1 < q := by dsimp [q]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hy : 0 < y := one_div_pos.mpr (zero_lt_one.trans hq)
  have hy' : y < 1 := (div_lt_one (zero_lt_one.trans hq)).mpr hq
  obtain ⟨K,hK,reduce⟩ := placement_regular_reduction y hy hy'
  apply reduce D m
  obtain ⟨L,d₀,c,light⟩ := many_light D m K
  obtain ⟨B,box⟩ := light_box D hc m L
  obtain ⟨J,hJ,old⟩ := uniform_envelope (by linarith : 0 ≤ 1+x) hu
  let T : ℝ := c * (B : ℝ) * J * (2*(K:ℝ)) ^ (1+x)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨max d₀ 1, T ^ y, ?_⟩
  intro V _ _ G _ d hd hdeg hb hno
  let n := Fintype.card V
  have hn : 0 < n := Fintype.card_pos
  have hd₁ : 0 < d := by omega
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₁
  obtain ⟨F,hv,hh,hbnd,hcount⟩ := light G d (by omega) hdeg hb hno
  let M : ℝ := J * ((2*K*d : ℕ) : ℝ) ^ (1+x)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA (N : ℕ) (hle : N ≤ 2*(K*d)) : extremalNumber N D.graph ≤ ⌊M⌋₊ := by
    apply Nat.le_floor
    exact old _ (show 0 < 2*K*d by positivity) N (by rwa [mul_assoc])
  have hbcount := box G (K*d) ⌊M⌋₊ (fun v => (hdeg v).2) hA hno F hv hh hbnd
  have countNat : n * d ^ (m+3) ≤ (c * B * n * ⌊M⌋₊) * n :=
    hcount.trans ((Nat.mul_le_mul_left c hbcount).trans_eq (by dsimp [n]; ring))
  rw [mul_comm n] at countNat
  have hcNat := Nat.le_of_mul_le_mul_right countNat hn
  have hcountR : (d : ℝ) ^ (m+3) ≤ (c : ℝ) * B * n * (⌊M⌋₊ : ℝ) := by exact_mod_cast hcNat
  have hpow : (d : ℝ) ^ q ≤ T * n := by
    apply (mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hd' (1+x))).mp
    calc
      _ = (d : ℝ) ^ (m+3) := by
        rw [← Real.rpow_add hd', show q+(1+x) = ((m+3:ℕ):ℝ) by dsimp [q]; push_cast; ring,
          Real.rpow_natCast]
      _ ≤ (c : ℝ) * B * n * M := hcountR.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hM) (by positivity))
      _ = _ := by
        dsimp only [T,M]; push_cast
        rw [Real.mul_rpow (by positivity : 0 ≤ 2*(K:ℝ)) hd'.le]; ring
  have hroot := (Real.le_rpow_inv_iff_of_pos hd'.le (mul_nonneg hT (Nat.cast_nonneg n))
    (zero_lt_one.trans hq)).2 hpow
  simpa only [y,one_div,Real.mul_rpow hT (Nat.cast_nonneg n)] using hroot

end Hub
