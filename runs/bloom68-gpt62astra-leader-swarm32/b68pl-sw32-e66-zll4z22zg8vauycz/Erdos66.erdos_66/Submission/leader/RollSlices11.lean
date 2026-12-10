import Submission.RollCore
import Submission.Local
import Submission.EpochSlices11

/-! # Pointwise assembly for the actual rolling model

If `n` is in epoch `t+1`, the cut at `N t` leaves four central possible chart pairs.
-/

open Finset Erdos66.ArchWeights

namespace Erdos66.Roll

variable (M : Model)

/-- Lower truncation `m` in `ArchWeights.center`; the inequality `m < a` is `N t ≤ a`. -/
def Model.nearCut (t : ℕ) := M.N t - 1

def adj (t : ℕ) (u : Bool) := if u then t+1 else t

/-- Exact finite realized weighted edge sum, for any choice of retained candidate set. -/
noncomputable def Model.activeCount (on : Key → Bool) (i j : ℕ) (E : Finset (ℕ×ℕ)) : ℝ :=
  ∑ p ∈ E, if on (M.key i p.1) = true ∧ on (M.key j p.2) = true then 1 else 0

lemma Model.activeCount_nonneg (on : Key → Bool) (i j : ℕ) (E : Finset (ℕ×ℕ)) :
    0 ≤ M.activeCount on i j E := by
  unfold Model.activeCount
  apply sum_nonneg; intro p hp; split <;> norm_num

lemma Model.activeCount_card (on : Key → Bool) (i j : ℕ) (E : Finset (ℕ×ℕ)) :
    M.activeCount on i j E = ((E.filter (fun p ↦ on (M.key i p.1) = true ∧ on (M.key j p.2) = true)).card:ℝ) := by
  simp [Model.activeCount, sum_boole]

/-- Geometric interval shape underlying the four realized slices. -/
lemma Model.mem_center_slice_iff (hN : Monotone M.N) {t n a : ℕ} (hpos : 0 < M.N t)
    (hn : n < M.N (t+2)) (ha : a ≤ n) (uv : Bool × Bool) :
    a ∈ slice (M.nearCut t) (M.N (t+1)) n uv ↔
       M.N (adj t uv.1) ≤ a ∧ a < M.N (adj t uv.1 + 1) ∧
       M.N (adj t uv.2) ≤ n-a ∧ n-a < M.N (adj t uv.2 + 1) := by
  have hB : M.N t ≤ M.N (t+1) := hN (Nat.le_succ t)
  have hn' : n < M.N (t+1+1) := hn
  rcases uv with ⟨p,q⟩
  cases p <;> cases q <;> simp [Model.nearCut, Erdos66.ArchWeights.slice, epochLabel, adj, mem_Ico] <;> omega

lemma Model.activeCount_all_near (hN : Monotone M.N)
    (hep : ∀ a j, M.N 0 ≤ a → M.N j ≤ a → a < M.N (j+1) → M.epoch a = j)
    {t n : ℕ} (hpos : 0 < M.N t) (hn : n < M.N (t+2)) (uv : Bool × Bool) (on : Key → Bool) :
    M.activeCount on (adj t uv.1) (adj t uv.2) (M.pairs n (adj t uv.1) (adj t uv.2) (fun _ _ ↦ True)) =
      sliceCount (M.selected on) (M.nearCut t) (M.N (t+1)) n uv := by
  classical
  let I := slice (M.nearCut t) (M.N (t+1)) n uv
  have hI : I = (range (n+1)).filter fun a ↦ a∈I := by
    ext a
    simp only [mem_filter, mem_range, Nat.lt_succ_iff, iff_and_self]
    intro ha; have hh := slice_mem ha; omega
  unfold Model.activeCount Model.pairs
  rw [sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sliceCount]
  change _ = ∑ a ∈ I, _
  rw [hI, sum_filter]
  refine sum_congr rfl fun a ha ↦ ?_
  have han : a ≤ n := by simpa using ha
  have hiff := M.mem_center_slice_iff hN hpos hn han uv
  dsimp only [Prod.fst, Prod.snd]
  by_cases h : a ∈ I
  · obtain ⟨ha1,ha2,hb1,hb2⟩ := hiff.mp h
    have ha0 := (hN (Nat.zero_le _)).trans ha1
    have hb0 := (hN (Nat.zero_le _)).trans hb1
    have he1 := hep _ _ ha0 ha1 ha2
    have he2 := hep _ _ hb0 hb1 hb2
    simp [h,ha1,ha2,hb1,hb2,Model.selected,he1,he2,ha0,hb0]
    by_cases h1 : M.raw (adj t uv.1) a <;> by_cases h2 : M.raw (adj t uv.2) (n-a) <;> simp [h1,h2]
  · have hb := mt hiff.mpr h
    simp only [h, if_false, and_true]
    apply if_neg
    tauto

lemma Model.activeCount_all_eq (hl : Monotone M.left) {t n : ℕ} (hn : n < M.N (t+2))
    (uv : Bool × Bool) (on : Key → Bool) :
    M.activeCount on (adj t uv.1) (adj t uv.2) (M.pairs n (adj t uv.1) (adj t uv.2) (fun _ _ ↦ True)) =
      sliceCount (M.selected on) (M.nearCut t) (M.N (t+1)) n uv :=
  M.activeCount_all_near (M.N_mono hl) (fun _ _ _ ↦ M.epoch_eq_of_mem hl) (M.N_pos _) hn uv on

/-- The product-marginal sum, including the artificial product on same-slot pairs.
The diagonal is paid for deterministically; it need not equal its product marginal. -/
noncomputable def Model.pairMean (p : Key → ℝ) (i j : ℕ) (E : Finset (ℕ × ℕ)) : ℝ :=
  ∑ e ∈ E, p (M.key i e.1) * p (M.key j e.2)

lemma Model.pairMean_nonneg {p : Key → ℝ} (hp : ∀ k, 0 ≤ p k) (i j : ℕ) (E : Finset (ℕ × ℕ)) :
    0 ≤ M.pairMean p i j E := sum_nonneg fun _ _ ↦ mul_nonneg (hp _) (hp _)

lemma Model.activeCount_le_card (on : Key → Bool) (i j : ℕ) (E : Finset (ℕ × ℕ)) :
    M.activeCount on i j E ≤ E.card := by
  rw [M.activeCount_card]; exact_mod_cast card_filter_le ..

lemma Model.pairMean_le_card {p : Key → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (i j : ℕ) (E : Finset (ℕ × ℕ)) :
    M.pairMean p i j E ≤ E.card := by
  unfold Model.pairMean
  exact (sum_le_sum (fun x (_ : x ∈ E) ↦ mul_le_one₀ (hp1 _) (hp0 _) (hp1 _))).trans_eq (by simp)

lemma Model.pairMean_mono {p : Key → ℝ} (hp0 : ∀ k, 0 ≤ p k) (i j : ℕ) {E F : Finset (ℕ × ℕ)} (h : E ⊆ F) :
    M.pairMean p i j E ≤ M.pairMean p i j F :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ mul_nonneg (hp0 _) (hp0 _)

noncomputable def Model.rawPairs (n i j : ℕ) := M.pairs n i j (fun _ _ ↦ True)
noncomputable def Model.goodPairs (n i j : ℕ) := M.pairs n i j fun a b ↦ ¬ M.diag i j a b ∧ ¬ M.bad n i j a b
noncomputable def Model.badPairs (n i j : ℕ) := M.pairs n i j fun a b ↦ ¬ M.diag i j a b ∧ M.bad n i j a b
noncomputable def Model.diagPairs (n i j : ℕ) := M.pairs n i j (M.diag i j)

lemma Model.pairs_mono (n i j : ℕ) {P Q : ℕ → ℕ → Prop} (h : ∀ a b, P a b → Q a b) :
    M.pairs n i j P ⊆ M.pairs n i j Q := by
  classical
  intro e he
  simp only [Model.pairs, mem_filter] at *
  exact ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2.1,he.2.2.2.2.2.1,he.2.2.2.2.2.2.1,h _ _ he.2.2.2.2.2.2.2⟩

lemma Model.sum_three_pairs (n i j : ℕ) (f : ℕ × ℕ → ℝ) :
    ∑ e ∈ M.rawPairs n i j, f e = (∑ e ∈ M.goodPairs n i j, f e) + (∑ e ∈ M.badPairs n i j, f e) +
      (∑ e ∈ M.diagPairs n i j, f e) := by
  classical
  simp only [Model.rawPairs, Model.goodPairs, Model.badPairs, Model.diagPairs, Model.pairs,
    sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hd : M.diag i j e.1 e.2 <;> by_cases hb : M.bad n i j e.1 e.2 <;> simp [hd,hb]

/-- Factual estimates outside the finite graph exceptions for one of the four slices.
Nothing is required at same-key pairs from the concentration estimates. -/
structure Model.NearControl (on : Key → Bool) (p : Key → ℝ) (t n : ℕ) (uv : Bool × Bool)
    (ρ E G B D : ℝ) : Prop where
  raw : |M.pairMean p (adj t uv.1) (adj t uv.2) (M.rawPairs n (adj t uv.1) (adj t uv.2)) -
    sliceMass (M.nearCut t) (M.N (t+1)) n uv| ≤ ρ * sliceMass (M.nearCut t) (M.N (t+1)) n uv + E
  good : |M.activeCount on (adj t uv.1) (adj t uv.2) (M.goodPairs n (adj t uv.1) (adj t uv.2)) -
    M.pairMean p (adj t uv.1) (adj t uv.2) (M.goodPairs n (adj t uv.1) (adj t uv.2))| ≤ G
  badMean : M.pairMean p (adj t uv.1) (adj t uv.2) (M.badPairs n (adj t uv.1) (adj t uv.2)) ≤ B
  badCount : M.activeCount on (adj t uv.1) (adj t uv.2) (M.badPairs n (adj t uv.1) (adj t uv.2)) ≤ B
  diag : ((M.diagPairs n (adj t uv.1) (adj t uv.2)).card : ℝ) ≤ D

lemma Model.NearControl.slice (hl : Monotone M.left) {on p t n uv ρ E G B D} (hn : n < M.N (t+2))
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (h : M.NearControl on p t n uv ρ E G B D) :
    |sliceCount (M.selected on) (M.nearCut t) (M.N (t+1)) n uv - sliceMass (M.nearCut t) (M.N (t+1)) n uv| ≤
       ρ * sliceMass (M.nearCut t) (M.N (t+1)) n uv + (E+G+B+D) := by
  let i := adj t uv.1
  let j := adj t uv.2
  let b := M.badPairs n i j
  let d := M.diagPairs n i j
  have hcp : M.activeCount on i j (M.rawPairs n i j) = M.activeCount on i j (M.goodPairs n i j) +
      M.activeCount on i j b + M.activeCount on i j d := M.sum_three_pairs ..
  have hmp : M.pairMean p i j (M.rawPairs n i j) = M.pairMean p i j (M.goodPairs n i j) +
      M.pairMean p i j b + M.pairMean p i j d := M.sum_three_pairs ..
  have hm := abs_le.mp h.raw
  have hg := abs_le.mp h.good
  have hb1 := M.activeCount_nonneg on i j b
  have hb2 := M.pairMean_nonneg hp0 i j b
  have hd1 := (M.activeCount_le_card on i j d).trans h.diag
  have hd2 := (M.pairMean_le_card hp0 hp1 i j d).trans h.diag
  rw [← M.activeCount_all_eq hl hn]
  change |M.activeCount on i j (M.rawPairs n i j) - _| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [hm.1,hm.2,hg.1,hg.2,h.badMean,h.badCount,hcp,hmp,hb1,hb2,
    M.activeCount_nonneg on i j d,M.pairMean_nonneg hp0 i j d,hd1,hd2]

/-- The concrete radix growth separates next-epoch sums from pairs of two far integers. -/
lemma Model.four_N_le_N_succ (hl : Monotone M.left) (t : ℕ) : 4 * M.N t ≤ M.N (t+1) := by
  calc 4 * M.N t = (M.U t * 4) * M.L t := by unfold Model.N; ring
       _ ≤ (M.U t * M.rad t) * M.L (t+1) :=
         Nat.mul_le_mul (Nat.mul_le_mul_left _ (M.rad_four_le _)) ((M.L_mono hl) (Nat.le_succ t))
       _ = M.N (t+1) := rfl

lemma Model.remote_mass_epoch (hl : Monotone M.left) {n t : ℕ} (hn : M.N (t+1) ≤ n) :
    mass (remote (M.nearCut t) n) ≤
      4 * Real.sqrt (2 * (M.N t:ℝ) / (M.N (t+1):ℝ)) * Real.log (n+1:ℝ) := by
  have hx := M.four_N_le_N_succ hl t
  have hm : M.nearCut t ≤ n := by unfold Model.nearCut; omega
  have hmu : M.nearCut t+1 = M.N t := by have := M.N_pos t; unfold Model.nearCut; omega
  have hu : (M.nearCut t:ℝ)+1 = M.N t := by exact_mod_cast hmu
  have hv : (M.N (t+1):ℝ) ≤ 2 * (((n - M.nearCut t:ℕ):ℝ)+1) := by
    exact_mod_cast (by omega : M.N (t+1) ≤ 2 * ((n - M.nearCut t)+1))
  have hq : Real.sqrt ((M.nearCut t:ℝ)+1) / Real.sqrt (((n - M.nearCut t:ℕ):ℝ)+1) ≤
      Real.sqrt (2 * (M.N t:ℝ) / (M.N (t+1):ℝ)) := by
    rw [← Real.sqrt_div (by positivity : 0 ≤ (M.nearCut t:ℝ)+1), hu]
    apply Real.sqrt_le_sqrt
    apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast M.N_pos _)).2
    nlinarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (M.N t) : (0:ℝ) ≤ M.N t)]
  exact (mass_remote_le _ _ hm).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by norm_num))
       (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])))

lemma sumRep_conv_error_of_center (A : Set ℕ) (m n : ℕ) {Q R S : ℝ}
    (hc : |realCount A (center m n) - mass (center m n)| ≤ Q)
    (hr : realCount A (remote m n) ≤ R) (hm : mass (remote m n) ≤ S) :
    |(AdditiveCombinatorics.sumRep A n : ℝ) - conv weight weight n| ≤ Q + R + S := by
  classical
  have hn : 0 ≤ realCount A (remote m n) := by unfold realCount; exact sum_nonneg fun _ _ ↦ by split <;> norm_num
  have hs := mass_nonneg (remote m n)
  rw [← realCount_split A m n, ← mass_split m n]
  obtain ⟨hcl,hcr⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma conv_log_error (n : ℕ) (hn : 0 < n) : |conv weight weight n - Real.log n| ≤ 6 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ)<n := by positivity
  have hl := Real.log_le_log hpos (show (n:ℝ) ≤ n+1 by linarith)
  have hu := Real.log_le_log (by positivity : (0:ℝ)<n+1) (show (n:ℝ)+1 ≤ n*2 by linarith)
  rw [Real.log_mul (ne_of_gt hpos) (by norm_num)] at hu
  have hln := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  obtain ⟨hlw,huw⟩ := conv_weight_bounds n
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Exterior of the finite bad events implies a deterministic absolute count estimate. -/
theorem Model.sumRep_pointwise (hl : Monotone M.left) {p on t n ρ E G B D R}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (hn : M.N (t+1) ≤ n) (hn' : n < M.N (t+2))
    (hρ : 0 ≤ ρ) (hh : ∀ uv, M.NearControl on p t n uv ρ E G B D)
    (hr : realCount (M.selected on) (remote (M.nearCut t) n) ≤ R) :
    |(AdditiveCombinatorics.sumRep (M.selected on) n:ℝ) - Real.log n| ≤
    ρ * Real.log (n+1:ℝ) + 4*(E+G+B+D) + R +
       4 * Real.sqrt (2 * (M.N t:ℝ)/(M.N (t+1):ℝ)) * Real.log (n+1:ℝ) + 6 := by
  have hA := four_slice_bound (M.selected on) (M.nearCut t) (M.N (t+1)) n hρ
    (fun uv ↦ Model.NearControl.slice M hl hn' hp0 hp1 (hh uv))
  have h := sumRep_conv_error_of_center (M.selected on) _ n hA hr (M.remote_mass_epoch hl hn)
  have hc := conv_log_error n ((M.N_pos _).trans_le hn)
  obtain ⟨hlc,huc⟩ := abs_le.mp hc
  obtain ⟨hla,hua⟩ := abs_le.mp h
  have hm := mul_le_mul_of_nonneg_left ((conv_weight_bounds n).2) hρ
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Relative finite-target form with errors measured against `log n`. The explicit
coefficient depends on the adjacent epoch scales, not on the mask or on `n`. -/
theorem Model.finiteTarget (hl : Monotone M.left) {p on t n ρ ε ζ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (hn : M.N (t+1) ≤ n) (hn' : n < M.N (t+2))
    (hρ : 0 ≤ ρ) (hh : ∀ uv, M.NearControl on p t n uv ρ (ε*Real.log n) (ε*Real.log n) (ε*Real.log n) (ε*Real.log n))
    (hr : realCount (M.selected on) (remote (M.nearCut t) n) ≤ ζ * Real.log n) :
    |(AdditiveCombinatorics.sumRep (M.selected on) n : ℝ) - Real.log n| ≤
      (2*ρ+16*ε+ζ+8*Real.sqrt (2*(M.N t:ℝ)/(M.N (t+1):ℝ))+6/Real.log (M.N (t+1))) * Real.log n := by
  have h := M.sumRep_pointwise hl hp0 hp1 hn hn' hρ hh hr
  have hn4 : 4 ≤ M.N (t+1) := by have := M.N_pos t; have := M.four_N_le_N_succ hl t; omega
  have hx : (1:ℝ) < M.N (t+1) := by exact_mod_cast (show 1 < M.N (t+1) by omega)
  have hy : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hlog := Real.log_pos hx
  have hle := Real.log_le_log (by positivity : (0:ℝ) < n+1) (show (n:ℝ)+1 ≤ n^2 by nlinarith)
  rw [Real.log_pow] at hle
  norm_num only [Nat.cast_ofNat] at hle
  have hc : 6 ≤ (6/Real.log (M.N (t+1)))*Real.log n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog]; gcongr
  linarith only [h,hc, mul_le_mul_of_nonneg_left hle hρ,
    mul_le_mul_of_nonneg_left hle (show 0 ≤ 4*Real.sqrt (2*(M.N t:ℝ)/M.N (t+1)) by positivity)]

open Filter
open scoped Topology

/-- The coefficient delivered by `finiteTarget` tends to zero from the epoch ratio and
three error schedules alone; there is no division by a potentially tiny slice mass. -/
lemma Model.finiteCoeff_tendsto (ρ ε ζ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0)) (hζ : Tendsto ζ atTop (𝓝 0))
    (hscale : Tendsto (fun t ↦ (M.N t:ℝ)/M.N (t+1)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ 2*ρ t + 16*ε t + ζ t + 8*Real.sqrt (2*(M.N t:ℝ)/M.N (t+1)) +
      6/Real.log (M.N (t+1))) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℕ ↦ (M.N (t+1):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (M.tendsto_N.comp (tendsto_add_atTop_nat 1))
  have hs := (Real.continuous_sqrt.tendsto (2*0)).comp (hscale.const_mul 2)
  simpa [mul_div_assoc] using (((((hρ.const_mul 2).add (hε.const_mul 16)).add hζ).add (hs.const_mul 8)).add
    ((tendsto_const_nhds (x := (6:ℝ))).div_atTop (Real.tendsto_log_atTop.comp ht)))

end Erdos66.Roll
