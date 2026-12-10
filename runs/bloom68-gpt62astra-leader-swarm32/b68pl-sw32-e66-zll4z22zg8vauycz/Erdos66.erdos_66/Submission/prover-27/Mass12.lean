import Submission.Bad12
import Submission.RollRate25
import Submission.RollSlices11

/-! # Nearby raw and sparse means for the actual rate, finsets and four slices

These statements are about the exact candidate sets used by the graph tests,
with no approximation of the modular digit kernel itself. -/
namespace Erdos66.Roll.Near12
open Finset Filter Erdos66.ArchWeights Erdos66.PeriodicTransfer
variable (M : Model)

noncomputable def density (n i j : ℕ) (B : ℕ → ℕ → Prop) : ℝ :=
  let P := M.U (max i j)
  (cycle M P n i j B:ℝ)*M.den i*M.den j/P

/-- Expected archimedean mass on exactly one pair of charts. -/
noncomputable def binMass (n i j : ℕ) : ℝ := ∑ x ∈ bin M n i j, weight x*weight (n-x)

lemma binMass_nonneg (n i j : ℕ) : 0 ≤ binMass M n i j :=
  sum_nonneg fun _ _ ↦ mul_nonneg (weight_nonneg _) (weight_nonneg _)

lemma binMass_le_log (n i j : ℕ) : binMass M n i j ≤ Real.log (n+1:ℝ) := by
  apply le_trans _ (conv_weight_bounds n).2
  rw [conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx; exact mem_range.mpr (Nat.lt_succ_of_le ((mem_bin M).mp hx).1)
  · intro _ _ _; exact mul_nonneg (weight_nonneg _) (weight_nonneg _)

lemma bin_eq_slice (hl : Monotone M.left) {t n : ℕ} (hn : n < M.N (t+2)) (uv : Bool × Bool) :
    bin M n (adj t uv.1) (adj t uv.2) = Erdos66.ArchWeights.slice (M.nearCut t) (M.N (t+1)) n uv := by
  ext x
  by_cases hx : x ≤ n
  · rw [mem_bin, M.mem_center_slice_iff (M.N_mono hl) (M.N_pos t) hn hx uv]; simp [hx]
  · apply iff_of_false
    · exact mt (fun h ↦ ((mem_bin M).mp h).1) hx
    · intro h; have h' := (slice_mem h).2.1; omega

lemma binMass_eq_slice (hl : Monotone M.left) {t n : ℕ} (hn : n < M.N (t+2)) (uv : Bool × Bool) :
    binMass M n (adj t uv.1) (adj t uv.2) = sliceMass (M.nearCut t) (M.N (t+1)) n uv := by
  rw [binMass,sliceMass,bin_eq_slice M hl hn uv]

lemma rawMean_eq (n i j : ℕ) : idealMean M M.rate n i j = M.pairMean M.rate i j (M.rawPairs n i j) := rfl

lemma good_le_raw (n i j : ℕ) : M.pairMean M.rate i j (M.goodPairs n i j) ≤ M.pairMean M.rate i j (M.rawPairs n i j) :=
  M.pairMean_mono M.rate_nonneg _ _ (M.pairs_mono _ _ _ (fun _ _ _ ↦ True.intro))

/-- Quantitative adjustment factors for center-boundary errors. -/
private lemma coef_bounds {P cut : ℕ} (hp : 2*P ≤ cut) (hc : 0 < cut) :
    let u := (P:ℝ)/cut
    0 ≤ u ∧ u ≤ 1/2 ∧ ((P:ℝ)/(cut+1:ℝ)) ≤ u ∧ (1+2*u)^2 ≤ 4 ∧ (1+2*u)^2-1 ≤ 6*u := by
  intro u
  have hc' : 0 < (cut:ℝ) := by exact_mod_cast hc
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hub : u ≤ 1/2 := by
    dsimp [u]; rw [div_le_iff₀ hc']; have hh : 2*(P:ℝ) ≤ cut := by exact_mod_cast hp
    linarith
  have hu2 : u * u ≤ u*(1/2) := mul_le_mul_of_nonneg_left hub hu
  refine ⟨hu,hub, div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc' (by linarith), by nlinarith, by nlinarith⟩

/-- The unclipped epoch identity is a `Rates.rate_key_eq` conclusion. -/
def UnclippedAt (t : ℕ) : Prop := ∀ x, M.N t ≤ x → x < M.N (t+1) →
    M.rate (M.key t x) = M.den t*weight (x/M.U t*M.U t)

/-- Absolute-error version of the unrestricted count transfer (constants are
uniform in both chart labels). -/
lemma raw_error_on {i j n cut : ℕ} {ρ : ℝ} (hki : M.k i ∣ M.U i) (hkj : M.k j ∣ M.U j)
    (hcut_i : cut ≤ M.N i) (hcut_j : cut ≤ M.N j) (hslack : 2*M.U (max i j) ≤ cut)
    (hu_i : UnclippedAt M i) (hu_j : UnclippedAt M j) (hr : ρ ≤ 1)
    (h : |density M n i j (fun _ _ ↦ True) - 1| ≤ ρ) :
    |M.pairMean M.rate i j (M.rawPairs n i j) - binMass M n i j| ≤
       (ρ+36*((M.U (max i j):ℝ)/cut))*Real.log (n+1:ℝ) := by
  let P := M.U (max i j)
  let u := (P:ℝ)/cut
  let W := binMass M n i j
  let L := Real.log (n+1:ℝ)
  let D := (1+2*u)^2-1
  have hp := M.U_pos (max i j)
  have hc : 0 < cut := by omega
  have ⟨hu,hub,hub',hf,hd⟩ := coef_bounds (P:=P) hslack hc
  have hr0 := (abs_nonneg _).trans h
  have hL : 0 ≤ L := Real.log_nonneg (by simp)
  have hD0 : 0 ≤ D := by dsimp [D]; nlinarith [sq_nonneg u]
  have hD : D ≤ 6*u := hd
  have hz := idealMean_close M M.rate (A:=Erdos66.ArchWeights.a) hki hkj a_antitone (fun _ ↦ (a_pos _).le) a_le_invSqrt
    weight_local hcut_i hcut_j hslack hu_i hu_j (by simpa [density] using h)
  change |M.pairMean M.rate i j (M.rawPairs n i j) - binMass M n i j| ≤ _ at hz
  have hz' : |M.pairMean M.rate i j (M.rawPairs n i j) - W| ≤
      (ρ+D*(1+ρ))*W + (1+D)*(3*(1+ρ)*((P:ℝ)/(cut+1:ℝ))*L) := by
    convert hz using 1 <;> dsimp [W,D,P,u,L,binMass,weight,profile] <;> ring
  have hmain : ρ+D*(1+ρ) ≤ ρ+12*u := by nlinarith only [hD, mul_nonneg hD0 (sub_nonneg.mpr hr)]
  have hend : (1+D)*(3*(1+ρ)*((P:ℝ)/(cut+1:ℝ))*L) ≤ 4*(3*2*u*L) := by
    have hf' : 1+D ≤ 4 := by dsimp only [D]; linarith only [hf]
    apply mul_le_mul hf' _ (by positivity) (by norm_num)
    apply mul_le_mul_of_nonneg_right _ hL
    exact mul_le_mul (by linarith only [hr]) hub' (by positivity) (by norm_num)
  calc _ ≤ _ := hz'
       _ ≤ (ρ+12*u)*L + 4*(3*2*u*L) := add_le_add (mul_le_mul hmain (binMass_le_log M ..) (binMass_nonneg M ..) (by positivity)) hend
       _ = _ := by dsimp only [P,L,u]; ring

/-- Sparse actual means include neither diagonal nor successful independent-pair
pretenses. Only product surrogate of genuinely bad, non-diagonal pairs appears. -/
lemma bad_le_on {i j n cut : ℕ} {κ : ℝ} (hki : M.k i ∣ M.U i) (hkj : M.k j ∣ M.U j)
    (hcut_i : cut ≤ M.N i) (hcut_j : cut ≤ M.N j) (hslack : 2*M.U (max i j) ≤ cut)
    (h : density M n i j (badLabel M n i j) ≤ κ) :
    M.pairMean M.rate i j (M.badPairs n i j) ≤ (10*κ)*Real.log (n+1:ℝ) := by
  let P := M.U (max i j)
  let L := Real.log (n+1:ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by simp)
  have hk : 0 ≤ κ := (show 0 ≤ density M n i j _ by unfold density; positivity).trans h
  have hp := M.U_pos (max i j)
  have hc : 0 < cut := by omega
  have ⟨hu,hub,hub',hf,hd⟩ := coef_bounds (P:=P) hslack hc
  have hz := filteredMean_le M M.rate M.rate_nonneg (A:=Erdos66.ArchWeights.a) hki hkj a_antitone
    (fun _ ↦ (a_pos _).le) a_le_invSqrt weight_local hcut_i hcut_j hslack
    (fun x ↦ M.rate_le_den_weight (M.key i x)) (fun x ↦ M.rate_le_den_weight (M.key j x))
    (badLabel M n i j) (M.badPairs n i j) (M.pairs_mono _ _ _ (fun _ _ _ ↦ True.intro)) (fun e he ↦ ?_) h
  · have h1 : (1+2*(P:ℝ)/cut)^2 ≤ 4 := by convert hf using 1 <;> ring
    have h2 : 3*(P:ℝ)/(cut+1:ℝ) ≤ 3*(1/2:ℝ) := by linear_combination 3 * (hub'.trans hub)
    change M.pairMean M.rate i j (M.badPairs n i j) ≤
      (1+2*(P:ℝ)/cut)^2*κ*(binMass M n i j + 3*(P:ℝ)/(cut+1:ℝ)*L) at hz
    have h3 := add_le_add (binMass_le_log M n i j) (mul_le_mul_of_nonneg_right h2 hL)
    calc _ ≤ _ := hz
         _ ≤ (4*κ)*(L+(3*(1/2))*L) := mul_le_mul (mul_le_mul_of_nonneg_right h1 hk) h3 (add_nonneg (binMass_nonneg M ..) (by positivity)) (by positivity)
         _ = _ := by ring
  · simp only [Model.badPairs,Model.pairs,mem_filter] at he
    exact he.2.2.2.2.2.2.2.2

/- Freezing a `v`-epoch table bounds all three means used by its tests. -/

/-- Uniform error to ask for from the full and filtered modular estimates and
from the ratio between the period and the near cut. -/
noncomputable def demand (y : ℝ) : ℝ := min (1/128) (y/128)

lemma demand_pos {y : ℝ} (hy : 0 < y) : 0 < demand y := lt_min (by norm_num) (by positivity)

structure SiteMass (v n : ℕ) (y : ℝ) : Prop where
  raw : ∀ uv : Bool × Bool,
    let i := adj (v-1) uv.1
    let j := adj (v-1) uv.2
    |M.pairMean M.rate i j (M.rawPairs n i j) - sliceMass (M.nearCut (v-1)) (M.N v) n uv| ≤ y*Real.log (M.N v)
  good : ∀ i ∈ Icc (v-1) v, ∀ j ∈ Icc (v-1) v,
    M.pairMean M.rate i j (M.goodPairs n i j) ≤ 4*Real.log (M.N v)
  bad : ∀ i ∈ Icc (v-1) v, ∀ j ∈ Icc (v-1) v,
    M.pairMean M.rate i j (M.badPairs n i j) ≤ y*Real.log (M.N v)

/-- The full period size and density estimates need only refer to the four
adjacent stage pairs. `v` is the true target epoch. -/
lemma siteMass_of_close (hl : Monotone M.left) {v n : ℕ} (hv : 0 < v)
    (hn : n < M.N (v+1)) {y : ℝ} (hy : 0 < y)
    (hk : ∀ i ∈ Icc (v-1) v, M.k i ∣ M.U i)
    (hu : ∀ i ∈ Icc (v-1) v, UnclippedAt M i)
    (hslack : (M.U v:ℝ)/M.N (v-1) ≤ demand y)
    (hlog : Real.log (n+1:ℝ) ≤ 2*Real.log (M.N v))
    (hfull : ∀ i ∈ Icc (v-1) v, ∀ j ∈ Icc (v-1) v,
      |density M n i j (fun _ _ ↦ True)-1| ≤ demand y)
    (hbad : ∀ i ∈ Icc (v-1) v, ∀ j ∈ Icc (v-1) v,
      density M n i j (badLabel M n i j) ≤ demand y) : SiteMass M v n y := by
  let cut := M.N (v-1)
  let ell := Real.log (M.N v:ℝ)
  let g := demand y
  have hg : 0 ≤ g := (demand_pos hy).le
  have hgsmall : g ≤ 1/128 := min_le_left _ _
  have hgy : g ≤ y/128 := min_le_right _ _
  have hL : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by simp)
  have he : 0 ≤ ell := Real.log_nonneg (by exact_mod_cast M.N_pos v)
  have hc : (0:ℝ) < cut := by exact_mod_cast M.N_pos (v-1)
  have hk' : 2*M.U v ≤ cut := by
    have hh := (div_le_iff₀ hc).1 (hslack.trans (by dsimp only [g] at hgsmall; linarith only [hgsmall] : demand y ≤ 1/2))
    exact_mod_cast (show 2*(M.U v:ℝ) ≤ cut by linarith only [hh])
  have hm {i j : ℕ} (hi : i ∈ Icc (v-1) v) (hj : j ∈ Icc (v-1) v) : M.U (max i j) ≤ M.U v :=
    M.U_mono (max_le (mem_Icc.mp hi).2 (mem_Icc.mp hj).2)
  have hci {i : ℕ} (hi : i ∈ Icc (v-1) v) : cut ≤ M.N i := M.N_mono hl (mem_Icc.mp hi).1
  have hraw {i j : ℕ} (hi : i∈Icc (v-1) v) (hj : j∈Icc (v-1) v) :
      |M.pairMean M.rate i j (M.rawPairs n i j) - binMass M n i j| ≤ 74*g*ell := by
    have h := raw_error_on M (hk _ hi) (hk _ hj) (hci hi) (hci hj) ((Nat.mul_le_mul_left 2 (hm hi hj)).trans hk')
      (hu _ hi) (hu _ hj) (by linarith only [hgsmall] : g ≤ 1) (hfull i hi j hj)
    have hu' : (M.U (max i j):ℝ)/cut ≤ g :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hm hi hj) hc.le).trans hslack
    refine h.trans ?_
    calc _ ≤ (g+36*g)*(2*ell) := mul_le_mul (by dsimp only [g]; linarith only [hu']) hlog hL (by positivity)
         _ = _ := by ring
  have hadj (b : Bool) : adj (v-1) b ∈ Icc (v-1) v := by cases b <;> simp [adj] <;> omega
  constructor
  · intro uv
    have h := hraw (hadj uv.1) (hadj uv.2)
    have hsucc : v - 1 + 1 = v := by omega
    have hs := binMass_eq_slice M hl (t:=v-1) (n:=n) (by simpa only [show v-1+2=v+1 by omega] using hn) uv
    rw [hs,hsucc] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hgy,hy] : 74*g ≤ y) he)
  · intro i hi j hj
    have h := (abs_le.mp (hraw hi hj)).2
    have h' := mul_le_mul_of_nonneg_right (by linarith only [hgsmall] : 74*g ≤ 2) he
    have hb := (binMass_le_log M n i j).trans hlog
    calc _ ≤ _ := good_le_raw M n i j
         _ ≤ 4*ell := by linarith only [h,h',hb]
  · intro i hi j hj
    have h := bad_le_on M (hk _ hi) (hk _ hj) (hci hi) (hci hj) ((Nat.mul_le_mul_left 2 (hm hi hj)).trans hk') (hbad i hi j hj)
    calc _ ≤ _ := h
         _ ≤ (10*g)*(2*ell) := mul_le_mul_of_nonneg_left hlog (by positivity)
         _ = (20*g)*ell := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hgy,hy]) he

lemma eventual_adj {X : ℕ → Prop} (h : ∀ᶠ v in atTop, X v) : ∀ᶠ v in atTop, ∀ i ∈ Icc (v-1) v, X i := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (t+1)] with v hv i hi
  have h' := (mem_Icc.mp hi).1
  exact ht i (by omega)

/-- Supply the eventual full-period inputs before sign, sparse-label and
carry-buffer errors have been weighted. -/
def Full (d : ℕ → ℕ) (e : ℕ → ℝ) : Prop := ∀ᶠ v in atTop, ∀ i ∈ Icc (v-1) v,
    ∀ j ∈ Icc (v-1) v, ∀ n, |density M n i j (fun _ _ ↦ True)-1| ≤ e (d v)

def Sparse (d : ℕ → ℕ) (e : ℕ → ℝ) : Prop := ∀ᶠ v in atTop, ∀ i ∈ Icc (v-1) v,
    ∀ j ∈ Icc (v-1) v, ∀ n, density M n i j (badLabel M n i j) ≤ e (d v)

def Stage (d : ℕ → ℕ) (y : ℕ → ℝ) : Prop := ∀ᶠ v in atTop, ∀ n, M.N v ≤ n → n < M.N (v+1) → SiteMass M v n (y (d v))

theorem stage_of_close (hl : Monotone M.left) {d : ℕ → ℕ} {y : ℕ → ℝ}
    (hy : ∀ᶠ v in atTop, 0 < y (d v))
    (hk : ∀ᶠ i in atTop, M.k i ∣ M.U i) (hu : ∀ᶠ i in atTop, UnclippedAt M i)
    (hslack : ∀ᶠ v in atTop, (M.U v:ℝ)/M.N (v-1) ≤ demand (y (d v)))
    (hlog : ∀ᶠ v in atTop, ∀ n < M.N (v+1), Real.log (n+1:ℝ) ≤ 2*Real.log (M.N v))
    (hfull : Full M d (demand ∘ y)) (hbad : Sparse M d (demand ∘ y)) : Stage M d y := by
  filter_upwards [hy,eventual_adj hk,eventual_adj hu,hslack,hlog,hfull,hbad,eventually_ge_atTop 1] with v hy hk hu hs hl' hf hb hv n _ hn
  exact siteMass_of_close M hl hv hn hy hk hu hs (hl' _ hn) (fun i hi j hj ↦ hf _ hi _ hj n) (fun i hi j hj ↦ hb _ hi _ hj n)

end Erdos66.Roll.Near12
