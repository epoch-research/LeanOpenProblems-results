import Submission.RollFar11
import Submission.RollFarFamily18

/-! # Pointwise deterministic cover by per-site probability tests

The true target epoch is `v > 0` and the four near slices use epochs `v-1,v`.
All probability estimates may be proved on their own tests, independently of the mask.
-/

namespace Erdos66.Roll.Test16
open Finset Filter ArchWeights
open scoped Topology

variable (M : Model)

abbrev ep (v : ℕ) (b : Bool) := adj (v-1) b

/-- The three deterministic center estimates that do not depend on the mask. -/
structure SliceData (p : Key → ℝ) (v n : ℕ) (ρ δ : ℝ) : Prop where
  raw : ∀ uv : Bool × Bool,
    |M.pairMean p (ep v uv.1) (ep v uv.2) (M.rawPairs n (ep v uv.1) (ep v uv.2)) -
      sliceMass (M.nearCut (v-1)) (M.N v) n uv| ≤
      ρ * sliceMass (M.nearCut (v-1)) (M.N v) n uv + δ*Real.log n
  badMean : ∀ uv : Bool × Bool,
    M.pairMean p (ep v uv.1) (ep v uv.2) (M.badPairs n (ep v uv.1) (ep v uv.2)) ≤ δ*Real.log n
  diag : ∀ uv : Bool × Bool,
    ((M.diagPairs n (ep v uv.1) (ep v uv.2)).card : ℝ) ≤ δ*Real.log n

noncomputable def goodDev (p : Key → ℝ) (on : Key → Bool) (v n : ℕ) (uv : Bool×Bool) : ℝ :=
  let j := ep v uv.1
  let k := ep v uv.2
  let E := M.goodPairs n j k
  |(M.onCount j k E on:ℝ)-M.pairMean p j k E|

noncomputable def badCount (on : Key → Bool) (v n : ℕ) (uv : Bool×Bool) : ℝ :=
  M.onCount (ep v uv.1) (ep v uv.2) (M.badPairs n (ep v uv.1) (ep v uv.2)) on

noncomputable def midCount (on : Key → Bool) (v n : ℕ) (rs : ℕ×ℕ) : ℝ :=
  M.onCount rs.1 rs.2 (M.pairs n rs.1 rs.2 (M.midKeep n v rs.2)) on

noncomputable def coeff (v : ℕ) (ρ ε δ : ℝ) :=
  2*ρ + 16*(ε+δ) + 10*ε + 8*Real.sqrt (2*(M.N (v-1):ℝ)/M.N v) + 6/Real.log (M.N v)

/-- An error test fires exactly when at least one of these four types of events occurs. -/
def Triggers (p : Key → ℝ) (on : Key → Bool) (v n d : ℕ) (F ε : ℝ) : Prop :=
  let g := ε*Real.log (M.N v)
  let x := g/F
  (∃ uv, g ≤ goodDev M p on v n uv) ∨ (∃ uv, x ≤ badCount M on v n uv) ∨
    (∃ rs ∈ M.midFamily v d, x ≤ midCount M on v n rs) ∨
    2*ε*Real.log (n+1:ℝ) ≤ ((M.orientedTiny n on).card:ℝ)

/-- At every individual site, exterior of the four tests gives an absolute count error bound
with coefficient independent of the site, the mask, and the number `F` of possible raw tests. -/
theorem bound (hl : Monotone M.left) {p : Key → ℝ} {on : Key → Bool} {v n d : ℕ} {F ρ ε δ : ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (hv : 0 < v)
    (hn : M.N v ≤ n) (hn' : n < M.N (v+1)) (hloc : M.MidLocal v d) (hF : 4*(d:ℝ)+2 ≤ F)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (S : SliceData M p v n ρ δ)
    (hgood : ∀ uv, goodDev M p on v n uv ≤ ε*Real.log (M.N v))
    (hbad : ∀ uv, badCount M on v n uv ≤ ε*Real.log (M.N v)/F)
    (hmid : ∀ rs ∈ M.midFamily v d, midCount M on v n rs ≤ ε*Real.log (M.N v)/F)
    (htiny : ((M.orientedTiny n on).card:ℝ) ≤ 2*ε*Real.log (n+1:ℝ)) :
    |(AdditiveCombinatorics.sumRep (M.selected on) n:ℝ) - Real.log n| ≤ coeff M v ρ ε δ * Real.log n := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  change M.N (t+1) ≤ n at hn
  have hN4 : 4 ≤ M.N (t+1) := by have := M.four_N_le_N_succ hl t; have := M.N_pos t; omega
  have hN1 : (1:ℝ) ≤ M.N (t+1) := by exact_mod_cast show 1 ≤ M.N (t+1) by omega
  have hN2 : (2:ℝ) ≤ n := by exact_mod_cast show 2 ≤ n by omega
  have hell := Real.log_nonneg hN1
  have hlog : Real.log (M.N (t+1)) ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have hnlog := hell.trans hlog
  have hg0 : 0 ≤ ε*Real.log (M.N (t+1)) := mul_nonneg hε hell
  have hg : ε*Real.log (M.N (t+1)) ≤ ε*Real.log n := mul_le_mul_of_nonneg_left hlog hε
  have hge := hg.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ) hnlog)
  have hde : δ*Real.log n ≤ (ε+δ)*Real.log n := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hε) hnlog
  have hF1 : (1:ℝ) ≤ F := by linarith [Nat.cast_nonneg (α:=ℝ) d]
  have hF0 : (0:ℝ) < F := zero_lt_one.trans_le hF1
  have hx := div_le_self hg0 hF1
  have hnear (uv : Bool×Bool) : M.NearControl on p t n uv ρ ((ε+δ)*Real.log n) ((ε+δ)*Real.log n)
      ((ε+δ)*Real.log n) ((ε+δ)*Real.log n) := by
    refine ⟨(S.raw uv).trans (add_le_add_right hde _),?_,(S.badMean uv).trans hde,?_,(S.diag uv).trans hde⟩
    · rw [M.activeCount_eq_onCount]
      exact (hgood uv).trans hge
    · rw [M.activeCount_eq_onCount]
      exact ((hbad uv).trans hx).trans hge
  have hfar0 := M.orientedFar_le_of_caps hl n (t+1) d (Nat.succ_pos _) hn hn' hloc on htiny
      (div_nonneg hg0 hF0.le) hmid
  have hmidtot : (4*(d:ℝ)+2)*(ε*Real.log (M.N (t+1))/F) ≤ ε*Real.log (M.N (t+1)) := by
    calc
      _ ≤ (F:ℝ)*(ε*Real.log (M.N (t+1))/F) := mul_le_mul_of_nonneg_right hF (div_nonneg hg0 hF0.le)
      _ = _ := by field_simp
  have hlog2 := Real.log_le_log (by positivity : (0:ℝ)<n+1) (show (n:ℝ)+1 ≤ (n:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hlog2
  norm_num only [Nat.cast_ofNat] at hlog2
  have hremote : realCount (M.selected on) (remote (M.nearCut t) n) ≤ (10*ε)*Real.log n := by
    rw [M.remote_eq_twice_small hl on hn]
    change 2*(M.orientedFar n (t+1) on:ℝ) ≤ _
    linarith only [hfar0, hmidtot.trans hg, mul_le_mul_of_nonneg_left hlog2 hε]
  exact M.finiteTarget hl hp0 hp1 hn hn' hρ hnear hremote

/-- Cover in the direction needed by the finite probability union: every actual deviation
strictly exceeding the tolerance is a triggered member of the good/bad/mid/tiny event list. -/
theorem cover (hl : Monotone M.left) {p : Key → ℝ} {on : Key → Bool} {v n d : ℕ} {F ρ ε δ : ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (hv : 0 < v)
    (hn : M.N v ≤ n) (hn' : n < M.N (v+1)) (hloc : M.MidLocal v d) (hF : 4*(d:ℝ)+2 ≤ F)
    (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (S : SliceData M p v n ρ δ)
    (h : coeff M v ρ ε δ * Real.log n < |(AdditiveCombinatorics.sumRep (M.selected on) n:ℝ) - Real.log n|) :
    Triggers M p on v n d F ε := by
  by_contra hnT
  simp only [Triggers,not_or,not_exists,not_le,not_and] at hnT
  obtain ⟨h1,h2,h3,h4⟩ := hnT
  exact h.not_ge (bound M hl hp0 hp1 hv hn hn' hloc hF hρ hε hδ S
    (fun uv => (h1 uv).le) (fun uv => (h2 uv).le) (fun rs hr => (h3 rs hr).le) h4.le)

/-- True-epoch coefficient tends to zero. No clock pullback or finiteness of the horizon
is needed at this step. -/
theorem coeff_tendsto (ρ ε δ : ℕ → ℝ)
    (hρ : Tendsto ρ atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hscale : Tendsto (fun v ↦ (M.N (v-1):ℝ)/M.N v) atTop (𝓝 0)) :
    Tendsto (fun v ↦ coeff M v (ρ v) (ε v) (δ v)) atTop (𝓝 0) := by
  have hN : Tendsto (fun v : ℕ ↦ (M.N v : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp M.tendsto_N
  have hs := (Real.continuous_sqrt.tendsto (2*0)).comp (hscale.const_mul 2)
  simpa [coeff, mul_div_assoc] using (((((hρ.const_mul 2).add ((hε.add hδ).const_mul 16)).add
    (hε.const_mul 10)).add (hs.const_mul 8)).add
    ((tendsto_const_nhds (x := (6:ℝ))).div_atTop (Real.tendsto_log_atTop.comp hN)))

/-- Uniform realization in every sufficiently late epoch, all target sites, and any
finite or infinite mask. -/
theorem eventual_cover (hl : Monotone M.left) {p : Key → ℝ} (d : ℕ → ℕ) (F ρ ε δ : ℕ → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (hloc : ∀ᶠ v in atTop, M.MidLocal v (d v))
    (hF : ∀ᶠ v in atTop, 4*(d v:ℝ)+2 ≤ F v) (hρ : ∀ᶠ v in atTop, 0 ≤ ρ v)
    (hε : ∀ᶠ v in atTop, 0 ≤ ε v) (hδ : ∀ᶠ v in atTop, 0 ≤ δ v)
    (hdata : ∀ᶠ v in atTop, ∀ n ∈ Ico (M.N v) (M.N (v+1)), SliceData M p v n (ρ v) (δ v)) :
    ∀ᶠ v in atTop, ∀ n ∈ Ico (M.N v) (M.N (v+1)), ∀ on : Key → Bool,
      coeff M v (ρ v) (ε v) (δ v) * Real.log n <
        |(AdditiveCombinatorics.sumRep (M.selected on) n:ℝ) - Real.log n| →
      Triggers M p on v n (d v) (F v) (ε v) := by
  filter_upwards [eventually_gt_atTop 0,hloc,hF,hρ,hε,hδ,hdata] with v hv hlv hFv hρv hεv hδv hdata'
  intro n hn on h
  exact cover M hl hp0 hp1 hv (mem_Ico.1 hn).1 (mem_Ico.1 hn).2 hlv hFv hρv hεv hδv (hdata' n hn) h

end Erdos66.Roll.Test16
