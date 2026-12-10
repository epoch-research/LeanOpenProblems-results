import Submission.RollLayout9
import Submission.Control
import Submission.Signed3
import Submission.ModelSigns15

/-! Supply of rolling models with a single coherent choice of all local prime
recipes, signed slopes, hues, quantitative estimates, and the two slow clocks. -/

namespace Erdos66.Roll
open Filter Finset
open SignFamily Erdos66Template
open E66Aux20.Rolling (step)

/-- A rolling model with its witnessing schedule and its fixed, coherent signs. -/
structure World9 (C : ℕ) (pmin : ℕ → ℕ) where
  G : Grid9
  M : Model
  tab : ℕ → ℕ → Bool
  layout : Layout9 G M
  layers : StageLayers G.round tab
  fact : ∀ c, Signed3.LocalFact M c (G.capacity c) (G.hueDepth c) C (pmin (G.round c)) (tab c)
  room : ∀ᶠ t in atTop, 64+8*G.width t ≤ G.round t

/-- Only a countable list of local field instances is needed: fixed label capacities
and word powers by creation round, then all sufficiently large prime fields. -/
def hueSupply9 (C : ℕ) : Prop := ∀ j : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → p%4 = 1 →
  Factor3.hueOK p (2^(j+1)) (2^(j+j/2+2)) C (signSlope (2^(j+1)))

namespace World9
variable {C : ℕ} {pmin : ℕ → ℕ} (w : World9 C pmin)

def sat (P : Test) : Prop := w.M.meets w.G.width w.G.round P

theorem sat_mono {P Q : Test} (hpq : ∀ d j x, P d j x → Q d j x) (h : w.sat P) : w.sat Q :=
  w.M.meets_mono h hpq

theorem rates : Schedule20.Rates w.M := w.layout.rates

theorem k_eq (t : ℕ) : w.M.k t = 2^(w.G.round t) := congrFun w.layout.k_eq _

theorem sign_eq (c i : ℕ) (hi : i < 2^(w.G.round c+1)) : w.M.slopeSign c i = rsign (w.tab c i) :=
  (w.fact c).symbol i hi

theorem active_round {t c : ℕ} (hc : c ∈ w.M.wall t) : w.G.round t ≤ w.G.round c + 1 := by
  obtain ⟨hct,_⟩ := mem_Ico.mp hc
  rw [w.layout.left_eq] at hct
  change t-w.G.width t ≤ c at hct
  apply w.G.local_round
  change t ≤ c + (6*w.G.width t+10); omega

theorem layer_width : ∀ᶠ t in atTop, 64+8*(t-w.M.left t) ≤ w.G.round t := by
  filter_upwards [w.room,w.layout.eq_width] with t ht heq
  change t-w.M.left t = w.G.width t at heq
  simpa only [heq] using ht

/-- All capacity and sign conditions in a shared wall are automatic, even across
the join between two consecutive rounds. -/
theorem layer_error : ∀ᶠ t in atTop, ∀ (s h : ℕ) (F : Finset ℕ) (phase : ℕ → ℝ),
    F ⊆ w.M.wall t ∩ w.M.wall s → (∀ c ∈ F, |phase c| ≤ 1) →
    let E := natLayer (w.M.k t) (w.M.k s) h
    let q := max (w.M.k t) (w.M.k s)
    |(∑ e ∈ E, ∏ c ∈ F, (1 + (w.M.slopeSign c e.1 * w.M.slopeSign c e.2 : ℤ) * phase c))
      - E.card| ≤ (q:ℝ)^(7/8:ℝ)/3 := by
  filter_upwards [w.layer_width] with t ht
  intro s h F phase hF hphase
  exact w.M.slopeLayer_error w.layers w.k_eq w.sign_eq t s h F phase
    (fun _ hc => (mem_inter.mp (hF hc)).1)
    (fun c hc => max_le (w.active_round (mem_inter.mp (hF hc)).1)
      (w.active_round (mem_inter.mp (hF hc)).2)) hphase ht

end World9

/-- The local hue input can be entirely independent of the numerical test. In
particular the very long round lengths incurred by prime thresholds do not
introduce an additional error into the sign tables. -/
theorem exists_schedule9 (C : ℕ) (pmin : ℕ → ℕ) (hhue : hueSupply9 C)
    (P : Test) (hp : P.admissible) : ∃ w : World9 C pmin, w.sat P := by
  let cap : ℕ → ℕ := fun j => 2^(j+1)
  let H : ℕ → ℕ := fun j => 2^(j+j/2+2)
  let Sign : Grid9 → (ℕ → ℕ → Bool) → Prop := fun G tab => StageLayers G.round tab
  let Loc : Grid9 → Model → (ℕ → ℕ → Bool) → Prop := fun G M tab =>
    ∀ c, Signed3.LocalFact M c (G.capacity c) (G.hueDepth c) C (pmin (G.round c)) (tab c)
  have hs (G : Grid9) (_ : ∀ᶠ t in atTop, 64+8*G.width t ≤ G.round t) : ∃ tab, Sign G tab :=
    exists_stage_table G.round G.round_mono
  have hm (W : Width9) : ∃ D : ℕ → ℕ, ∀ C' : ℕ → ℕ, (∀ j, D j ≤ C' j) →
      ∀ tab : ℕ → ℕ → Bool, ∃ M : Model, Layout9 ⟨W,C'⟩ M ∧ Loc ⟨W,C'⟩ M tab := by
    let θ : ℕ → ℝ := fun j => step (W.d j)
    have hθ (j : ℕ) : 0 < θ j := by
      have h1 : 1 < (W.d j : ℝ) := Nat.one_lt_cast.mpr (W.two_le j)
      exact div_pos (Real.log_pos h1) (by positivity)
    obtain ⟨D,hD⟩ := Signed3.exists_model_cost cap H cap θ C pmin
      (fun _ => pow_pos (by decide) _) hθ hhue
    refine ⟨D,?_⟩
    intro C' hDC tab
    let G : Grid9 := ⟨W,C'⟩
    let seed := C' 0 + 2
    have cost_le (t : ℕ) : D (G.round t) ≤ seed+t :=
      (hDC _).trans (G.cost_le_prefix _ (by dsimp [G,seed]; omega))
    obtain ⟨M,hM⟩ := hD seed (by dsimp [seed]; omega) G.round G.left G.k tab
      (fun t => Nat.sub_le t _) G.k_pos cost_le
    exact ⟨M,⟨hM.seed_eq ▸ (show 1 < seed by dsimp [seed]; omega),hM.left_eq,hM.k_eq,
      hM.buf_eq,hM.log_step⟩,hM.fact⟩
  obtain ⟨G,M,tab,hL,_,hS,hF,hroom,hgood⟩ := exists_layout9 P hp Sign hs Loc hm
  refine ⟨⟨G,M,tab,hL,hS,hF,hroom⟩,?_⟩
  change M.meets G.width G.round P
  filter_upwards [hgood] with t ht
  intro d hd j hj x hx
  apply ht d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2 j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 x
  simpa only [Grid9.radius, Grid9.width, Nat.sub_sub] using hx

end Erdos66.Roll
