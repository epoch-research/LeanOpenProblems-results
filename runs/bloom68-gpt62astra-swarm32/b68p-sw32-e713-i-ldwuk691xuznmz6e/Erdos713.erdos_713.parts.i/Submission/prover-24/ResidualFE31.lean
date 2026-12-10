import Submission.PoolRoom
import Submission.PoolSupport31
import Submission.BicliqueFE12
import Submission.BundleCap
import Submission.MacroDirect

/-! # Scarcity of residual wedges for the one-sided port compiler

If many wedges have five common neighbors outside the anchor's macro list, we obtain
roomy pools and many supported root pairs. A conflict-free supported seed lifts to a
copy of the forbidden graph. The support density is fixed before choosing the macro
threshold; the eventual order may depend on both choices. -/

open Filter SimpleGraph Finset
open scoped Classical

namespace Erdos713.Residual31

open Reservoir ReservoirLift

lemma residualWedges_eq_mass {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : V → Finset V) :
    #(BundleCap.residualWedges G T 4) = richMass (fun a ↦ G.neighborFinset a) (Rich G T) := by
  classical
  have hInt (x z : V) : BundleCap.roots G x z = G.neighborFinset x ∩ G.neighborFinset z := by
    ext; simp
  have hn (a : V) : G.neighborFinset a = univ.filter (G.Adj a) := by ext; simp
  simp only [BundleCap.residualWedges, richMass, Rich, commonList, Finset.card_filter,
    Fintype.sum_prod_type, hInt, hn, Finset.sum_filter]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun x _ ↦ ?_
  by_cases hx : G.Adj a x
  · simp only [hx, if_true]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases hz : G.Adj a z
    · simp [hz, hz.symm, hx.symm, Nat.lt_iff_add_one_le]
    · have hza : ¬ G.Adj z a := fun h ↦ hz h.symm
      simp [hz,hza]
  · have hxa : ¬G.Adj x a := fun h ↦ hx h.symm
    simp [hx,hxa]

/-- A uniform first-moment tail bound at a fixed coarse cutoff is enough. `coarse`
may depend on the forbidden graph and on the fixed degree cap. -/
theorem eventually_residual {V P L : Type*} [Fintype V] [Fintype P] [Fintype L] [Nonempty L]
    {m : ℕ} (F : SimpleGraph V) (inc : P → L → Prop) (slot : P → L → Fin m)
    (slots : SlotsInjective inc slot) (hbip : F.IsBipartite)
    (liftF : F ⊑ ReservoirLift.graph inc slot) {h : ℕ} (hh : 1 ≤ h)
    {K : ℝ} (hK : 0 < K)
    (coarse : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)),
      F.Free G → (∀ a, (G.degree a : ℝ) ≤ K * Real.sqrt n) →
      (QuotTail.tailMass G.Adj h : ℝ) ≤ ρ * (n : ℝ)^2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)),
      F.Free G → (∀ a, (G.degree a : ℝ) ≤ K * Real.sqrt n) →
      ∃ T : Fin n → Finset (Fin n), (∀ a, a ∈ T a) ∧ (∀ a z, z ∈ T a → a ∈ T z) ∧
        (∀ a, #(T a) ≤ b) ∧ (#(BundleCap.residualWedges G T 4) : ℝ) ≤ ε * (n : ℝ)^2 := by
  classical
  let B := baseSize P L m
  let p := m+(m+1)*graphSize P L m
  obtain ⟨ν,hν,η₁,hη₁,pools⟩ := eventual_roomed_pools p B m hK hε
  have hh₀ : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  let δ : ℝ := ν^2/(2*(h:ℝ))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨η₂,hη₂,seed⟩ := Biclique12.eventual_seed inc (p*5) hK.le hδ
  let η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨b,hb⟩ := MacroDirect.eventually_bounded_lists (K:=K) F hbip hη
  refine ⟨b, ?_⟩
  filter_upwards [pools η hη (min_le_left ..), seed η hη.le (min_le_right ..), hb,
    eventually_poolSupport_dense K hν, coarse (ν^2/4) (by positivity)] with n hp hs hb hden hc G hf hd
  let T := MacroDirect.list G ⌈η*Real.sqrt n⌉₊
  refine ⟨T, (fun a ↦ MacroDirect.self_mem_list ..), (fun a z ↦ MacroDirect.list_symm G _ a z), hb G hf hd, ?_⟩
  by_contra! hr
  rw [residualWedges_eq_mass] at hr
  have hmac (a w : Fin n) (hw : w ∉ T a) : #(G.neighborFinset a ∩ G.neighborFinset w) ≤ ⌈η * Real.sqrt n⌉₊ := by
    have hh₁ := (MacroDirect.small_off_list G hw).le
    have hh₂ : MacroDirect.mult G a w ≤ ⌈η * Real.sqrt n⌉₊ := by exact_mod_cast hh₁.trans (Nat.le_ceil _)
    convert hh₂ using 1
    simp only [MacroDirect.mult]
    congr 1; ext; simp
  obtain ⟨S,hS⟩ := hp G T hd hmac hr.le
  let u := p*5*⌈η*Real.sqrt n⌉₊
  let U := S.prune (B+m*u)
  have hU (a : Fin n) : U a ⊆ G.neighborFinset a := (S.prune_sub _ a).trans (S.usub a)
  have hmass : ν * (n : ℝ) * Real.sqrt n ≤ ∑ a, (#(U a) : ℝ) := by simpa [U,u] using hS
  have htail := hc G hf hd
  have htail' : (QuotTail.tailMass G.Adj h : ℝ) ≤ ν^2*(n:ℝ)^2/4 := by linarith only [htail]
  have hR := hden G U h hh hU hd hmass htail'
  rw [poolSupport_card_eq_column_mass] at hR
  obtain ⟨s,hu⟩ := hs G U (ReservoirLift.mask S.D S.W) hU hd (fun _ _ hx ↦ S.load' (S.prune_sub _) hx) hR
  exact hf <| liftF.trans <| S.contains_of_seed (S.prune_sub _) s slots (fun i ↦ S.prune_room (hu i)) le_rfl

end Erdos713.Residual31
