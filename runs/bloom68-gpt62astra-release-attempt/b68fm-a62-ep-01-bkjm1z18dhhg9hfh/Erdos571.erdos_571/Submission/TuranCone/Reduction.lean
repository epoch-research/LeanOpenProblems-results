import Submission.TuranCone.Rooted
import Submission.TuranPartial.Erdos571

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A sufficient reduction to rooted-power upper bounds in `1 < ρ ≤ 2`.
Ordinary realizability of a number alone is *not* assumed to supply a
rooted-power seed. -/
namespace TuranCone
open Finset SimpleGraph Filter Asymptotics TuranLower

/-- The single-graph conclusion, with the rational exponent cast to `ℝ`. -/
def Realizes (α : ℚ) : Prop := ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
  IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n:ℝ)^(α:ℝ))

lemma realizes_of_theta {V : Type*} [Fintype V] {G : SimpleGraph V} (hb : G.IsBipartite) {α : ℚ}
    (ht : IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n:ℝ)^(α:ℝ))) : Realizes α := by
  let e := G.overFinIso rfl
  exact ⟨_, _, (colorable_congr e).mp hb, by simpa only [← extremalNumber_congr_right e] using ht⟩

/-- A fixed independent-root pattern of density `ρ`; all large disjoint
powers are preconnected and have the specified ordinary upper bound. -/
def RootedSeed (ρ : ℚ) : Prop := ∃ (r a b : ℕ), 0 < a ∧ (b:ℚ) = ρ*a ∧
  ∃ (T : Pattern r a b) (c : BaseVert r a → Bool), ∀ᶠ h in atTop, PowerInput T c (ρ:ℝ) h

/-- Realization at *every* integer translate of the reciprocal defect of a seed. -/
theorem realizes_shift {ρ : ℚ} (hρ : 1 ≤ ρ) (hs : RootedSeed ρ) (j : ℕ) : Realizes (2-1/(ρ+j)) := by
  obtain ⟨r,a,b,ha,he,T,c,hb⟩ := hs
  have ht := shifted_power_theta T c ha (show 1 ≤ (ρ:ℝ) by exact_mod_cast hρ)
    (by exact_mod_cast he) hb j
  obtain ⟨h, hbase, _, hfull⟩ := (hb.and ht).exists
  apply realizes_of_theta ((tower_proper hbase.1 j).bipartite _)
  simpa only [Rat.cast_sub, Rat.cast_ofNat, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using hfull

/-- The interval is open at `1` and closed at `2`: integers `ρ > 1` use
the seed at `2`. -/
theorem reciprocal_strip {ρ : ℚ} (hρ : 1 < ρ) : ∃ (τ : ℚ) (j : ℕ), 1 < τ ∧ τ ≤ 2 ∧ ρ = τ+j := by
  by_cases h : ρ ≤ 2
  · exact ⟨ρ, 0, hρ, h, by simp⟩
  let j := ⌈ρ-2⌉₊
  have hlo : ρ-2 ≤ (j:ℚ) := Nat.le_ceil _
  have hhi : (j:ℚ) < (ρ-2)+1 := Nat.ceil_lt_add_one (by linarith)
  exact ⟨ρ-j,j,by linarith,by linarith,by ring⟩

/-- Conditional reduction, **not** a claim that all the base seeds exist. -/
theorem reduce_reciprocal_defect (base : ∀ τ : ℚ, 1 < τ → τ ≤ 2 → RootedSeed τ)
    {ρ : ℚ} (hρ : 1 < ρ) : Realizes (2-1/ρ) := by
  obtain ⟨τ,j,h₁,h₂,rfl⟩ := reciprocal_strip hρ
  exact realizes_shift h₁.le (base τ h₁ h₂) j

/-- Handle the linear endpoint separately. Use a single large fixed star;
its upper and lower bounds come from the dependency, not an endpoint limit. -/
theorem realizes_one : Realizes 1 := by
  obtain ⟨h,n₀,C,hC,hl⟩ := ordinary_power_lower (r := 1) (a := 1) (b := 1) (by decide) (by decide) (by decide)
  let H := TuranPartial.biclique 1 h
  apply realizes_of_theta (G := H) (by simpa [H] using (CompleteBipartiteGraph.bicoloring (Fin 1) (Fin h)).colorable)
  constructor
  · simpa [H, show (2:ℝ)-1 = 1 by norm_num] using TuranPartial.kst_isBigO (s := 1) le_rfl h
  · refine isBigO_iff''.mpr ⟨C,hC,eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩⟩
    have lo := hl (TuranPartial.rootedStar 1) h le_rfl n hn
    rw [extremalNumber_congr_right (TuranPartial.starPowerIso 1 h)] at lo
    simpa [H, Real.norm_eq_abs, show (2:ℝ)-1 = 1 by norm_num] using lo

/-- The full `[1,2)` conclusion follows from the stated strip of **rooted**
upper-bound seeds. No hypothesis is needed at the linear endpoint. -/
theorem erdos571_of_strip (base : ∀ τ : ℚ, 1 < τ → τ ≤ 2 → RootedSeed τ)
    (α : ℚ) (hl : 1 ≤ α) (hu : α < 2) : Realizes α := by
  rcases hl.eq_or_lt with rfl | hs
  · exact realizes_one
  have hd : 0 < 2-α := sub_pos.mpr hu
  have hr : 1 < 1/(2-α) := (lt_div_iff₀ hd).mpr (by linarith)
  have := reduce_reciprocal_defect base hr
  rwa [one_div_one_div, sub_sub_cancel] at this

end TuranCone
