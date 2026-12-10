import Submission.VerticalWindows11
import Submission.WindowSignal1

/-! # The on-gate strip on the actual finite-source windows

This step, unlike ruler construction, needs no growth collar. We take fixed radii
`2^n`, both clocks with lower rate `2*ρ`, and clip only the exact intercept slab.
The utility geometry imposes the separate clipping requirement `#lost ≤ ρ*R`:
without this extra test, an arbitrary callback parameter `d` need not imply it.
The two-clock part for a retained name is pointwise true, even on early stages.
-/
namespace Erdos101.ClockStage11
open Filter Set MeasureTheory Ordinary29 VerticalWindows11 TrueClocks11OrdinaryUse
open TrueClocks11 ClockBridge11 ClockBridge11Ordinary WindowClip25
open E101WindowSignal1 (Windows)
open scoped Topology
noncomputable section

variable {Ω Γ : Type*} [MeasurableSpace Ω]

abbrev R (n : ℕ) : ℝ := (2 : ℝ)^n

theorem radius_pos (n : ℕ) : 0 < R n := pow_pos (by norm_num) n

theorem radius_large : Tendsto R atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

abbrev lost (D : Layout Ω) (a ρ : ℝ) := badNames D 2 a 0 (2*ρ)

def geom (D : Layout Ω) (a ρ : ℝ) (n : ℕ) : Set Ω :=
  {x | ((lost D a ρ n x).card : ℝ) ≤ ρ * R n}

theorem measurable_geom (D : Layout Ω) (a ρ : ℝ) (n : ℕ) : MeasurableSet (geom D a ρ n) :=
  measurableSet_le ((measurable_of_countable (fun s : Finset ℕ => (s.card:ℝ))).comp
    (measurable_badNames _ _ _ _ _ _)) measurable_const

def windows (D : Layout Ω) (a ρ : ℝ) : Windows D R :=
  Windows.ofDiscard D R (lost D a ρ) (measurable_badNames _ _ _ _ _) _ (measurable_geom D a ρ)

@[simp] theorem mem_lost {D : Layout Ω} {x : Ω} {i n : ℕ} {a ρ : ℝ} :
    i ∈ lost D a ρ n x ↔ i ∈ D.slab x (R n) ∧ tail D 2 a (2*ρ) n x i := by
  simp only [lost,badNames,add_zero,one_mul,mem_masked,Layout.mem_slab,and_assoc,R]

@[simp] theorem bad_eq (D : Layout Ω) (x : Ω) (a ρ : ℝ) (n : ℕ) :
    (windows D a ρ).bad n x = lost D a ρ n x := by
  rw [windows, Windows.bad_ofDiscard]
  exact Finset.inter_eq_right.mpr (fun _ hi => (mem_lost.mp hi).1)

/-- No exceptional null set is allowed when building a finite callback on a Borel subtype. -/
theorem good_at {D : Layout Ω} {x : Ω} {i n : ℕ} {a ρ : ℝ}
    (hi : i ∈ (windows D a ρ).keep n x) :
    Good ((roster D).hit x i) ((roster D).time x) a (R n) (2*ρ*R n) := by
  change i ∈ D.slab x (R n) \ lost D a ρ n x at hi
  obtain ⟨hk,hb⟩ := Finset.mem_sdiff.mp hi
  by_contra h
  exact hb (mem_lost.mpr ⟨hk,n,le_rfl,(D.mem_slab.mp hk).1,h⟩)

variable [StandardBorelSpace Ω] [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω]
    {v : Γ →+ Plane} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Active G geometry and the ambient roster in the SAME gate, including both cap
and arbitrary budget. `geometry` and `names` on the finite-row consumer are defeq
`O.geometry` and `Finset.map (Function.Embedding.subtype _)` here, respectively. -/
theorem on_gate (O : OrdinaryModel v μ) (a ρ : ℝ) (C n : ℕ) (d : ℝ)
    (y : (windows O.layout a ρ).gate C n d) :
    ∃ W : Strip (O.geometry y.val) (R n) a C ρ,
      (windows O.layout a ρ).keep n y.val = W.keep.map (Function.Embedding.subtype _) := by
  let x := y.val
  let D := O.layout
  let K := liveNames D x (D.slab x (R n))
  let B := liveNames D x (lost D a ρ n x)
  have hT : ∀ i : D.line x, i ∈ K ↔ |D.b x i| ≤ R n := fun i => by
    rw [mem_liveNames,D.mem_slab]; exact and_iff_right i.prop
  have hk : (K \ B).map (Function.Embedding.subtype _) = (windows D a ρ).keep n x :=
    map_live_keep D x (R n) (lost D a ρ n x)
  have hsub : K \ B ⊆ K := Finset.sdiff_subset
  have hsize : (K.card : ℝ) ≤ C * R n :=
    le_trans (by exact_mod_cast card_liveNames_le D x (D.slab x (R n))) y.property.2.1
  have hlost : (B.card : ℝ) ≤ ρ * R n :=
    le_trans (by exact_mod_cast card_liveNames_le D x (lost D a ρ n x)) y.property.1
  refine ⟨⟨K,K \ B,fun i => (hT i).symm,hsub, (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hsize,?_,?_⟩,hk.symm⟩
  · rw [Finset.sdiff_sdiff_self_left]
    exact (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans hlost
  · intro i hi
    have hi' : i.val ∈ (windows D a ρ).keep n x := hk ▸ Finset.mem_map.mpr ⟨i,hi,rfl⟩
    exact windows_of_counts (counts_of_good (good_geometry O x i (good_at hi')))

/-- All four separate f854 prerequisites on one and the same explicitly Borel `windows`.
The derivative obstruction/certificate is NOT turned into a measurable choice. -/
theorem ready (O : OrdinaryModel v μ) (U : ℤ →+ Γ) (hU : Vertical v U) {a c ρ : ℝ}
    (hRate : ∀ᵐ x ∂μ, RateData O.layout c x) (hc : 0 < c) (ha : 0 < a)
    (hρ : 0 < ρ) (hgain : 2*ρ < c*a) :
    let V := windows O.layout a ρ
    (∀ᵐ x ∂μ, ∃ b : ℝ, ∀ᶠ n in atTop, ((O.layout.slab x (R n)).card : ℝ) / R n ≤ b) ∧
    (∀ᵐ x ∂μ, Tendsto (fun n => ((V.bad n x).card : ℝ) / R n) atTop (𝓝 0)) ∧
    (∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ V.geometry n) ∧
    (∀ i, ∀ᵐ x ∂μ, i ∈ O.layout.line x → ∀ᶠ n in atTop, i ∈ V.keep n x) := by
  have h := ae_windows O U hU (q:=2) (β:=0) hRate hc ha hgain (by norm_num) (by norm_num)
  refine ⟨h.mono ?_,h.mono ?_,h.mono ?_,fun i => h.mono ?_⟩
  · intro x hx
    obtain ⟨_,_,C,_,hcap,_⟩ := hx
    exact ⟨C,hcap.mono fun n hn => (div_le_iff₀ (radius_pos n)).mpr hn⟩
  · intro x hx
    simpa only [bad_eq] using hx.1
  · intro x hx
    exact (hx.1.eventually_lt_const hρ).mono fun n hn => ((div_lt_iff₀ (radius_pos n)).mp hn).le
  · intro x hx hi
    filter_upwards [radius_large.eventually_ge_atTop |O.layout.b x i|,hx.2.1 i] with n hn hgood
    exact Finset.mem_sdiff.mpr ⟨O.layout.mem_slab.mpr ⟨hi,hn⟩,hgood⟩

/-- Constants selected before sampling. Using `abs M` matches the literal consumer
and avoids any use of nonempty fibers when choosing a scale. -/
theorem constants (M c : ℝ) (hc : 0 < c) :
    ∃ a ρ : ℝ, 0 < a ∧ 0 < ρ ∧ 4*a*(2*|M|) ≤ 1 ∧ 2*ρ < c*a := by
  let a := 1/(8*(|M|+1))
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a,c*a/4,ha,by positivity,?_,by linarith only [mul_pos hc ha]⟩
  calc 4*a*(2*|M|) = (8*|M|)/(8*(|M|+1)) := by dsimp [a]; ring
       _ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)

end
end Erdos101.ClockStage11
