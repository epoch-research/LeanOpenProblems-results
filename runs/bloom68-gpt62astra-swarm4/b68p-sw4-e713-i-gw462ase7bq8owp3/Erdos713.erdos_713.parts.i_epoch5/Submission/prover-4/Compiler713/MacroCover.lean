import Submission.Compiler713.MacroCounting
import Submission.Compiler713.MacroScale
import Submission.Compiler713.PinnedPaths

/-! # Fresh buses at macroscopic codegree, outside a small vertex cover -/
open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Macro
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Compiler713.Pinned
private def pathKey (z : Quad V) : V × (V × V) := (z.h,z.r,z.s)

private theorem many_bad (u K b : ℕ) (h p r s : V) (hp : h ≠ p) (rs : r ≠ s)
    (hr : r ∈ common G h p) (hs : s ∈ common G h p) (fail : ¬OpenKernel G u K h p r s)
    (large : b+K+4 ≤ G.degree r) : b ≤
      ((badPaths G (u+K+4)).filter (fun z => pathKey z = (h,r,s))).card := by
  classical
  have sq : PinnedSquare G h p r s := ⟨hp,rs,((Macro.mem_common G).mp hr).1,
    ((Macro.mem_common G).mp hr).2,((Macro.mem_common G).mp hs).1,((Macro.mem_common G).mp hs).2⟩
  have hc := le_badHelpers_of_not_open G sq (le_refl (u+K+4)) fail
  have hb : b ≤ (badHelpers G (u+K+4) r h s).card := (show b ≤ G.degree r-(K+4) by omega).trans hc
  apply hb.trans
  apply card_le_card_of_injOn (fun w => (⟨w,r,h,s⟩ : Quad V))
  · intro w hw
    exact mem_filter.mpr ⟨(mem_badPaths G).mpr ((mem_badHelpers G).mp hw),rfl⟩
  · intro i _ j _ he
    exact congrArg Quad.w he

/-- Explicit bound for *any oriented matching* of bad terminal pairs. -/
theorem matching_le (u K m b R Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (M : Finset (V × V)) (sep : Pin.Separated M)
    (hM : ∀ z ∈ M, z.1 ≠ z.2 ∧ m ≤ codeg G z.1 z.2 ∧ ¬Robust G u K z.1 z.2) :
    b*M.card*(m-K)*(m-K-1) ≤ b*Fintype.card V*(b+K+4)*Δ +
      (4*(u+K+4)*R*(Fintype.card V)^2+2*Δ*Pinned.tail G R) := by
  exact (matching_count G u K m (b+K+4) b Δ hΔ (badPaths G (u+K+4)) pathKey
    (many_bad G u K b) M sep hM).trans (Nat.add_le_add_left (Pbad_le G (u+K+4) R Δ hΔ) _)

/-- All nonrobust, macroscopic pairs are incident to this `Z`. -/
theorem cover_le (u K m b R Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∃ Z : Finset V, b*Z.card*(m-K)*(m-K-1) ≤ 2*(b*Fintype.card V*(b+K+4)*Δ +
        (4*(u+K+4)*R*(Fintype.card V)^2+2*Δ*Pinned.tail G R)) ∧
      ∀ h p, h ∉ Z → p ∉ Z → h ≠ p → m ≤ codeg G h p → Robust G u K h p := by
  obtain ⟨Z,hZ,rob⟩ := cover_count G u K m (b+K+4) b Δ hΔ (badPaths G (u+K+4)) pathKey (many_bad G u K b)
  exact ⟨Z,hZ.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Pbad_le G (u+K+4) R Δ hΔ) _)),rob⟩

/-- Uniform version: the requested tail coefficient is independent of the
cutoff `R`. Once that cutoff is fixed the required order is uniform over G. -/
theorem small_cover_of_tail (u K : ℕ) (γ ε D : ℝ) (hg : 0 < γ) (he : 0 < ε) (hD : 0 < D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ R : ℕ, ∃ N : ℕ,
      ∀ {W : Type*} [Fintype W] (J : SimpleGraph W) [DecidableRel J.Adj],
        N ≤ Fintype.card W → (∀ v, (J.degree v : ℝ) ≤ D*Real.sqrt (Fintype.card W)) →
        (Pinned.tail J R : ℝ) ≤ δ*(Fintype.card W:ℝ)^2 →
        ∃ Z : Finset W, (Z.card:ℝ) ≤ ε*Fintype.card W ∧
          ∀ h p, h ∉ Z → p ∉ Z → h ≠ p → γ*Real.sqrt (Fintype.card W) ≤ codeg J h p → Robust J u K h p := by
  obtain ⟨δ,hd,choose⟩ := cover_scales u K γ ε D hg he hD
  refine ⟨δ,hd,fun R => ?_⟩
  obtain ⟨N,hN⟩ := choose R
  refine ⟨N,?_⟩
  intro W _ J _ hn hJ ht
  let n := Fintype.card W
  let x := Real.sqrt n
  let m := ⌈γ*x⌉₊
  let Δ := ⌊D*x⌋₊
  obtain ⟨b,hb⟩ := hN n hn
  have hΔ (v : W) : J.degree v ≤ Δ := Nat.le_floor (hJ v)
  obtain ⟨Z,zB,rob⟩ := cover_le J u K m b R Δ hΔ
  have hΔ' : (Δ:ℝ) ≤ D*x := Nat.floor_le (mul_nonneg hD.le (Real.sqrt_nonneg _))
  exact ⟨Z,hb Δ (Pinned.tail J R) Z.card hΔ' ht zB,
    fun h p hh hp hd hg => rob h p hh hp hd (Nat.ceil_le.mpr hg)⟩

end
end Compiler713.Macro
