import Submission.Lower.FiniteField.Graph
import Submission.Lower.Generic

/-!
# Uniform exclusion of rooted powers

An injective copy of a clean power produces distinct points of one rooted
fiber. Connectedness gives a single orientation on the entire power. Applying
the proved generic theorem to both colorings supplies one nonzero polynomial
whose nonvanishing excludes every sufficiently large clean power.
-/

noncomputable section

namespace Submission.Lower.FiniteField

open Erdos571.Rooted MvPolynomial
open Submission.Lower.Generic
open Submission.Lower.Geometry Submission.Lower.Geometry.Presentation

variable (F : Graph) (color : F.Bicoloring)

/-- A part-preserving copy of `F^t` supplies `t` distinct points of one fiber. -/
theorem power_le_fiber_bound {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (hn : Nonempty F.Nonroot) {t : ℕ} (coeff : Coeff F → K)
    (f : (F.power t).toSimpleGraph.Copy (graph F coeff))
    (hside : ∀ v, (f v).1 = (F.powerColoring t color).side v)
    {h : MvPolynomial (Coeff F) (ZMod 2)}
    (hh : (fixedPresentation F color).Exceptional h) (hc : aeval coeff h ≠ 0) :
    t ≤ (fixedPresentation F color).finiteBound := by
  classical
  let root : RootCoord F → K := fun r => (f (.inl r.1)).2 r.2
  let x : Fin t → NonrootCoord F → K := fun i n => (f (.inr (i, n.1))).2 n.2
  have hv (i : Fin t) (v : F.Vertex) :
      hostVertex F color root (x i) v = f (F.copyVertex t i v) := by
    apply Prod.ext
    · change color.side v = _
      have hs := (hside (F.copyVertex t i v)).symm
      change color.side (F.forgetCopy t (F.copyVertex t i v)) = _ at hs
      rwa [F.forget_copy] at hs
    · cases v <;> rfl
  have hx (i : Fin t) : x i ∈ (fixedPresentation F color).fiber (Sum.elim coeff root) := by
    apply (mem_fixed_fiber F color coeff root (x i)).mpr
    constructor
    · intro j e
      have hadj := f.toHom.map_rel ((F.copyHom t i).map_rel (endpoint_adj F color e))
      have he := equations_of_adj F
        (u := hostVertex F color root (x i) (endpoint F color e false))
        (v := hostVertex F color root (x i) (endpoint F color e true))
        (side_endpoint F color e false) (side_endpoint F color e true)
        (by
          rw [hv, hv]
          exact hadj) j
      convert he using 1
      congr 1
      funext ⟨s, k⟩
      cases s <;> rfl
    · intro v w he
      rw [hv, hv] at he
      exact F.copyVertex_injective t i (f.injective he)
  have hi : Function.Injective x := by
    intro i j hij
    obtain ⟨n⟩ := hn
    have hsecond : (f (.inr (i, n))).2 = (f (.inr (j, n))).2 := by
      funext k
      exact congrFun hij (n, k)
    have hfirst : (f (.inr (i, n))).1 = (f (.inr (j, n))).1 := by
      rw [hside, hside]
      rfl
    have he := f.injective (Prod.ext hfirst hsecond)
    exact congrArg Prod.fst (Sum.inr.inj he)
  have hb := hh.fiber coeff hc root
  have hsub : Set.range x ⊆ (fixedPresentation F color).fiber (Sum.elim coeff root) := by
    rintro _ ⟨i, rfl⟩
    exact hx i
  have hcard := Set.ncard_le_ncard hsub hb.1
  rw [Set.ncard_range_of_injective hi] at hcard
  have ht : t ≤ ((fixedPresentation F color).fiber (Sum.elim coeff root)).ncard := by
    simpa using hcard
  exact ht.trans hb.2

include color in
/-- A single nonzero coefficient polynomial excludes every power from a fixed
threshold onwards, over every characteristic-two extension field. Both global
orientations are covered, with no assumptions left on generic fibers. -/
theorem exists_power_free_certificate (hbal : F.Balanced) (hadm : F.Admissible) :
    ∃ t : ℕ, 0 < t ∧ ∃ h : MvPolynomial (Coeff F) (ZMod 2), h ≠ 0 ∧
      ∀ (K : Type*) [Field K] [Algebra (ZMod 2) K] (coeff : Coeff F → K),
        aeval coeff h ≠ 0 → ∀ s : ℕ, t ≤ s →
          (F.power s).toSimpleGraph.Free (graph F coeff) := by
  obtain ⟨h₀, hh₀⟩ := exists_exceptional F color hbal
  obtain ⟨h₁, hh₁⟩ := exists_exceptional F (flip F color) hbal
  let U := max (fixedPresentation F color).finiteBound
    (fixedPresentation F (flip F color)).finiteBound
  refine ⟨U + 1, Nat.succ_pos _, h₀ * h₁, mul_ne_zero hh₀.1 hh₁.1, ?_⟩
  intro K _ _ coeff hc s hs
  have hspos : 0 < s := lt_of_lt_of_le (Nat.succ_pos U) hs
  have hc₀ : aeval coeff h₀ ≠ 0 := by
    intro he
    apply hc
    simp [he]
  have hc₁ : aeval coeff h₁ ≠ 0 := by
    intro he
    apply hc
    simp [he]
  rintro ⟨f⟩
  have hconn := F.power_connected s hspos hadm.roots_nonempty hadm.connected
  obtain hside | hside := connected_bool_orientation hconn
    (F.powerColoring s color).side (fun v => (f v).1)
    (fun {_ _} h => proper_side (F.power s) _ h)
    (fun {_ _} h => adj_parts F (f.toHom.map_rel h))
  · have hb := power_le_fiber_bound F color hadm.nonroots_nonempty coeff f hside hh₀ hc₀
    have hu : (fixedPresentation F color).finiteBound ≤ U := le_max_left _ _
    omega
  · have hside' : ∀ v, (f v).1 = (F.powerColoring s (flip F color)).side v := hside
    have hb := power_le_fiber_bound F (flip F color) hadm.nonroots_nonempty coeff f hside' hh₁ hc₁
    have hu : (fixedPresentation F (flip F color)).finiteBound ≤ U := le_max_right _ _
    omega

end Submission.Lower.FiniteField
