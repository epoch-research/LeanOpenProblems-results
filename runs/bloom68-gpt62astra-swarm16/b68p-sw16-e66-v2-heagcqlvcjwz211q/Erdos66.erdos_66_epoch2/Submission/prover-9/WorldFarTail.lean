import Submission.FarProb
import Submission.FarCost
import Submission.FarSlab
import Submission.WorldFarActive

/-! # Uniform medium-range bounds in the raw world

A FINITE deterministic candidate graph at each target, with disjoint left and right
supports, suffices. The cost contract of `FarActivation.Small` gives an exponential
joint/row/column bound. The `FarSlab` estimate then controls *every* target of
every sufficiently late slab, almost surely, with no target-profile assumption.
-/

namespace Erdos66
open Finset Filter MeasureTheory Window
open scoped Erdos66.Sampler

/-- Trivial polynomial cardinal bound for the ambient set of three-coordinate contexts. -/
lemma Window.Layout.card_frames_le (S : Layout) (N : ℕ) : #(S.frames N) ≤ (N+1)^3 := by
  classical
  unfold Layout.frames
  refine (card_filter_le ..).trans (card_image_le.trans ?_)
  simp [pow_succ]

namespace World

variable (G : World)

/-- Retain the edges whose two raw vertices have an optional palette, whatever
that palette is. This definition uses the decidable Boolean test, not a choice
of a `Decidable` instance for membership in the corresponding measure event. -/
def liveEdges (E : Finset (Raw×Raw)) (ω : G.Ω) : Finset (Raw×Raw) :=
  E.filter (fun e ↦ (ω e.1).isSome = true ∧ (ω e.2).isSome = true)

/-- The directly observed finite-medium-graph tail for one target. -/
theorem measure_liveEdges (E : Finset (Raw×Raw)) (c : ℝ)
    (h : FarActivation.Small E G.q G.q (Real.exp (-c)))
    (hd : Disjoint (E.image Prod.fst) (E.image Prod.snd)) (r : ℕ) (hr : 0<r) :
    G.μ {ω | 2*r*r ≤ #(G.liveEdges E ω)} ≤
      ENNReal.ofReal ((1+((E.image Prod.fst).card + ((E.image Prod.snd).card : ℝ)))*Real.exp (-c*r)) := by
  classical
  let s := E.image Prod.fst
  let t := E.image Prod.snd
  have hE : E ⊆ s ×ˢ t := Finset.subset_product
  obtain ⟨hJ, hU, hV⟩ := FarCost.costs h hE
  have hh := FarProb.many_hits_exp (FarActive.activeAt G) G.q (fun v ↦ (G.q_mem v).1)
    G.μ_active_le (Subtype.val : s → Raw) (Subtype.val : t → Raw) Subtype.val_injective
    Subtype.val_injective (FarCost.val_ne_of_disjoint hd) (FarCost.rel E) c hJ hU hV r hr
  simp only [FarProb.hits, FarCost.hits_eq hE, Fintype.card_coe] at hh
  convert! hh using 1
  congr!
  apply Finset.filter_congr
  intro _ _; rfl

private lemma box_prefactor {b : ℕ} (hb : 0<b) :
    1 + (2:ℝ)*((2:ℝ)^(b+1)+1)^3 ≤ Real.exp (11*b) := by
  have ht : (1:ℝ) ≤ (2:ℝ)^(b+1) := one_le_pow₀ (by norm_num)
  have hpow : (2:ℝ)^(b+1)+1 ≤ (2:ℝ)^(b+2) := by
    calc
      _ ≤ (2:ℝ)^(b+1) * 2 := by linarith
      _ = _ := (pow_succ _ _).symm
  have h3 : (1:ℝ) ≤ ((2:ℝ)^(b+1)+1)^3 := one_le_pow₀ (by linarith)
  calc
    1 + (2:ℝ)*((2:ℝ)^(b+1)+1)^3 ≤ 4*((2:ℝ)^(b+1)+1)^3 := by linarith
    _ ≤ (2:ℝ)^2*((2:ℝ)^(b+2))^3 := by gcongr; norm_num
    _ = (2:ℝ)^(2+(b+2)*3) := by rw [← pow_mul, ← pow_add]
    _ ≤ (2:ℝ)^(11*b) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ Real.exp 1 ^ (11*b) := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ = Real.exp (11*b) := by rw [← Real.exp_nat_mul]; simp

/-- From the final medium graph `Small` certificates to pointwise uniform a.e.
control of its actual represented mass. `F` may be any oriented count bounded
by the number of live candidate edges times a per-edge cap `W` (a natural).
The elementary union prefactor is discharged by the slab's raw-frame support.
All geometric conditions may ignore finitely many slabs. -/
theorem ae_medium_of_small (E : ℕ → ℕ → Finset (Raw×Raw)) (F : ℕ → ℕ → G.Ω → ℕ)
    (W : ℕ → ℕ) (δ : ℕ → ℝ)
    (hgraph : ∀ᶠ b : ℕ in atTop, ∀ n, 2^b≤n → n<2^(b+1) →
      FarActivation.Small (E b n) G.q G.q (Real.exp (-(δ b*b))) ∧
      Disjoint ((E b n).image Prod.fst) ((E b n).image Prod.snd) ∧
      E b n ⊆ G.layout.frames (2^(b+1)) ×ˢ G.layout.frames (2^(b+1)))
    (hF : ∀ᶠ b : ℕ in atTop, ∀ n, 2^b≤n → n<2^(b+1) → ∀ ω,
      F b n ω ≤ W b * #(G.liveEdges (E b n) ω))
    (hδ : ∀ᶠ b in atTop, 0≤δ b ∧ δ b≤1)
    (hgrow : Tendsto (fun b : ℕ ↦ δ b * Real.sqrt ((b:ℝ)/W b)) atTop atTop) :
    ∀ᵐ ω ∂G.μ, ∀ ε : ℝ, 0<ε → ∀ᶠ b : ℕ in atTop, ∀ n, 2^b≤n → n<2^(b+1) →
      (F b n ω : ℝ) ≤ ε*b := by
  classical
  let M (b : ℕ) : ℝ := 2*((2:ℝ)^(b+1)+1)^3
  apply FarSlab.ae_forall_eventually_far_le (F:=F) (Z:=fun b n ω ↦ #(G.liveEdges (E b n) ω))
    (W:=W) (δ:=δ) (M:=M) (C:=11) hF _ _ hδ hgrow
  · filter_upwards [hgraph] with b hb n hl hu r hr
    obtain ⟨hs,hd,hbox⟩ := hb n hl hu
    have h := G.measure_liveEdges (E b n) (δ b*b) hs hd r hr
    have h1 : (E b n).image Prod.fst ⊆ G.layout.frames (2^(b+1)) := by
      rintro _ hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv; exact (mem_product.mp (hbox he)).1
    have h2 : (E b n).image Prod.snd ⊆ G.layout.frames (2^(b+1)) := by
      rintro _ hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv; exact (mem_product.mp (hbox he)).2
    have h1' := (card_le_card h1).trans (G.layout.card_frames_le _)
    have h2' := (card_le_card h2).trans (G.layout.card_frames_le _)
    have hc : ((E b n).image Prod.fst).card + (((E b n).image Prod.snd).card : ℝ) ≤ M b := by
      dsimp only [M]; rw [two_mul]; exact_mod_cast add_le_add h1' h2'
    refine h.trans <| ENNReal.ofReal_le_ofReal ?_
    rw [← neg_mul]; gcongr
  · filter_upwards [eventually_gt_atTop 0] with b hb
    exact box_prefactor hb

end World
end Erdos66
