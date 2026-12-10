import Submission.Proof.FollowForceLedger
import Submission.Proof.FollowForceMixed

/-!
# From a least measured side to a dense clean follow bill and long edges

Fix the side `p–q` **before** pricing. A dense cheap sublist for two all-stay
histories would violate the hereditary rectangle input. Only one hub need
pay: take the best of the four global (hub,axis) bills, without discarding
sites. Nothing in the proof conjugates a place or a field element.
-/
namespace Audit104.FollowForce
open Audit104.Height Audit104.PoleLayer Audit104.FollowLocal Finset
open scoped Classical
noncomputable section

def rate (ε K : ℝ) : ℝ := ε/(512*K)

namespace Frame
variable {k F I E : Type*} [Field k] [Field F] [Algebra k F] (D : Frame I E F)
variable [Fintype E]

/-- Only the least-side bound for the fixed measured side is used. A bound
on all three sides supplies this field by projection. -/
structure Calibration (k : Type*) [Field k] [Algebra k F] (ε C J : ℝ) : Prop where
  density_pos : 0 < ε
  cap_pos : 0 < C
  scale_pos : 0 < J
  dense : ε*(D.n:ℝ)^2 ≤ Fintype.card E
  least : ∀ e, J ≤ (height k (chord (D.pin (D.T.p e)) (D.pin (D.T.q e))) : ℝ)
  caps : D.Caps k (C*J)

def Rectangles (k : Type*) [Field k] [Algebra k F] (ε K : ℝ) : Prop :=
  RectangleInput k D.T.p D.T.q D.pin D.site (ε/2*(D.n:ℝ)^2) K

variable [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- This reduces to `FollowLocal.followModel` on the *same* sites and pool,
with a named hub slot, one axis chart, and `⌊β d⌋` tolerance. -/
def selectedModel (k : Type*) [Field k] [Algebra k F] [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FunctionField k F] (β : ℝ) (r : Hub) (a : Axis) :
    Model (D.nominate r).T (D.places k) (Set F) := (D.nominate r).model (D.places k) β a

/-- The bill endpoint needs the one-place estimate only on the parent table.
Both the bill and its capacities are on the actual, selected scalar model. -/
theorem force_bill {ε C J K β : ℝ} {A M : ℕ} (cal : D.Calibration k ε C J) (hK : 0 < K)
    (rect : D.Rectangles k ε K) (budget : Budget D.n A M β ε K C)
    (mix : ∀ v : Place k F, (mixedSites D.T D.pin D.site v).card ≤ M) :
    ∃ (r : Hub) (a : Axis), (D.selectedModel k β r a).HeightCaps (C*J) ∧
      rate ε K*(D.n:ℝ)^2*J ≤ (D.selectedModel k β r a).bill := by
  let V := D.places k
  let U := D.history V A β
  have hV : D.Supports V := D.supports_places k
  have hJ := cal.scale_pos
  have hgap : K*(4*(J/(8*K))) < J := by field_simp; linarith [mul_pos hK hJ]
  have hdens : 2*(ε/2*(D.n:ℝ)^2) ≤ Fintype.card E := by linarith only [cal.dense]
  have hlo := rectangle_forces_cost V D.pin D.site U U hK.le (by positivity) hgap hdens D.ratio_ne
    (fun v hv e ↦ D.turn_off hV hv e) cal.least rect
  have hup := D.history_upper hV budget.pos budget.fits budget.beta_pos budget.half mix
  have hcoef : 0 ≤ noise D.n A M β := by unfold noise; have := budget.beta_pos; positivity
  have hnoise : noise D.n A M β * weight k D.pool D.pin ≤ ε/(32*K)*(D.n:ℝ)^2*J := calc
    _ ≤ noise D.n A M β * (2*(C*J)*D.n) := mul_le_mul_of_nonneg_left (D.weight_le cal.caps) hcoef
    _ = (noise D.n A M β * (2*C*D.n))*J := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right budget.small hJ.le
  let target := rate ε K*(D.n:ℝ)^2*J
  have hpays : ∃ (r : Hub) (a : Axis), target ≤ ((D.nominate r).model V β a).bill := by
    by_contra! hall
    have hl := hlo.trans hup
    rw [show ε/2*(D.n:ℝ)^2*(J/(8*K)) = 32*target by dsimp [target,rate]; field_simp; ring] at hl
    rw [show ε/(32*K)*(D.n:ℝ)^2*J = 16*target by dsimp [target,rate]; field_simp; ring] at hnoise
    unfold twoBills at hl
    have h₁ : ((D.model V β .direct).bill:ℝ) < target := hall .first .direct
    have h₂ : ((D.model V β .other).bill:ℝ) < target := hall .first .other
    have h₃ : ((D.exchange.model V β .direct).bill:ℝ) < target := hall .second .direct
    have h₄ : ((D.exchange.model V β .other).bill:ℝ) < target := hall .second .other
    linarith only [hl,hnoise,h₁,h₂,h₃,h₄]
  obtain ⟨r,a,h⟩ := hpays
  exact ⟨r,a,(D.nominate r).model_caps k V β a (D.nominate_caps r cal.caps),h⟩

/-- Price at `η`, spend the bill at any requested tolerance `β ≥ η` below
one half. We enlarge the *place sets* before applying the layer theorem, not
the output long-edge set or a different table. -/
theorem force_bill_at {ε C J K η β : ℝ} {A M : ℕ} (cal : D.Calibration k ε C J) (hK : 0 < K)
    (rect : D.Rectangles k ε K) (budget : Budget D.n A M η ε K C) (hηβ : η ≤ β) (hh : β < 1/2)
    (mix : ∀ v : Place k F, (mixedSites D.T D.pin D.site v).card ≤ M) :
    ∃ (r : Hub) (a : Axis), (D.selectedModel k β r a).HeightCaps (C*J) ∧
      rate ε K*(D.n:ℝ)^2*J ≤ (D.selectedModel k β r a).bill := by
  obtain ⟨r,a,_,h⟩ := D.force_bill cal hK rect budget mix
  have hb := (D.nominate r).model_bill_mono (D.places k) a hηβ (budget.beta_pos.le.trans hηβ) hh
  exact ⟨r,a,(D.nominate r).model_caps k _ β a (D.nominate_caps r cal.caps),h.trans (Nat.cast_le.mpr hb)⟩

/-- Full client of `PoleLayer.Model.dense_bill_longEdges`. The parent count
is derived from the physical hereditary input, not imposed again after the
axis/slot selection. Both the cutoff and all constants are explicit. -/
theorem force_longEdges {ε C J K η β δ : ℝ} {A L : ℕ} {f : ℕ → ℝ}
    (cal : D.Calibration k ε C J) (hK : 0 < K) (rect : D.Rectangles k ε K)
    (hmix : D.UniformMixed k f) (budget : Budget D.n A ⌊f D.n⌋₊ η ε K C) (hηβ : η ≤ β) (hh : β < 1/2)
    (hδ : 0 ≤ δ) (hsmall : 20*δ*C ≤ rate ε K) (htail : ∀ N ≥ L, f N ≤ δ^2*(N:ℝ)^2) :
    ∃ (r : Hub) (a : Axis), let m := D.selectedModel k β r a
      m.HeightCaps (C*J) ∧ rate ε K*(D.n:ℝ)^2*J ≤ m.bill ∧
      rate ε K/(4*C)*(D.n:ℝ)^2 ≤ (m.longEdges L (rate ε K/4*J)).card := by
  obtain ⟨r,a,hcap,hbill⟩ := D.force_bill_at cal hK rect budget hηβ hh (D.parent_bound hmix)
  have hr : 0 < rate ε K := div_pos cal.density_pos (by positivity)
  have hn : (D.nominate r).T.pins.card ≤ D.n := by
    simpa only [n,nominate_pool] using card_le_card (D.nominate r).within
  exact ⟨r,a,hcap,hbill,(D.selectedModel k β r a).dense_bill_longEdges (D.model_onePlace _ β r a hmix)
    hn hr cal.cap_pos cal.scale_pos hδ hsmall htail hcap hbill⟩

end Frame

universe uk uf ui ue

/-- Fixed-density sequence form. Both cutoffs precede *all* fields, frames,
place lists and scales. The compact rectangle input is needed only for each
applicable frame (so an eventual rectangle threshold can be joined by `max`). -/
theorem fixed_density {ε C K β : ℝ} {f : ℕ → ℝ}
    (he : 0 < ε) (hC : 0 < C) (hK : 0 < K) (hβ : 0 < β) (hh : β < 1/2)
    (tail : ∀ ρ : ℝ, 0 < ρ → ∃ N₀ : ℕ, ∀ N ≥ N₀, f N ≤ ρ*(N:ℝ)^2) :
    ∃ n₀ L : ℕ, ∀ {k : Type uk} {F : Type uf} {I : Type ui} {E : Type ue} [Field k] [Field F]
      [Algebra k F] [IsAlgClosed k] [CharZero k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [Fintype E] (D : Frame I E F) {J : ℝ}, n₀ ≤ D.n → D.Calibration k ε C J →
      D.Rectangles k ε K → D.UniformMixed k f → ∃ (r : Hub) (a : Axis), let m := D.selectedModel k β r a
        m.HeightCaps (C*J) ∧ rate ε K*(D.n:ℝ)^2*J ≤ m.bill ∧
        rate ε K/(4*C)*(D.n:ℝ)^2 ≤ (m.longEdges L (rate ε K/4*J)).card := by
  let γ := fraction ε K C β
  have hg : 0 < γ := fraction_pos he hK hC hβ
  let μ := ε*γ^3/(9216*K*C)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  let δ := rate ε K/(20*C)
  have hδ : 0 < δ := by dsimp [δ,rate]; positivity
  obtain ⟨N,hN⟩ := tail μ hμ
  obtain ⟨B,hB⟩ := exists_nat_ge (2/γ)
  obtain ⟨L,hL⟩ := tail (δ^2) (by positivity)
  refine ⟨max N B,L,?_⟩
  intro k F I E _ _ _ _ _ _ _ _ _ D J hn cal rect mix
  have hn' : 2 ≤ γ*D.n := by
    rw [mul_comm γ, ← div_le_iff₀ hg]
    exact hB.trans (Nat.cast_le.mpr (le_trans (le_max_right ..) hn))
  have hm := hN D.n (le_trans (le_max_left ..) hn)
  have hf : (⌊f D.n⌋₊ : ℝ) ≤ μ*(D.n:ℝ)^2 := (Nat.cast_le.mpr (Nat.floor_mono hm)).trans <|
    Nat.floor_le (by positivity)
  have budget := fixed_budget he hK hC hβ hn' hf
  apply D.force_longEdges cal hK rect mix budget (min_le_left ..) hh hδ.le _ hL
  dsimp [δ]; exact le_of_eq (by field_simp)

end
end Audit104.FollowForce
