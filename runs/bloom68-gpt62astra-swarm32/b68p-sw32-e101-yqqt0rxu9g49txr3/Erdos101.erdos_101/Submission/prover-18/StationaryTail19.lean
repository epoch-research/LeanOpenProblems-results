import Submission.SuperRoot19
import Submission.OrbitGlue19

/-! From stationary transverse-bin and proper-subspace estimates on integer translates
of a window, obtain an actual rational chart whose transitions preserve one restricted
projective lattice class. Saturate the retained event, so no ergodicity of the given
lattice subaction (and no arbitrary choice of a distinguished site) is required. -/

namespace E101StationaryTail
noncomputable section
open E101GoodReduction E101SuperRoot Set Filter MeasureTheory NumberField
open Erdos101.StripMix Erdos101.StripLattice
open scoped ENNReal NNReal Topology

variable {Ω α K ι V : Type*} [Field K] [Fintype ι] [AddCommGroup V] [Module K V]

structure Window (α : Type*) (T : Site → Ω → Ω) (ω : Ω) (l : ℕ) (H δ a Λ : ℝ)
    (B : Site → Module.Basis ι K V) (bad : Set Ω) (L : Ω → Finset (ι→K)) (w : Ω → ℝ≥0∞) where
  F : Roster α l
  I : Set α
  J : Set α
  q : α → V
  X : Site → α → ι → K
  budget : Site → ℕ
  trans : Transverse (F.pick I) (F.pick J) H δ
  weight : ∀ x, w (T x ω) = ENNReal.ofReal ((F.pick I).count x * (F.pick J).count x / (l:ℝ)^2)
  counts : ∀ x, T x ω ∉ bad →
    (a*l ≤ (F.pick I).count x ∧ (F.pick I).count x ≤ Λ*l) ∧ (a*l ≤ (F.pick J).count x ∧ (F.pick J).count x ≤ Λ*l)
  half : ∀ x, T x ω ∉ bad → a/4*l ≤ ((F.pick I).half x).card
  cap : ∀ x, T x ω ∉ bad → RosterCap (K:=K) (F.near x) q (budget x)
  small : ∀ x, T x ω ∉ bad → (2:ℝ)*budget x ≤ tolerance H δ (2*minWidth H) a Λ * l
  roster : ∀ x, ∀ i ∈ F.near x, X x i ∈ L (T x ω)
  coords : ∀ x, ∀ i ∈ F.near x, ∃ u : Kˣ, X x i = (u : K) • (B x).equivFun (q i)

variable [Nonempty ι]

theorem agree_on_roots {P Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {T : Site → Ω → Ω}
    (h0 : ∀ ω, T 0 ω = ω) (act : ∀ e s ω, T e (T s ω) = T (e+s) ω)
    {ω : Ω} {l : ℕ} {H δ a Λ : ℝ} (hδ : 0<δ) (ha : 0<a) (hΛ : 0≤Λ) (hl : minWidth H ≤ l)
    {B : Site → Module.Basis ι K V} {bad : Set Ω} {L : Ω → Finset (ι→K)} {w : Ω → ℝ≥0∞}
    (D : Window α T ω l H δ a Λ B bad L w) (v : P → Valuation K Γ) {S : Finset P} {M : Finset (ι→K)}
    (tail : ∀ p ∉ S, MenuOK (v p) M) {κ : ℝ} (hk : 0≤κ) (kb : κ≤1/100) (kt : κ ≤ tolerance H δ (2*minWidth H) a Λ) :
    let Bad := bad ∪ {o | ¬L o ⊆ M}
    let R := roots T (cost w Bad) κ
    ∀ e d : Site, T e ω ∈ R → T d ω ∈ R → Away v S (B e) (B d) := by
  classical
  intro Bad R e d he hd
  let badS : Set Site := {x | T x ω ∈ Bad}
  have ge {x} (hx : x ∉ badS) : T x ω ∉ bad := fun h ↦ hx (Or.inl h)
  have gm {x} (hx : x ∉ badS) : L (T x ω) ⊆ M := not_not.mp fun h ↦ hx (Or.inr h)
  have ls : 0<l := (minWidth_pos H).trans_le hl
  have sup {z} (hh : T z ω ∈ R) : Super (D.F.pick D.I) (D.F.pick D.J) badS H a (tolerance H δ (2*minWidth H) a Λ) z :=
    super_of_root h0 act ls _ _ H a _ κ hk kb kt ω D.weight (fun x hx ↦ D.half x (ge hx)) z hh
  exact away_interlock D.F D.I D.J ha hΛ hδ D.trans hl badS (fun x hx ↦ D.counts x (ge hx))
    v S M tail B D.q D.X D.budget (fun x hx ↦ D.cap x (ge hx)) (fun x hx ↦ D.small x (ge hx))
    (fun x hx i hi ↦ gm hx (D.roster x i hi)) (fun x _ ↦ D.coords x) e d (sup he) (sup hd)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

end
end E101StationaryTail
