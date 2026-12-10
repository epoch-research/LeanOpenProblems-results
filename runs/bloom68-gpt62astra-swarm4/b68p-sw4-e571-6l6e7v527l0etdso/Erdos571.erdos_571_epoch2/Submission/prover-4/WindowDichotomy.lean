import Submission.WindowPrune

/-! Uniform finite-batch light/rich dichotomy used by the anchored lift. -/

namespace Erdos571.Anchor.Window
open Finset
universe u

/-- The precise per-length output of the rectangle routing theorem required below.
This is a quantified hypothesis, not an axiom. -/
def RectForces (k h m : ℕ) : Prop :=
  ∀ j : ℕ, 2 ≤ j → j ≤ k → ∃ H : ℕ, ∀ c : ℕ, ∃ M D₀ : ℕ,
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ},
      D₀ ≤ D → (∀ z, G.degree z ≤ D) → Rectangle G j H M c D → Patch G k h m

/-- Full space of a large initial batch can be thinned to all-window light
paths, at a cost at most `2^(k−1)`, unless a patch already occurs. -/
theorem light_of_initial (k h m c₀ : ℕ) (hk : 1 ≤ k) (hc : 0 < c₀)
    (force : RectForces.{u} k h m) :
    ∃ L d₀ : ℕ, 0 < L ∧ ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), 0 < D → (∀ z, G.degree z ≤ D) →
      (∀ z, d₀ ≤ G.degree z) → ∀ P₀ : Finset (Seq V (k+2)),
      (∀ p ∈ P₀, Walking G p) → (∀ p ∈ P₀, Function.Injective p) →
      Fintype.card V*D^(k+2) ≤ c₀*P₀.card → Patch G k h m ∨
        ∃ P ⊆ P₀, LightBatch G k L P ∧ Fintype.card V*D^(k+2) ≤ c₀*2^(k-1)*P.card := by
  let Out (i B d₀ : ℕ) := ∀ (V : Type u) [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), 0 < D → (∀ z, G.degree z ≤ D) →
      (∀ z, d₀ ≤ G.degree z) → ∀ P₀ : Finset (Seq V (k+2)),
      (∀ p ∈ P₀, Walking G p) → (∀ p ∈ P₀, Function.Injective p) →
      Fintype.card V*D^(k+2) ≤ c₀*P₀.card → Patch G k h m ∨
        ∃ P ⊆ P₀, LightWindows P (i+1) B ∧ Fintype.card V*D^(k+2) ≤ c₀*2^i*P.card
  have grow (i : ℕ) : i+1 ≤ k → ∃ B d₀ : ℕ, 0 < B ∧ Out i B d₀ := by
    induction i with
    | zero =>
      intro _; refine ⟨1,0,by decide,?_⟩
      intro V _ _ G _ D _ _ _ P₀ _ _ hmass
      exact .inr ⟨P₀,by simp,windows_one P₀,by simpa using hmass⟩
    | succ i ih =>
      intro hle
      obtain ⟨B,d₀,hB,prev⟩ := ih (by omega)
      let c := c₀*2^i
      let a := cropSize c (k+2)*B
      obtain ⟨H,hH⟩ := force (i+2) (by omega) hle
      obtain ⟨M,D₀,toPatch⟩ := hH (fanCost a H)
      let L := boundSize B (i+2) M
      let d₁ := max (max d₀ D₀) (4*a*(H+1))
      refine ⟨L,d₁,hB.trans_le (le_max_left ..),?_⟩
      intro V _ _ G _ D hD hdeg hlo P₀ pw pi mass
      have l0 : d₀ ≤ d₁ := (le_max_left ..).trans (le_max_left ..)
      rcases prev V G D hD hdeg (fun v ↦ l0.trans (hlo v)) P₀ pw pi mass with done|⟨P,hP,hw,hsize⟩
      · exact Or.inl done
      have lR (v : V) : 4*a*(H+1) ≤ G.degree v := (le_max_right ..).trans (hlo v)
      have hshort : LightWindows P ((i+2)-1) B := by simpa using hw
      have result := crop_or_rectangle (M := M) G hD hdeg (show 2 ≤ i+2 by omega) hB
        (show 0 < c by dsimp [c]; positivity) lR P (fun p hp ↦ pw p (hP hp))
        (fun p hp ↦ pi p (hP hp)) hshort hsize
      rcases result with ⟨Q,hQ,cost,light⟩|R
      · right; refine ⟨Q,hQ.trans hP,light,?_⟩
        exact hsize.trans (by simpa only [c,pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
          using Nat.mul_le_mul_left c cost)
      · left; let z : V := Classical.arbitrary V
        have le₀ : D₀ ≤ d₁ := (le_max_right ..).trans (le_max_left ..)
        exact toPatch V G (le₀.trans ((hlo z).trans (hdeg z))) hdeg R
  obtain ⟨B,d₀,hB,out⟩ := grow (k-1) (by omega)
  refine ⟨B,d₀,hB,?_⟩
  intro V _ _ G _ D hD hdeg hlo P₀ pw pi hm
  rcases out V G D hD hdeg hlo P₀ pw pi hm with done|⟨P,hP,hl,hmass⟩
  · exact .inl done
  · exact .inr ⟨P,hP,⟨fun p hp ↦ pw _ (hP hp), fun p hp ↦ pi _ (hP hp),
      by simpa only [Nat.sub_add_cancel hk] using hl⟩,hmass⟩

end Erdos571.Anchor.Window
