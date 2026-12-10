import Submission.Capture

/-! Common finite counting interfaces for square capture and rounding. -/
namespace E713
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

abbrev size32 (n : ℕ) : ℝ := (n:ℝ) * Real.sqrt n
abbrev ec (G : SimpleGraph V) : ℝ := (G.edgeFinset.card : ℝ)
def DegTrim (D : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ x, (G.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card V)
def partners (G : SimpleGraph V) (t : ℝ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ t ≤ (cg G x y : ℝ)
  symm := ⟨fun x y h => ⟨h.1.symm, Capture.cg_swap G x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def tailMass (G : SimpleGraph V) (T : ℕ) : ℕ :=
  ∑ x, ∑ y, if T < cg G x y then cg G x y else 0

def ball (P : SimpleGraph V) (k : ℕ) (x : V) : Finset V :=
  match k with
  | 0 => {x}
  | k+1 => ball P k x ∪ (ball P k x).biUnion (fun v => P.neighborFinset v)

def badFlags (G P : SimpleGraph V) (R : ℕ) : Finset (V × V) :=
  univ.filter fun (u,v) => G.Adj u v ∧ 8 < (G.neighborFinset u ∩ ball P R v).card +
    (G.neighborFinset v ∩ ball P R u).card

def HereditaryBound : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
  H.Free G → ec G ≤ C * size32 (Fintype.card V)
def PartnerBound : Prop := ∀ D b : ℝ, 0 < D → 0 < b → ∃ K N₀ : ℕ, ∀ {V : Type} [Fintype V]
  (G : SimpleGraph V), H.Free G → N₀ ≤ Fintype.card V → DegTrim D G →
  ∀ x, (partners G (b * Real.sqrt (Fintype.card V))).degree x ≤ K

def TailBound : Prop := ∀ D ε : ℝ, 0 < D → 0 < ε → ∃ T N₀ : ℕ, ∀ {V : Type} [Fintype V]
  (G : SimpleGraph V), H.Free G → N₀ ≤ Fintype.card V → DegTrim D G →
  (tailMass G T : ℝ) ≤ ε * (Fintype.card V : ℝ)^2

def BallBound : Prop := ∀ (D ε : ℝ) (K R : ℕ), 0 < D → 0 < ε → ∃ N₀ : ℕ,
  ∀ {V : Type} [Fintype V] (G P : SimpleGraph V), H.Free G → N₀ ≤ Fintype.card V → DegTrim D G →
  (∀ x, P.degree x ≤ K) → ((badFlags G P R).card : ℝ) ≤ ε * size32 (Fintype.card V)

structure Layout (G : SimpleGraph V) where
  chunk : V → V → Finset V
  sub : ∀ u v, chunk u v ⊆ G.neighborFinset u
  self : ∀ u v, G.Adj u v → v ∈ chunk u v
  same : ∀ u v w, w ∈ chunk u v → chunk u w = chunk u v
  bound : ∀ u v, G.Adj u v → (chunk u v).card + (chunk v u).card ≤ 8

def layoutErr {G : SimpleGraph V} (L : Layout G) : ℕ :=
  (univ.filter (fun p : (V × V) × V => let u := p.1.1; let x := p.1.2; let v := p.2
    G.Adj u v ∧ G.Adj x v ∧ ∃ w, G.Adj u w ∧ G.Adj x w ∧ w ∉ L.chunk u v)).card

def LayoutBound : Prop := ∀ (D ε : ℝ), 0 < D → 0 < ε → ∃ N₀ : ℕ,
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V), H.Free G → N₀ ≤ Fintype.card V → DegTrim D G →
  ∃ G' ≤ G, ∃ L : Layout G', ec G ≤ ec G' + ε * size32 (Fintype.card V) ∧
    (layoutErr L : ℝ) ≤ ε * (Fintype.card V : ℝ)^2

/-- Reflect F-freeness after deleting a lower-order number of base edges. -/
def ReflectionBound : Prop := ∀ {V : Type} [Fintype V] (B : SimpleGraph V), H.Free (blow B) →
  ∃ B' ≤ B, F.Free B' ∧ ec B ≤ ec B' + 10000 * (Fintype.card V : ℝ)

end
end E713
