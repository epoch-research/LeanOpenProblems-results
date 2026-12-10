import Submission.Bands

/-! Auxiliary interfaces for independently composing the edge ledgers. -/
namespace EG.Bands
open Finset
universe u

def extensions {V : Type*} [DecidableEq V] (T : Finset (V × V)) (h : V × V → V) : Ed V :=
  T.image (fun e => s(e.2,h e))

/-- Lifting an incidence graph through one intermediate vertex per projected edge. -/
def RouteBound (C : ℕ) : Prop := ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (S H : Finset V) (T : Finset (V × V)) (h : V × V → V) (k : ℕ), 2 ≤ k →
    (∀ e ∈ T, e.1 ∈ S ∧ e.1 ∉ H ∧ e.2 ∉ S ∧ e.2 ∉ H ∧ h e ∈ H) →
    (∀ v, (T.filter (fun e => e.1 = v)).card ≤ k) →
    (∀ v, (T.filter (fun e => e.2 = v)).card ≤ k) →
    (∀ e ∈ T, ∀ a ∈ T, e.1 = a.1 → h e = h a → e = a) →
    (∀ e ∈ T, ∀ a ∈ T, e.2 = a.2 → h e = h a → e = a) →
    Pay (arcEdges T ∪ extensions T h) (C * (S.card + k^8 * H.card))

/-- Closing all far calls simultaneously, only charging high-band receiver reservations. -/
def FarPay (C : ℕ) : Prop := ∀ {V : Type u} [DecidableEq V] [Fintype V]
    {E : Ed V} {m : ℕ} (b : Setup E m), ∃ U : Fin m → Ed V,
    (∀ i, U i ⊆ Port.fanPool univ b.f) ∧ (Pairwise fun i j => Disjoint (U i) (U j)) ∧
    ∀ i, Pay (arcEdges (b.far i) ∪ U i) (C * ((b.W i).card + K i ^ 8 * (farH b.H i).card))

/-- All local work at one compact band, apart from frozen edges on a tiny support. -/
def CompactPay (C : ℕ) : Prop := ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (S W H : Finset V) (E : Ed V) (i : ℕ) (g : V → Finset V),
    Simple E → On E S → W ⊆ S → Port.Hits E W → E.card ≤ S.card * K i →
    Disjoint E (Port.fanPool W g) → (∀ v ∈ W, g v ⊆ H ∧ D i ≤ (g v).card) →
    ∃ (P : Finset V) (F U : Ed V), F ⊆ E ∧ On F P ∧ P.card * t i ≤ 2*S.card ∧
      U ⊆ Port.fanPool W g ∧ Pay ((E \ F) ∪ U) (C * (S.card + D i ^ 4 * H.card))

/-- Costs of all surviving reservations and of all appearances of the small target sets. -/
def Cleanup (C : ℕ) : Prop := ∀ {V : Type u} [DecidableEq V] [Fintype V]
    {E : Ed V} {m : ℕ} (b : Setup E m) (F : Ed V),
    F ⊆ Port.fanPool univ (fun v => b.c v ∪ b.f v) → Pay F (C * Fintype.card V)

/-- The geometric estimates for summing the per-call bounds. -/
def Totals (C : ℕ) : Prop := ∀ {V : Type u} [DecidableEq V] [Fintype V]
    {E : Ed V} {m : ℕ} (b : Setup E m),
    (∑ i, ((b.A i).card + D i ^ 4 * (b.H i).card)) +
    (∑ i, ((b.W i).card + K i ^ 8 * (farH b.H i).card)) ≤ C * Fintype.card V

/-- One ordinary residual subgraph on at most half the original vertex set. -/
def Isolation (C : ℕ) : Prop := ∀ {V : Type u} [DecidableEq V] [Fintype V]
    (E : Ed V), Simple E → ∃ (P : Finset V) (F : Ed V), F ⊆ E ∧ On F P ∧
    2*P.card ≤ Fintype.card V ∧ Pay (E \ F) (C * Fintype.card V)

end EG.Bands
