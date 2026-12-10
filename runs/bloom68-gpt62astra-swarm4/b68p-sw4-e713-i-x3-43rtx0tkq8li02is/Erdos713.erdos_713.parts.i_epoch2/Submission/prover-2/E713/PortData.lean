import Mathlib

open Filter SimpleGraph Finset
open scoped Classical BigOperators Topology

noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]
def C (G : SimpleGraph V) (a b : V) : ℕ :=
  (G.neighborFinset a ∩ G.neighborFinset b).card

def Darts (G : SimpleGraph V) : ℕ := ∑ a, G.degree a

def Rich (G : SimpleGraph V) (b c : V) : Prop :=
  ∃ f g : Fin 7 → V, Function.Injective (Sum.elim f g) ∧
    ∀ i, f i ≠ b ∧ f i ≠ c ∧ g i ≠ b ∧ g i ≠ c ∧
      G.Adj b (f i) ∧ G.Adj (f i) (g i) ∧ G.Adj (g i) c

def PoorDarts (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2 ∧ ¬Rich G p.1 p.2)).card

structure Panels (G : SimpleGraph V) where
  A : Finset (V × V)
  good : Finset (V × V)
  symmA : ∀ {a b}, (a,b) ∈ A → (b,a) ∈ A
  neA : ∀ {a b}, (a,b) ∈ A → a ≠ b
  panel : ∀ {y z a b}, (y,z) ∈ good → y ≠ z → a ≠ b →
    G.Adj a y → G.Adj a z → G.Adj b y → G.Adj b z → (a,b) ∈ A

variable {G : SimpleGraph V}
def Panels.badW (r : Panels G) : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ p ∉ r.good), C G p.1 p.2

def Panels.mass (r : Panels G) : ℕ := ∑ p ∈ r.A, C G p.1 p.2

def Panels.missing (r : Panels G) : ℕ :=
  (Finset.univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ p ∉ r.A ∧
    Real.sqrt (Fintype.card V) ≤ (C G p.1 p.2 : ℝ))).card

structure Reduction {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) where
  graph : ∀ i, SimpleGraph (Fin (n i))
  sub : ∀ i, graph i ≤ G i
  data : ∀ i, Panels (graph i)
  loss : Tendsto (fun i => ((Darts (G i) : ℝ) - Darts (graph i)) /
    (n i * Real.sqrt (n i))) atTop (𝓝 0)
  bad : Tendsto (fun i => ((data i).badW : ℝ) / (n i : ℝ)^2) atTop (𝓝 0)
  budget : Tendsto (fun i => (max ((data i).mass - 3 * (PoorDarts (graph i) : ℝ)) 0) /
    (n i * Real.sqrt (n i))) atTop (𝓝 0)
  omitted : Tendsto (fun i => ((data i).missing : ℝ) / (n i : ℝ)) atTop (𝓝 0)

def Blow4 (U : SimpleGraph V) : SimpleGraph (V × Fin 4) where
  Adj a b := U.Adj a.1 b.1
  symm := ⟨fun _ _ h => U.symm.symm _ _ h⟩
  loopless := ⟨fun _ => U.loopless.irrefl _⟩

structure Base {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i))) where
  m : ℕ → ℕ
  U : ∀ i, SimpleGraph (Fin (m i))
  ratio : Tendsto (fun i => (m i : ℝ) / (n i : ℝ)) atTop (𝓝 (1/4 : ℝ))
  dense : Tendsto (fun i => (Darts (U i) : ℝ) / (m i * Real.sqrt (m i))) atTop (𝓝 1)
  linear : ∀ i, ∀ a b : Fin (m i), a ≠ b → C (U i) a b ≤ 1
  lifts : ∀ i, Blow4 (U i) ⊑ G i

end E713.Port
