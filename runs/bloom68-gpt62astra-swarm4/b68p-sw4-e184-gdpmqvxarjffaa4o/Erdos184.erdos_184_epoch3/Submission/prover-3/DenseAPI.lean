import FormalConjecturesUtil

/-! # Elementary routing interfaces -/

namespace Erdos184.Dense

open SimpleGraph

abbrev Palette := Bool × Fin 3

variable {V : Type*}

open scoped Classical in
noncomputable def nb (G : SimpleGraph V) (B : Finset V) (v : V) : Finset V :=
  B.filter (G.Adj v)

open scoped Classical in
noncomputable def cutCount (G : SimpleGraph V) (C B : Finset V) : ℕ :=
  ∑ v ∈ C \ B, (nb G B v).card

open scoped Classical in
noncomputable def earlier (G : SimpleGraph V) (C : Finset V) (rank : V → ℕ) (v : V) : Finset V :=
  (nb G C v).filter (fun w => rank w < rank v)

/-- Rank 0 is the closed neighborhood of the destination, and positive ranks can descend with
many independent choices. -/
structure Layered (G : SimpleGraph V) (C : Finset V) (r : V) (ℓ p : ℕ) (rank : V → ℕ) : Prop where
  bounded : ∀ v ∈ C, rank v ≤ ℓ
  near : ∀ v ∈ C, rank v = 0 → v = r ∨ G.Adj v r
  many : ∀ v ∈ C, 0 < rank v → p ≤ (earlier G C rank v).card

/-- In a given cluster and half-palette, only use edges between different indices. -/
def router (G : SimpleGraph V) (C : Finset V) (c : V → Palette) (b : Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ C ∧ v ∈ C ∧ (c u).1 = b ∧ (c v).1 = b ∧ (c u).2 ≠ (c v).2
  symm.symm _ _ h := ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.2.1,h.2.2.2.1,Ne.symm h.2.2.2.2.2⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

/-- A supply graph routes one demand even after forbidding `Z` interiors and some used edges. -/
def RobustRouter (R : SimpleGraph V) (T : Finset V) (ℓ Z Δ : ℕ) : Prop :=
  ∀ F : SimpleGraph V, (∀ v, (F.neighborSet v).ncard ≤ Δ) →
    ∀ S : Finset V, S.card ≤ Z →
      ∀ x ∈ T, ∀ y ∈ T, ∃ p : R.Walk x y,
        p.IsPath ∧ p.length ≤ ℓ ∧ (∀ e ∈ p.edges, e ∉ F.edgeSet) ∧
        ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ S

open scoped Classical in
noncomputable def terminalLoad {I : Type*} [Fintype I] (x y : I → V) (v : V) : ℕ :=
  (Finset.univ.filter (fun i => x i = v ∨ y i = v)).card

open scoped Classical in
noncomputable def colorIn (S : Finset V) (c : V → Palette) (a : Palette) : Finset V :=
  S.filter (fun v => c v = a)

/-- Test whether the endpoints are in the same prescribed half of the palette and whether the
indices are equal. -/
def pattern (c : V → Palette) (b eqIdx : Bool) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => (c u).1 = b ∧ (c v).1 = b ∧ ((c u).2 == (c v).2) = eqIdx,
    fun u v => by simp [Bool.beq_comm, and_left_comm]⟩

open scoped Classical in
noncomputable def countPat [Fintype V] (F : SimpleGraph V) (c : V → Palette) (b eqIdx : Bool) : ℕ :=
  (F.edgeFinset.filter (pattern c b eqIdx)).card

open scoped Classical in
noncomputable def frac [Fintype V] (bad : (V → Palette) → Prop) : ℝ :=
  ((Finset.univ.filter bad).card : ℝ) / Fintype.card (V → Palette)

end Erdos184.Dense
