import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Physical square books in ordinary simple graphs. All page vertices are distinct. -/
namespace Book713
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} (G : SimpleGraph V)

def HasBookAt (k : ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ ∃ f : Fin k × Bool ↪ V,
    (∀ i, f i ≠ x ∧ f i ≠ y) ∧
    ∀ i, G.Adj x (f (i,false)) ∧ G.Adj (f (i,false)) (f (i,true)) ∧ G.Adj (f (i,true)) y

def BookFree (k : ℕ) : Prop := ∀ x y, ¬ HasBookAt G k x y

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def cn (a b : V) : Finset V := G.neighborFinset a ∩ G.neighborFinset b

def friends (J : ℕ) (y p : V) : Finset V := (G.neighborFinset p).filter fun z => z ≠ y ∧ J < (cn G y z).card

def group (J : ℕ) (y p : V) : Finset V := insert y (friends G J y p)

def wedges : Finset (V × V × V) := univ.filter fun (y,p,q) => G.Adj y p ∧ G.Adj y q ∧ p ≠ q

def unfit (J : ℕ) : Finset (V × V × V) := (wedges G).filter fun (y,p,q) =>
  ¬ cn G p q ⊆ group G J y p ∨ ¬ cn G p q ⊆ group G J y q

def disagree (J : ℕ) : Finset (V × V × V) := (wedges G).filter fun (y,p,q) =>
  (group G J y p).card ≠ 5 ∨ group G J y p ≠ group G J y q

def covered : Finset (V × V) := univ.filter fun (p,q) => p ≠ q ∧ 0 < (cn G p q).card

@[simp] lemma card_group (J) (y p : V) : (group G J y p).card = (friends G J y p).card + 1 := by
  simp [group, friends]

@[simp] lemma mem_cn {a b c : V} : c ∈ cn G a b ↔ G.Adj a c ∧ G.Adj b c := by simp [cn]
lemma cn_comm (a b : V) : cn G a b = cn G b a := inter_comm ..

/-- Total number of darts, used to avoid undirected edge bookkeeping. -/
def dartCount : ℕ := ∑ y, G.degree y
omit [DecidableEq V] in
lemma dartCount_eq : dartCount G = 2*G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

def blow (B : SimpleGraph V) (k : ℕ) : SimpleGraph (V × Fin k) :=
  B.comap Prod.fst


/-- A copy of a complete uniform 5-fold blow-up of a square-free sufficiently peeled base. -/
noncomputable def HasCore (K : ℕ) (minDarts : ℝ) : Prop :=
  ∃ b : ℕ, ∃ B : SimpleGraph (Fin b),
    ∃ _ : Nonempty ((blow B 5).Copy G),
      (∀ x y : Fin b, x ≠ y → (cn B x y).card ≤ 1) ∧
      (∀ x : Fin b, B.degree x ≠ 0 → K ≤ B.degree x) ∧
      5*b ≤ Fintype.card V ∧ minDarts ≤ 25*(dartCount B : ℝ)

end Book713
