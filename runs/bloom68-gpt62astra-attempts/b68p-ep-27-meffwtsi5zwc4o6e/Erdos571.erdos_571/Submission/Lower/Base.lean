import FormalConjecturesUtil

/-! # Interfaces for an extremal-number lower bound for disjoint rooted powers -/
namespace RootPow571
open SimpleGraph Filter Asymptotics

abbrev Mon (I : Type) (D : ℕ) := I → Fin (D+1)
noncomputable def coordEval {I E O K : Type} [Fintype I] [Fintype E] [Field K]
    (c : O → Mon I (Fintype.card E) → K) (x : I → K) (o : O) : K := by
  classical exact ∑ m, c o m * ∏ i, x i ^ ((m i).val)

/-- The abstract interpolation grid statement. Rows are edge constraints, with coordinate
projections from `V` for their input, output, and the requested `t` scalars. -/
def GridPrinciple : Prop := ∀ {t : ℕ} {I O E V P : Type}
    [Fintype I] [Fintype O] [Fintype E] [Fintype V] [Fintype P],
    Fintype.card V + 1 < t + Fintype.card O * Fintype.card E →
    ∀ (inp : P → E → I → V) (out : P → E → O → V) (proj : P → Fin t → V),
    ∃ B N : ℕ, ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K],
      N ≤ Fintype.card K → ∃ c : O → Mon I (Fintype.card E) → K, ∀ S : Finset K,
        (∀ z : Fin t → K, Function.Injective z → (∀ i, z i ∈ S) →
          ∃ p : P, ∃ y : V → K, (∀ i, y (proj p i) = z i) ∧
            Function.Injective (fun e i => y (inp p e i)) ∧
            ∀ e o, coordEval (E := E) c (fun i => y (inp p e i)) o = y (out p e o)) → S.card ≤ B

abbrev Old (r a : ℕ) := Fin r ⊕ Fin a
abbrev PowV (r a L : ℕ) := Fin r ⊕ (Fin L × Fin a)
def petal {r a L : ℕ} (j : Fin L) : Old r a → PowV r a L :=
  Sum.elim Sum.inl (fun x => Sum.inr (j,x))

def power {r a b : ℕ} (l u : Fin b → Old r a) (L : ℕ) : SimpleGraph (PowV r a L) :=
  SimpleGraph.fromEdgeSet (Set.range fun ij : Fin L × Fin b => s(petal ij.1 (l ij.2), petal ij.1 (u ij.2)))

def Valid {r a b : ℕ} (l u : Fin b → Old r a) : Prop :=
  (∀ e, l e ≠ u e) ∧ Function.Injective (fun e => s(l e, u e)) ∧
    ∀ e, (∃ x, l e = .inr x) ∨ ∃ x, u e = .inr x

abbrev Vec (b : ℕ) (K : Type) := Fin b → K
abbrev HostV (a s : ℕ) (K : Type) := (Vec (s+a) K) ⊕ (Vec (s+a) K)

def host {a s : ℕ} {K : Type} (f : Vec (s+a) K → Vec s K → Vec a K) : SimpleGraph (HostV a s K) where
  Adj v w := match v, w with
    | Sum.inl x, Sum.inr y | Sum.inr y, Sum.inl x => f x (fun i => y (i.castAdd a)) = fun o => y (o.natAdd s)
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

/-- All sufficiently large fields admit hosts without a given disjoint power. -/
def Safe {r a s : ℕ} (l u : Fin (s+a) → Old r a) (L N : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [Algebra (ZMod 2) K], N ≤ Fintype.card K →
    ∃ f : Vec (s+a) K → Vec s K → Vec a K, (power l u L).Free (host f)

/-- The extremal lower bound in the asymptotics notation of the specification. -/
def Lower {r a s : ℕ} (l u : Fin (s+a) → Old r a) (L : ℕ) : Prop :=
  (fun n : ℕ => (n:ℝ) ^ (2 - (a:ℝ) / ((s+a:ℕ):ℝ))) =O[atTop]
    (fun n : ℕ => (extremalNumber n (power l u L) : ℝ))

end RootPow571
