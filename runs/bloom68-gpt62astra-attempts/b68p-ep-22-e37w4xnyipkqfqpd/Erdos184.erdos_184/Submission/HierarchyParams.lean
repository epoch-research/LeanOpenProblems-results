import Submission.Basic

/-! # Scale and output definitions for the dense hierarchy -/
namespace EG.Hierarchy
noncomputable section
open Finset
open scoped BigOperators

def logOrder (n : ℕ) : ℝ := Real.log (2*(n:ℝ))
def cutoff (n : ℕ) (L : ℝ) : ℝ := n / L^12
def kappa (L : ℝ) : ℝ := 1 / L^50
def beta (L : ℝ) : ℝ := 1 / L^40
def eta : ℝ := 1 / 20^20
def listSize (L : ℝ) : ℕ := ⌈L^3⌉₊
def listCap (L : ℝ) : ℕ := ⌈L^60⌉₊
def scale (L : ℝ) : ℕ → ℕ
  | 0 => ⌈L^3000⌉₊
  | j+1 => (scale L j)^20
def degreeCap (L : ℝ) (s : ℕ) : ℕ := ⌈(s:ℝ)*L^80⌉₊

def loss (n : ℕ) (L : ℝ) (J : ℕ) : ℝ :=
  cutoff n L + (2*n*kappa L + 2*scale L J)*(Nat.log 2 n : ℝ) + 2*n*beta L

/-- Purely numerical side conditions. None depend on the graph or any region. -/
structure Bounds (n : ℕ) (L : ℝ) (J : ℕ) : Prop where
  log_ge : 2 ≤ L
  top : (scale L J : ℝ) ≤ (n:ℝ)^(1/10:ℝ)
  exceptions : ((J:ℝ)+1)*(kappa L + beta L)*n ≤ cutoff n L
  saturation : 6*(listSize L:ℝ) ≤ listCap L * beta L
  crossing : 3*((J:ℝ)+1)*n ≤ (cutoff n L * beta L)*L^80
  unlisted : 6*(listSize L:ℝ) ≤ beta L * L^80
  density : ((J:ℝ)+1)*loss n L J + n*eta^J ≤ n / L^6

variable {V : Type*} [DecidableEq V]

/-- One parent with its *listed* exterior and its compressed robust children.
Only listed vertices require lists, and only children require the residual
boundary control. No property of edges outside the original `S` is used. -/
structure Cluster (E : Edges V) (S : Finset V) (L : ℝ) where
  C : Finset V
  Y : Finset V
  kids : Finset (Finset V)
  list : V → Finset V
  s : ℕ
  parent_sub : C ⊆ S
  parent_large : cutoff S.card L ≤ sz C
  scale_lo : L^3000 ≤ (s:ℝ)
  scale_hi : (s:ℝ)^20 ≤ (S.card:ℝ)^(1/10:ℝ)
  parent_cut : Cut E C (kappa L) s
  listed_sub : Y ⊆ S \ C
  listed_size : sz Y ≤ 2 * sz C
  neighbors : ∀ y ∈ Y, list y ⊆ nb E C y
  list_card : ∀ y ∈ Y, (list y).card = listSize L
  congestion : ∀ c ∈ C, (Y.filter fun y => c ∈ list y).card ≤ listCap L
  disj : (kids : Set (Finset V)).PairwiseDisjoint id
  child_sub : ∀ K ∈ kids, K ⊆ C
  child_large : ∀ K ∈ kids, cutoff S.card L ≤ sz K
  child_cut : ∀ K ∈ kids, Cut E K (kappa L) ((s:ℝ)^20)
  mass : eta * sz C ≤ ∑ K ∈ kids, sz K
  inside_deg : ∀ x ∈ kids.biUnion id, (nb E (S \ (C ∪ Y)) x).card ≤ degreeCap L s
  outside_deg : ∀ y ∈ S \ (C ∪ Y), (nb E (kids.biUnion id) y).card ≤ degreeCap L s

end
end EG.Hierarchy
