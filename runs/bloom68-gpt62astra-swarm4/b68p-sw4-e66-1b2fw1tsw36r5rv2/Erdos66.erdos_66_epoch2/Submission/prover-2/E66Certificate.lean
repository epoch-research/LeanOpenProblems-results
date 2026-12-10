import FormalConjecturesUtil

/-! Deterministic input for the final sparse-key thinning step. -/
noncomputable section
open Filter Finset
open scoped Topology
namespace E66Certificate

/-- All randomness except the final correlated thinning coins has already been fixed. -/
structure Host where
  carrier : Set ℕ
  key : ℕ → ℕ
  bias : ℕ → unitInterval

/-- Unordered off-diagonal representations, indexed by their smaller endpoint. -/
def Host.pool (h : Host) (n : ℕ) : Finset ℕ := by
  classical exact (range (n+1)).filter (fun a ↦ a < n - a ∧ a ∈ h.carrier ∧ n - a ∈ h.carrier)

/-- The two queried coins. Order by the smaller original site, not the coin id. -/
def Host.edge (h : Host) (n a : ℕ) : ℕ × ℕ := (h.key a, h.key (n-a))

def Host.support (h : Host) (n a : ℕ) : Finset ℕ := {h.key a, h.key (n-a)}

def Host.mass (h : Host) (n : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ a ∈ s, (h.bias (h.key a) : ℝ) * (h.bias (h.key (n-a)) : ℝ)

def band (t : ℕ) := Ico (2^t) (2^(t+1))

/-- At each `n`, one matching of the intended main-contribution pairs, two sparse error families
(near collisions and older tails may have very different overlap bounds), and a small raw-count
remainder (which may include coin loops). Covers, not disjoint partitions, suffice. -/
structure Parts (h : Host) where
  good : ℕ → Finset ℕ
  bad : Fin 2 → ℕ → Finset ℕ
  rare : ℕ → Finset ℕ
  good_sub : ∀ n, good n ⊆ h.pool n
  cover : ∀ n, h.pool n ⊆ good n ∪ bad 0 n ∪ bad 1 n ∪ rare n
  good_noLoop : ∀ n, ∀ a ∈ good n, h.key a ≠ h.key (n-a)
  match_good : ∀ n, (good n : Set ℕ).PairwiseDisjoint (h.support n)
  bad_noLoop : ∀ i n, ∀ a ∈ bad i n, h.key a ≠ h.key (n-a)

/-- A concrete upper bound on maximum dependency degree (including the record itself). -/
def overlap (h : Host) (n : ℕ) (s : Finset ℕ) (a : ℕ) : ℕ :=
  (s.filter fun b ↦ ¬ Disjoint (h.support n a) (h.support n b)).card

def profiles (h : Host) (P : Parts h) (t : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (band t).image (fun n ↦ (P.good n).image (h.edge n))

/-- A deterministic sufficient certificate. The sparsity test `exp(-K*D)` is supplied separately
for the two error sources. Unrestricted real `K` (rather than a hardcoded constant) permits an
arbitrarily small chosen error tolerance. Logs are natural, the dyadic index is an integer. -/
structure Bounds (h : Host) (P : Parts h) (c : ℝ) where
  main_mass : Tendsto (fun n ↦ h.mass n (P.good n) / Real.log n) atTop (𝓝 c)
  negligible : Tendsto (fun n ↦ ((P.rare n).card : ℝ) / Real.log n) atTop (𝓝 0)
  compressed : ∀ δ > (0:ℝ), ∀ᶠ t : ℕ in atTop, ((profiles h P t).card : ℝ) ≤ Real.exp (δ*t)
  D : Fin 2 → ℕ → ℕ
  D_pos : ∀ i t, 0 < D i t
  D_small : ∀ i, ∀ᶠ t : ℕ in atTop, D i t ≤ t
  bounded_bad_degree : ∀ i, ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t, ∀ a ∈ P.bad i n,
    overlap h n (P.bad i n) a ≤ D i t
  tiny : ∀ i, ∀ K > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ n ∈ band t,
    h.mass n (P.bad i n) ≤ (t:ℝ) * Real.exp (-K * D i t)

end E66Certificate
