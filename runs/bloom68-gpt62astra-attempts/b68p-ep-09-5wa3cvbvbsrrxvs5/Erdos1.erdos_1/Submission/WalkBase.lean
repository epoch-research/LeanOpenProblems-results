import FormalConjecturesUtil

/-!
# A stopped-walk construction of sum-distinct sets

The walk has two level-changing edges out of each live state, with success at
level one. The integer encoding adds a serial edge to the next index and two
failure slots. With `T = 2^h` copies of each ordinary edge, this gives radix
`B = 2*T + 3`. Feeding success back to the root lets the small probability
of failure determine the size of the weights.

* `HighChance` constructs walks with arbitrarily small failure probability.
* `Potential` solves the backward recurrence with integer potentials and
  estimates the normalized cost as the radix tends to infinity.
* `Carry` converts a scalar relation to a conserved integer flow. `Flow`
  orders the states to show (up to sign) that this flow is nonnegative.
  Failure slots must then carry zero. Counting the level changes shows that
  the flow at the root, and hence everywhere, vanishes.
* `BinarySet` expands the bounded digits of this encoding into binary weights
  and takes absolute values to obtain a finset of positive naturals.
-/

namespace E1

/-- Ordered states 0,...,k-1; k is success (fed back to 0), k+1 failure. -/
structure Walk where
  k : ℕ
  hk : 0 < k
  pos : ℕ → ℕ
  neg : ℕ → ℕ
  pos_later : ∀ i < k, i + 1 < pos i
  neg_later : ∀ i < k, i + 1 < neg i
  pos_bound : ∀ i < k, pos i ≤ k + 1
  neg_bound : ∀ i < k, neg i ≤ k + 1
  level : ℕ → ℤ
  level_root : level 0 = 0
  level_win : level k = 1
  level_pos : ∀ i < k, pos i ≤ k → level (pos i) = level i + 1
  level_neg : ∀ i < k, neg i ≤ k → level (neg i) = level i - 1

/-- Unperturbed success probabilities. -/
structure Chance (W : Walk) where
  val : ℕ → ℝ
  win : val W.k = 1
  lose : val (W.k + 1) = 0
  bounds : ∀ i ≤ W.k + 1, 0 ≤ val i ∧ val i ≤ 1
  avg : ∀ i < W.k, val i = (val (W.pos i) + val (W.neg i)) / 2

def T (h : ℕ) : ℤ := 2 ^ h
def B (h : ℕ) : ℤ := 2 * T h + 3

def hit (W : Walk) (j r : ℕ) : ℤ :=
  if j = W.k + 1 then 0 else if (if j = W.k then 0 else j) = r then 1 else 0

def raw (W : Walk) (z v : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range W.k,
    ((v i + z i) * (hit W (W.pos i) r - hit W i r) + v i * (hit W (W.neg i) r - hit W i r))

def col (W : Walk) (h i r : ℕ) : ℤ :=
  B h * hit W i r - T h * hit W (W.pos i) r - T h * hit W (W.neg i) r - hit W (i+1) r

structure Pot (W : Walk) (h : ℕ) where
  K : ℕ → ℤ
  C : ℕ
  M : ℕ
  Cpos : 0 < C
  Mpos : 0 < M
  root : K 0 = C
  win : K W.k = C
  lose : K (W.k + 1) = 0
  bounds : ∀ i ≤ W.k + 1, 0 ≤ K i ∧ K i ≤ (C : ℤ)
  eqn : ∀ i < W.k, B h * K i - T h * K (W.pos i) - T h * K (W.neg i) - K (i+1) =
    if i = 0 then (M : ℤ) else 0
  radix : ∀ i, 0 < i → i < W.k → ∃ a : ℤ, K i = B h ^ (i-1) * (1 + B h * a)
  Cpow : (C : ℤ) = B h ^ (W.k-1)

def low {W : Walk} {h : ℕ} (P : Pot W h) (i : ℕ) : ℤ :=
  (P.M : ℤ) + P.K (W.pos i) - P.K i

def pair {W : Walk} {h : ℕ} (P : Pot W h) (i : ℕ) : ℤ :=
  P.K (W.pos i) + P.K (W.neg i) - 2 * P.K i

end E1
