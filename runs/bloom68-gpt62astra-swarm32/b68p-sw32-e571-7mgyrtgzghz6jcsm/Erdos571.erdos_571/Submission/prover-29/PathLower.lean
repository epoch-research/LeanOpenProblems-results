import FormalConjecturesUtil

/-!
# Many simple paths under a minimum degree condition

We count paths as injective tuples together with all the consecutive adjacencies,
so a path and its reversal are counted separately. The argument extends each
existing path by any unused neighbour of its final vertex.
-/

namespace Erdos571.PathCount
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

/-- All simple, ordered paths of length `m` starting in the set `W`. -/
def simplePathsFrom (G : SimpleGraph V) (W : Finset V) (m : ℕ) : Finset (Fin (m + 1) → V) :=
  univ.filter (fun p ↦ p 0 ∈ W ∧ (∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) ∧ Function.Injective p)

@[simp] theorem mem_simplePathsFrom (G : SimpleGraph V) (W : Finset V) (m : ℕ) (p : Fin (m+1) → V) :
    p ∈ simplePathsFrom G W m ↔ p 0 ∈ W ∧ (∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) ∧
      Function.Injective p := mem_filter_univ _

/-- All simple, ordered paths of length `m`. -/
def simplePathSet (G : SimpleGraph V) (m : ℕ) : Finset (Fin (m+1) → V) :=
  univ.filter (fun p ↦ (∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) ∧ Function.Injective p)

@[simp] theorem mem_simplePathSet (G : SimpleGraph V) (m : ℕ) (p : Fin (m+1) → V) :
    p ∈ simplePathSet G m ↔ (∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) ∧ Function.Injective p :=
  mem_filter_univ _

@[simp] theorem simplePathsFrom_univ (G : SimpleGraph V) (m : ℕ) :
    simplePathsFrom G univ m = simplePathSet G m := by ext; simp

private theorem card_zero_paths (G : SimpleGraph V) (W : Finset V) :
    W.card ≤ (simplePathsFrom G W 0).card := by
  apply card_le_card_of_injOn (fun v (_ : Fin 1) ↦ v)
  · intro v hv
    exact (mem_simplePathsFrom ..).2 ⟨hv, Fin.elim0, fun i j _ ↦ Fin.ext (by omega)⟩
  · intro a _ b _ h
    exact congrFun h 0

private theorem snoc_mem {G : SimpleGraph V} {W : Finset V} {m : ℕ}
    {p : Fin (m + 1) → V} (hp : p ∈ simplePathsFrom G W m) {v : V}
    (hadj : G.Adj (p (Fin.last m)) v) (hv : v ∉ univ.image p) :
    Fin.snoc p v ∈ simplePathsFrom G W (m+1) := by
  obtain ⟨h0, hw, hI⟩ := (mem_simplePathsFrom ..).1 hp
  apply (mem_simplePathsFrom ..).2
  refine ⟨?_, ?_, Fin.snoc_injective_iff.2 ⟨hI, ?_⟩⟩
  · change @Fin.snoc (m+1) (fun _ ↦ V) p v (0 : Fin (m+1)).castSucc ∈ W
    simpa using h0
  · intro i
    cases i using Fin.lastCases with
    | last => simpa using hadj
    | cast i => simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hw i
  · simpa using hv

private theorem card_extend {G : SimpleGraph V} {W : Finset V} {m d : ℕ}
    (hdeg : ∀ v, d ≤ G.degree v) :
    (simplePathsFrom G W m).card * (d - (m+1)) ≤ (simplePathsFrom G W (m+1)).card := by
  let P := simplePathsFrom G W m
  let choices (p : Fin (m+1) → V) := G.neighborFinset (p (Fin.last m)) \ univ.image p
  have hC (p : Fin (m+1) → V) : d - (m+1) ≤ (choices p).card := by
    simp only [choices, card_sdiff, card_neighborFinset_eq_degree]
    have h1 := card_le_card (inter_subset_left (s₁ := univ.image p) (s₂ := G.neighborFinset (p (Fin.last m))))
    have h2 : (univ.image p).card ≤ m + 1 := by simpa using card_image_le (s := univ) (f := p)
    have := hdeg (p (Fin.last m))
    omega
  calc
    _ = ∑ _ ∈ P, (d - (m+1)) := by simp [P]
    _ ≤ ∑ p ∈ P, (choices p).card := sum_le_sum (fun p _ ↦ hC p)
    _ = (P.sigma choices).card := (card_sigma ..).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun z ↦ Fin.snoc z.1 z.2)
      · intro z hz
        obtain ⟨hp,hv₀⟩ := mem_sigma.mp hz
        obtain ⟨hadj,hv⟩ := mem_sdiff.mp hv₀
        exact snoc_mem hp ((G.mem_neighborFinset ..).mp hadj) hv
      · rintro ⟨p,v⟩ _ ⟨q,w⟩ _ heq
        obtain ⟨rfl,rfl⟩ := Fin.snoc_injective2 (α := fun _ ↦ V) heq
        rfl

/-- The greedy estimate before simplifying the numerical density factor. -/
theorem lower_card_simplePathsFrom (G : SimpleGraph V) (W : Finset V) (d m : ℕ)
    (hdeg : ∀ v, d ≤ G.degree v) :
    W.card * (d - m) ^ m ≤ (simplePathsFrom G W m).card := by
  induction m with
  | zero => simpa using card_zero_paths G W
  | succ m ih =>
    calc
      _ = (W.card * (d - (m+1)) ^ m) * (d - (m+1)) := by rw [pow_succ, mul_assoc]
      _ ≤ (simplePathsFrom G W m).card * (d - (m+1)) := by
        apply Nat.mul_le_mul_right
        apply le_trans _ ih
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := card_extend hdeg

/-- Baseline path lower bound with a prescribed set of possible starting vertices. -/
theorem initial_path_lower_from (G : SimpleGraph V) (W : Finset V) (m d : ℕ)
    (hm : 2 * m ≤ d) (hdeg : ∀ v, d ≤ G.degree v) :
    W.card * d ^ m ≤ 2 ^ m * (simplePathsFrom G W m).card := by
  have hh : d ≤ 2 * (d - m) := by omega
  calc
    _ ≤ W.card * (2 * (d - m)) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
    _ = 2 ^ m * (W.card * (d - m) ^ m) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (lower_card_simplePathsFrom G W d m hdeg)

/-- At minimum degree `d ≥ 2m` an `n`-vertex graph has at least `n * (d/2)^m`
ordered simple paths of length `m`. The estimate is stated without division. -/
theorem initial_path_lower (G : SimpleGraph V) (m d : ℕ)
    (hm : 2 * m ≤ d) (hdeg : ∀ v, d ≤ G.degree v) :
    Fintype.card V * d ^ m ≤ 2 ^ m * (simplePathSet G m).card := by
  simpa using initial_path_lower_from G univ m d hm hdeg

end
end Erdos571.PathCount
