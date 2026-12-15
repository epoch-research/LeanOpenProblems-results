import FormalConjecturesUtil
import Submission.HypercubeDecomp

/-!
# Hatami's Hypercube Hölder Inequality and Bipartite Sidorenko Bounds

This module formalizes Hamed Hatami's weak-Hölder / norm inequality for hypercubes `Qₖ`
(*Graph norms and Sidorenko's conjecture*, Israel J. Math. 175 (2010), 125–150, Claim 2.10 and
Theorem 2.6) in purely finite-sum form over `ℝ`, together with its combinatorial consequences:

1. Oriented bipartite edge set `cubeEdges k` of `hypercube k` between `W₀ k` and `W₁ k`, of exact
   cardinality `k * 2 ^ (k - 1)` (`card_cubeEdges`).
2. Bipartite homomorphism densities `bipEdgeDensity`, `cubeHomDensity`, and `cubeHomDensitySub`
   over `BipAssignment k α β`.
3. Hatami's integer-power hypercube Hölder inequality `hatami_cube_holder` (`Claim 2.10`).
4. Subgraph norm monotonicity `cubeHomDensity_subgraph_le`, bipartite Sidorenko inequality
   `cubeHomDensity_ge_pow`, and dimension monotonicity `cubeHomDensity_monotone`.
5. Non-injective homomorphism counting bound and existence of bipartite copies
   `exists_copy_hypercube_of_bipDensity` (plus greedy vertex-disjoint packing).
-/

namespace Erdos181

open SimpleGraph
open scoped BigOperators

/- Section 1: Oriented Bipartite Edges of the Hypercube -/

/-- Oriented edges of `hypercube k` directed from the even-parity class `W₀ k`
to the odd-parity class `W₁ k`. -/
def cubeEdges (k : ℕ) : Finset ((Fin k → Bool) × (Fin k → Bool)) :=
  (W₀ k ×ˢ W₁ k).filter (fun e ↦ (hypercube k).Adj e.1 e.2)

theorem mem_cubeEdges_iff {k : ℕ} {e : (Fin k → Bool) × (Fin k → Bool)} :
    e ∈ cubeEdges k ↔ e.1 ∈ W₀ k ∧ e.2 ∈ W₁ k ∧ (hypercube k).Adj e.1 e.2 := by
  simp only [cubeEdges, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem mem_W₀_of_mem_cubeEdges {k : ℕ} {e : (Fin k → Bool) × (Fin k → Bool)}
    (he : e ∈ cubeEdges k) : e.1 ∈ W₀ k :=
  (mem_cubeEdges_iff.mp he).1

theorem mem_W₁_of_mem_cubeEdges {k : ℕ} {e : (Fin k → Bool) × (Fin k → Bool)}
    (he : e ∈ cubeEdges k) : e.2 ∈ W₁ k :=
  (mem_cubeEdges_iff.mp he).2.1

theorem adj_of_mem_cubeEdges {k : ℕ} {e : (Fin k → Bool) × (Fin k → Bool)}
    (he : e ∈ cubeEdges k) : (hypercube k).Adj e.1 e.2 :=
  (mem_cubeEdges_iff.mp he).2.2

theorem mem_W₁_iff_not_mem_W₀ {k : ℕ} {x : Fin k → Bool} :
    x ∈ W₁ k ↔ x ∉ W₀ k := by
  simp only [W₀, W₁, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem mem_W₀_iff_not_mem_W₁ {k : ℕ} {x : Fin k → Bool} :
    x ∈ W₀ k ↔ x ∉ W₁ k := by
  simp only [W₀, W₁, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem flipBit_mem_W₁_of_mem_W₀ {k : ℕ} (i : Fin k) {u : Fin k → Bool}
    (hu : u ∈ W₀ k) : flipBit i u ∈ W₁ k := by
  simp only [W₀, W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  rw [hammingWeight_flipBit_mod_two]
  omega

theorem flipBit_mem_W₀_of_mem_W₁ {k : ℕ} (i : Fin k) {v : Fin k → Bool}
    (hv : v ∈ W₁ k) : flipBit i v ∈ W₀ k := by
  simp only [W₀, W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  rw [hammingWeight_flipBit_mod_two]
  omega

theorem mem_W₁_of_adj_of_mem_W₀ {k : ℕ} {u v : Fin k → Bool}
    (hu : u ∈ W₀ k) (hadj : (hypercube k).Adj u v) : v ∈ W₁ k := by
  rcases hypercube_adj_iff_exists_flipBit.mp hadj with ⟨i, rfl⟩
  exact flipBit_mem_W₁_of_mem_W₀ i hu

theorem mem_W₀_of_adj_of_mem_W₁ {k : ℕ} {u v : Fin k → Bool}
    (hv : v ∈ W₁ k) (hadj : (hypercube k).Adj u v) : u ∈ W₀ k := by
  rcases hypercube_adj_iff_exists_flipBit.mp hadj.symm with ⟨i, rfl⟩
  exact flipBit_mem_W₀_of_mem_W₁ i hv

/-- Exact cardinality of `cubeEdges k`: each of the `2 ^ (k - 1)` vertices in `W₀ k` has
`k` incident edges into `W₁ k`. -/
theorem card_cubeEdges {k : ℕ} (hk : 1 ≤ k) : (cubeEdges k).card = k * 2 ^ (k - 1) := by
  have hbij : (W₀ k ×ˢ (Finset.univ : Finset (Fin k))).card = (cubeEdges k).card := by
    refine Finset.card_bij (fun p _ ↦ (p.1, flipBit p.2 p.1)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hu, _⟩
      exact mem_cubeEdges_iff.mpr
        ⟨hu, flipBit_mem_W₁_of_mem_W₀ p.2 hu, hypercube_adj_flipBit p.2 p.1⟩
    · intro p₁ _ p₂ _ hEq
      have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hEq).1
      have h2 : flipBit p₁.2 p₁.1 = flipBit p₂.2 p₂.1 := (Prod.mk.inj hEq).2
      rw [h1] at h2
      exact Prod.ext h1 (flipBit_injective_index p₂.1 h2)
    · rintro ⟨u, v⟩ he
      rcases mem_cubeEdges_iff.mp he with ⟨hu, _, hadj⟩
      rcases hypercube_adj_iff_exists_flipBit.mp hadj with ⟨i, hi⟩
      exact ⟨(u, i), Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩, Prod.ext rfl hi.symm⟩
  rw [← hbij, Finset.card_product, card_W₀ hk, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

theorem cubeEdges_nonempty {k : ℕ} (hk : 1 ≤ k) : (cubeEdges k).Nonempty := by
  rw [← Finset.card_pos, card_cubeEdges hk]
  exact Nat.mul_pos hk (Nat.pos_of_ne_zero (by positivity))

/-- Every `u ∈ W₀ k` is the first endpoint of exactly `k` edges in `cubeEdges k`. -/
theorem card_cubeEdges_fst_eq {k : ℕ} {u : Fin k → Bool} (hu : u ∈ W₀ k) :
    ((cubeEdges k).filter (fun e ↦ e.1 = u)).card = k := by
  have hbij : (Finset.univ : Finset (Fin k)).card =
      ((cubeEdges k).filter (fun e ↦ e.1 = u)).card := by
    refine Finset.card_bij (fun i _ ↦ (u, flipBit i u)) ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr
        ⟨mem_cubeEdges_iff.mpr ⟨hu, flipBit_mem_W₁_of_mem_W₀ i hu, hypercube_adj_flipBit i u⟩, rfl⟩
    · intro i₁ _ i₂ _ hEq
      exact flipBit_injective_index u (congrArg Prod.snd hEq)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he_mem, rfl⟩
      rcases hypercube_adj_iff_exists_flipBit.mp (adj_of_mem_cubeEdges he_mem) with ⟨i, hEq⟩
      exact ⟨i, Finset.mem_univ i, Prod.ext rfl hEq.symm⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- Every `v ∈ W₁ k` is the second endpoint of exactly `k` edges in `cubeEdges k`. -/
theorem card_cubeEdges_snd_eq {k : ℕ} {v : Fin k → Bool} (hv : v ∈ W₁ k) :
    ((cubeEdges k).filter (fun e ↦ e.2 = v)).card = k := by
  have hbij : (Finset.univ : Finset (Fin k)).card =
      ((cubeEdges k).filter (fun e ↦ e.2 = v)).card := by
    refine Finset.card_bij (fun i _ ↦ (flipBit i v, v)) ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr
        ⟨mem_cubeEdges_iff.mpr
          ⟨flipBit_mem_W₀_of_mem_W₁ i hv, hv, (hypercube_adj_flipBit i v).symm⟩, rfl⟩
    · intro i₁ _ i₂ _ hEq
      exact flipBit_injective_index v (congrArg Prod.fst hEq)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨he_mem, rfl⟩
      rcases hypercube_adj_iff_exists_flipBit.mp (adj_of_mem_cubeEdges he_mem).symm with ⟨i, hEq⟩
      exact ⟨i, Finset.mem_univ i, Prod.ext hEq.symm rfl⟩
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/- Section 2: Prefix/Suffix Coordinate Operations (`Fin.cons`, `cons2`, `mk2`) -/

/-- Wrapper around `Fin.cons` specialized to homogeneous boolean vectors. -/
def consBool {d : ℕ} (b : Bool) (u : Fin d → Bool) : Fin (d + 1) → Bool :=
  @Fin.cons d (fun _ ↦ Bool) b u

@[simp]
theorem consBool_zero {d : ℕ} (b : Bool) (u : Fin d → Bool) :
    consBool b u 0 = b := rfl

@[simp]
theorem consBool_succ {d : ℕ} (b : Bool) (u : Fin d → Bool) (i : Fin d) :
    consBool b u i.succ = u i := rfl

@[simp]
theorem tail_consBool {d : ℕ} (b : Bool) (u : Fin d → Bool) :
    Fin.tail (consBool b u) = u := by
  ext i
  rfl

@[simp]
theorem consBool_self_tail {d : ℕ} (x : Fin (d + 1) → Bool) :
    consBool (x 0) (Fin.tail x) = x :=
  Fin.cons_self_tail x

theorem consBool_injective2 {d : ℕ} {b₁ b₂ : Bool} {u₁ u₂ : Fin d → Bool} :
    consBool b₁ u₁ = consBool b₂ u₂ ↔ b₁ = b₂ ∧ u₁ = u₂ := by
  constructor
  · intro h
    exact ⟨congrFun h 0, by simpa using congrArg Fin.tail h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem hammingWeight_cons {d : ℕ} (b : Bool) (u : Fin d → Bool) :
    hammingWeight (consBool b u) = (if b then 1 else 0) + hammingWeight u := by
  unfold hammingWeight
  have hsplit : ({j : Fin (d + 1) | consBool b u j = true} : Finset (Fin (d + 1))) =
      (if b then {0} else ∅) ∪
      (({i : Fin d | u i = true} : Finset (Fin d)).map ⟨Fin.succ, Fin.succ_injective d⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
    refine Fin.cases ?_ ?_ j
    · cases b <;> simp
    · intro i
      cases b <;> simp [Fin.succ_ne_zero]
  have hdisj : Disjoint (if b then ({0} : Finset (Fin (d + 1))) else ∅)
      (({i : Fin d | u i = true} : Finset (Fin d)).map ⟨Fin.succ, Fin.succ_injective d⟩) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_map.mp hj2 with ⟨i, _, rfl⟩
    cases b <;> simp [Fin.succ_ne_zero] at hj1
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  cases b <;> simp

theorem cons_false_mem_W₀_iff {d : ℕ} {u : Fin d → Bool} :
    consBool false u ∈ W₀ (d + 1) ↔ u ∈ W₀ d := by
  simp only [W₀, Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight_cons,
    Bool.false_eq_true, ↓reduceIte, zero_add]

theorem cons_false_mem_W₁_iff {d : ℕ} {u : Fin d → Bool} :
    consBool false u ∈ W₁ (d + 1) ↔ u ∈ W₁ d := by
  simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight_cons,
    Bool.false_eq_true, ↓reduceIte, zero_add]

theorem cons_true_mem_W₀_iff {d : ℕ} {u : Fin d → Bool} :
    consBool true u ∈ W₀ (d + 1) ↔ u ∈ W₁ d := by
  simp only [W₀, W₁, Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight_cons, ↓reduceIte]
  omega

theorem cons_true_mem_W₁_iff {d : ℕ} {u : Fin d → Bool} :
    consBool true u ∈ W₁ (d + 1) ↔ u ∈ W₀ d := by
  simp only [W₀, W₁, Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight_cons, ↓reduceIte]
  omega

theorem flipBit_zero_cons {d : ℕ} (b : Bool) (u : Fin d → Bool) :
    flipBit (0 : Fin (d + 1)) (consBool b u) = consBool (!b) u := by
  ext j
  refine Fin.cases ?_ ?_ j
  · simp [flipBit]
  · intro i
    rw [flipBit_ne _ (Fin.succ_ne_zero i)]
    simp

theorem flipBit_succ_cons {d : ℕ} (i : Fin d) (b : Bool) (u : Fin d → Bool) :
    flipBit i.succ (consBool b u) = consBool b (flipBit i u) := by
  ext j
  refine Fin.cases ?_ ?_ j
  · rw [flipBit_ne _ (Fin.succ_ne_zero i).symm]
    simp
  · intro i'
    by_cases h : i' = i
    · subst h; simp [flipBit]
    · have hsucc : i'.succ ≠ i.succ := fun hEq ↦ h (Fin.succ_injective d hEq)
      rw [flipBit_ne _ hsucc, consBool_succ, consBool_succ, flipBit_ne _ h]

theorem hypercube_adj_cons_iff {d : ℕ} {b₁ b₂ : Bool} {u₁ u₂ : Fin d → Bool} :
    (hypercube (d + 1)).Adj (consBool b₁ u₁) (consBool b₂ u₂) ↔
      (b₂ = !b₁ ∧ u₂ = u₁) ∨ (b₂ = b₁ ∧ (hypercube d).Adj u₁ u₂) := by
  rw [hypercube_adj_iff_exists_flipBit]
  constructor
  · rintro ⟨j, hj⟩
    refine Fin.cases ?_ ?_ j hj
    · intro h0
      rw [flipBit_zero_cons, consBool_injective2] at h0
      exact Or.inl h0
    · intro i hi
      rw [flipBit_succ_cons, consBool_injective2] at hi
      exact Or.inr ⟨hi.1, hypercube_adj_iff_exists_flipBit.mpr ⟨i, hi.2⟩⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, hadj⟩)
    · rw [h1, h2]
      exact ⟨0, (flipBit_zero_cons b₁ u₁).symm⟩
    · rw [h1]
      rcases hypercube_adj_iff_exists_flipBit.mp hadj with ⟨i, rfl⟩
      exact ⟨i.succ, (flipBit_succ_cons i b₁ u₁).symm⟩

/-- Explicit 2-bit vector constructor on `Fin 2 → Bool`. -/
def mk2 (b₀ b₁ : Bool) : Fin 2 → Bool :=
  consBool b₀ (consBool b₁ Fin.elim0)

@[simp]
theorem mk2_zero (b₀ b₁ : Bool) : mk2 b₀ b₁ 0 = b₀ := rfl

@[simp]
theorem mk2_one (b₀ b₁ : Bool) : mk2 b₀ b₁ 1 = b₁ := rfl

theorem mk2_eta (s : Fin 2 → Bool) : mk2 (s 0) (s 1) = s := by
  ext i
  fin_cases i <;> rfl

theorem W₀_two_eq : W₀ 2 = {mk2 false false, mk2 true true} := by
  ext s
  rw [← mk2_eta s]
  cases s 0 <;> cases s 1 <;> decide

theorem W₁_two_eq : W₁ 2 = {mk2 false true, mk2 true false} := by
  ext s
  rw [← mk2_eta s]
  cases s 0 <;> cases s 1 <;> decide

theorem cubeEdges_two_eq : cubeEdges 2 = W₀ 2 ×ˢ W₁ 2 := by
  ext ⟨s, t⟩
  rw [← mk2_eta s, ← mk2_eta t]
  cases s 0 <;> cases s 1 <;> cases t 0 <;> cases t 1 <;> decide

/-- Prepend a 2-bit prefix `s : Fin 2 → Bool` onto `w : Fin m → Bool`. -/
def cons2 {m : ℕ} (s : Fin 2 → Bool) (w : Fin m → Bool) : Fin (m + 2) → Bool :=
  consBool (s 0) (consBool (s 1) w)

/-- Extract the 2-bit prefix of `x : Fin (m + 2) → Bool`. -/
def pfx2 {m : ℕ} (x : Fin (m + 2) → Bool) : Fin 2 → Bool :=
  mk2 (x 0) (Fin.tail x 0)

/-- Extract the `m`-bit tail of `x : Fin (m + 2) → Bool`. -/
def tail2 {m : ℕ} (x : Fin (m + 2) → Bool) : Fin m → Bool :=
  Fin.tail (Fin.tail x)

@[simp]
theorem pfx2_cons2 {m : ℕ} (s : Fin 2 → Bool) (w : Fin m → Bool) :
    pfx2 (cons2 s w) = s := by
  simp [pfx2, cons2, mk2_eta]

@[simp]
theorem tail2_cons2 {m : ℕ} (s : Fin 2 → Bool) (w : Fin m → Bool) :
    tail2 (cons2 s w) = w := by
  simp [tail2, cons2]

@[simp]
theorem cons2_pfx2_tail2 {m : ℕ} (x : Fin (m + 2) → Bool) :
    cons2 (pfx2 x) (tail2 x) = x := by
  simp [cons2, pfx2, tail2]

theorem hammingWeight_cons2 {m : ℕ} (s : Fin 2 → Bool) (w : Fin m → Bool) :
    hammingWeight (cons2 s w) = hammingWeight s + hammingWeight w := by
  have hs : hammingWeight s = (if s 0 = true then 1 else 0) + (if s 1 = true then 1 else 0) := by
    conv_lhs => rw [← mk2_eta s]
    unfold mk2
    rw [hammingWeight_cons, hammingWeight_cons]
    have h0 : hammingWeight (Fin.elim0 : Fin 0 → Bool) = 0 := by simp [hammingWeight]
    rw [h0, Nat.add_zero]
  unfold cons2
  rw [hammingWeight_cons, hammingWeight_cons, hs, Nat.add_assoc]

theorem cons2_mem_W₀_iff {m : ℕ} {s : Fin 2 → Bool} {w : Fin m → Bool} :
    cons2 s w ∈ W₀ (m + 2) ↔ (s ∈ W₀ 2 ∧ w ∈ W₀ m) ∨ (s ∈ W₁ 2 ∧ w ∈ W₁ m) := by
  simp only [W₀, W₁, Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight_cons2]
  omega

theorem cons2_mem_W₁_iff {m : ℕ} {s : Fin 2 → Bool} {w : Fin m → Bool} :
    cons2 s w ∈ W₁ (m + 2) ↔ (s ∈ W₀ 2 ∧ w ∈ W₁ m) ∨ (s ∈ W₁ 2 ∧ w ∈ W₀ m) := by
  simp only [W₀, W₁, Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight_cons2]
  omega

theorem hypercube_adj_cons2_iff {m : ℕ} {s₁ s₂ : Fin 2 → Bool} {w₁ w₂ : Fin m → Bool} :
    (hypercube (m + 2)).Adj (cons2 s₁ w₁) (cons2 s₂ w₂) ↔
      ((hypercube 2).Adj s₁ s₂ ∧ w₂ = w₁) ∨ (s₂ = s₁ ∧ (hypercube m).Adj w₁ w₂) := by
  unfold cons2
  rw [hypercube_adj_cons_iff, hypercube_adj_cons_iff, consBool_injective2]
  have hs_adj : (hypercube 2).Adj s₁ s₂ ↔
      (s₂ 0 = !(s₁ 0) ∧ s₂ 1 = s₁ 1) ∨ (s₂ 0 = s₁ 0 ∧ s₂ 1 = !(s₁ 1)) := by
    rw [← mk2_eta s₁, ← mk2_eta s₂]
    unfold mk2
    rw [hypercube_adj_cons_iff, hypercube_adj_cons_iff, consBool_injective2]
    have h0 : ¬ (hypercube 0).Adj Fin.elim0 Fin.elim0 := (hypercube 0).loopless.irrefl Fin.elim0
    simp only [h0, and_false, or_false, and_true]
    rfl
  have hs_eq : s₂ = s₁ ↔ s₂ 0 = s₁ 0 ∧ s₂ 1 = s₁ 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h0, h1⟩
      rw [← mk2_eta s₁, ← mk2_eta s₂, h0, h1]
  rw [hs_adj, hs_eq]
  tauto

/- Section 3: Parity-Preserving Automorphisms and Edge-Transitivity of `cubeEdges k` -/

theorem hammingWeight_xor_mod_two {k : ℕ} (x d : Fin k → Bool) :
    hammingWeight (fun j ↦ xor (x j) (d j)) % 2 = (hammingWeight x + hammingWeight d) % 2 := by
  generalize hw : hammingWeight d = w
  induction w generalizing d with
  | zero =>
    have hd : d = fun _ ↦ false := by
      ext j
      by_contra hne
      have htrue : d j = true := Bool.eq_true_of_not_eq_false hne
      have hpos : 0 < hammingWeight d := Finset.card_pos.mpr ⟨j, by simp [htrue]⟩
      omega
    subst hd
    simp [hammingWeight]
  | succ m ih =>
    have hpos : 0 < hammingWeight d := by omega
    rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    let d' := flipBit i d
    have hwd' : hammingWeight d' = m := by
      unfold d' hammingWeight
      have hsub : ({j : Fin k | flipBit i d j = true} : Finset (Fin k)) =
          ({j : Fin k | d j = true} : Finset (Fin k)).erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [flipBit_ne d hji, hji]
      have hmem : i ∈ ({j : Fin k | d j = true} : Finset (Fin k)) := by simp [hi]
      have hcard := Finset.card_erase_add_one hmem
      rw [hsub]
      unfold hammingWeight at hw
      omega
    have hflip : (fun j ↦ xor (x j) (d j)) = flipBit i (fun j ↦ xor (x j) (d' j)) := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp only [d', flipBit_same]
        cases x j <;> simp [hi]
      · simp only [d', flipBit_ne _ hji]
    have hih := ih d' hwd'
    rw [hflip, hammingWeight_flipBit_mod_two]
    omega

theorem hammingWeight_comp_perm {k : ℕ} (π : Equiv.Perm (Fin k)) (x : Fin k → Bool) :
    hammingWeight (fun j ↦ x (π j)) = hammingWeight x := by
  unfold hammingWeight
  refine Finset.card_bij (fun j _ ↦ π j) ?_ ?_ ?_
  · intro j hj
    simpa using hj
  · intro j₁ _ j₂ _ hEq
    exact π.injective hEq
  · intro i hi
    refine ⟨π.symm i, ?_, π.apply_symm_apply i⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa using hi

/-- Predicate for parity-preserving hypercube automorphisms. -/
def IsCubeAut (k : ℕ) (σ : Equiv.Perm (Fin k → Bool)) : Prop :=
  (∀ x, x ∈ W₀ k ↔ σ x ∈ W₀ k) ∧
  (∀ x y, (hypercube k).Adj x y ↔ (hypercube k).Adj (σ x) (σ y))

theorem isCubeAut_one (k : ℕ) : IsCubeAut k 1 :=
  ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩

theorem isCubeAut_mul {k : ℕ} {σ τ : Equiv.Perm (Fin k → Bool)}
    (hσ : IsCubeAut k σ) (hτ : IsCubeAut k τ) : IsCubeAut k (σ * τ) :=
  ⟨fun x ↦ (hτ.1 x).trans (hσ.1 (τ x)), fun x y ↦ (hτ.2 x y).trans (hσ.2 (τ x) (τ y))⟩

theorem isCubeAut_inv {k : ℕ} {σ : Equiv.Perm (Fin k → Bool)}
    (hσ : IsCubeAut k σ) : IsCubeAut k σ⁻¹ := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
  · simpa using (hσ.1 (σ⁻¹ x)).symm
  · simpa using (hσ.2 (σ⁻¹ x) (σ⁻¹ y)).symm

theorem isCubeAut_mem_W₁ {k : ℕ} {σ : Equiv.Perm (Fin k → Bool)}
    (hσ : IsCubeAut k σ) {x : Fin k → Bool} :
    x ∈ W₁ k ↔ σ x ∈ W₁ k := by
  rw [mem_W₁_iff_not_mem_W₀, mem_W₁_iff_not_mem_W₀, hσ.1 x]

theorem isCubeAut_mem_cubeEdges {k : ℕ} {σ : Equiv.Perm (Fin k → Bool)}
    (hσ : IsCubeAut k σ) {e : (Fin k → Bool) × (Fin k → Bool)} :
    e ∈ cubeEdges k ↔ (σ e.1, σ e.2) ∈ cubeEdges k := by
  rw [mem_cubeEdges_iff, mem_cubeEdges_iff, hσ.1 e.1, isCubeAut_mem_W₁ hσ, hσ.2 e.1 e.2]

/-- `IsCubeAut k` acts transitively on `cubeEdges k`. -/
theorem exists_isCubeAut_map_edge {k : ℕ} {e₁ e₂ : (Fin k → Bool) × (Fin k → Bool)}
    (he₁ : e₁ ∈ cubeEdges k) (he₂ : e₂ ∈ cubeEdges k) :
    ∃ σ : Equiv.Perm (Fin k → Bool), IsCubeAut k σ ∧ (σ e₁.1, σ e₁.2) = e₂ := by
  rcases mem_cubeEdges_iff.mp he₁ with ⟨hu₁, _, hadj₁⟩
  rcases mem_cubeEdges_iff.mp he₂ with ⟨hu₂, _, hadj₂⟩
  rcases hypercube_adj_iff_exists_flipBit.mp hadj₁ with ⟨i₁, hv₁⟩
  rcases hypercube_adj_iff_exists_flipBit.mp hadj₂ with ⟨i₂, hv₂⟩
  let π : Equiv.Perm (Fin k) := Equiv.swap i₁ i₂
  let d : Fin k → Bool := fun j ↦ xor (e₁.1 (π j)) (e₂.1 j)
  let σ : Equiv.Perm (Fin k → Bool) :=
    { toFun := fun x j ↦ xor (x (π j)) (d j)
      invFun := fun y j ↦ xor (y (π.symm j)) (d (π.symm j))
      left_inv := fun x ↦ by
        ext j
        dsimp only
        rw [π.apply_symm_apply]
        cases x j <;> cases d (π.symm j) <;> rfl
      right_inv := fun y ↦ by
        ext j
        dsimp only
        rw [π.symm_apply_apply]
        cases y j <;> cases d j <;> rfl }
  have hσ_u₁ : σ e₁.1 = e₂.1 := by
    ext j
    change xor (e₁.1 (π j)) (xor (e₁.1 (π j)) (e₂.1 j)) = e₂.1 j
    cases e₁.1 (π j) <;> cases e₂.1 j <;> rfl
  have hσ_flip : ∀ (i : Fin k) (x : Fin k → Bool),
      σ (flipBit i x) = flipBit (π.symm i) (σ x) := by
    intro i x
    ext j
    by_cases hj : j = π.symm i
    · subst hj
      simp only [σ, Equiv.coe_fn_mk, Equiv.apply_symm_apply, flipBit_same]
      cases x i <;> cases d (π.symm i) <;> rfl
    · have hπj : π j ≠ i := fun hEq ↦ hj (by rw [← hEq, π.symm_apply_apply])
      rw [flipBit_ne (σ x) hj]
      simp only [σ, Equiv.coe_fn_mk, flipBit_ne x hπj]
  have hσ_v₁ : σ e₁.2 = e₂.2 := by
    rw [hv₁, hv₂, hσ_flip, hσ_u₁]
    have hswap : π.symm i₁ = i₂ := by
      simp [π, Equiv.symm_swap, Equiv.swap_apply_left]
    rw [hswap]
  have hd_even : hammingWeight d % 2 = 0 := by
    have h1 : hammingWeight (σ e₁.1) % 2 = (hammingWeight e₁.1 + hammingWeight d) % 2 := by
      change hammingWeight (fun j ↦ xor (e₁.1 (π j)) (d j)) % 2 = _
      rw [hammingWeight_xor_mod_two, hammingWeight_comp_perm]
    rw [hσ_u₁] at h1
    simp only [W₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
    omega
  refine ⟨σ, ⟨?_, ?_⟩, Prod.ext hσ_u₁ hσ_v₁⟩
  · intro x
    simp only [W₀, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : hammingWeight (σ x) % 2 = (hammingWeight x + hammingWeight d) % 2 := by
      change hammingWeight (fun j ↦ xor (x (π j)) (d j)) % 2 = _
      rw [hammingWeight_xor_mod_two, hammingWeight_comp_perm]
    omega
  · intro x y
    rw [hypercube_adj_iff_exists_flipBit, hypercube_adj_iff_exists_flipBit]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨π.symm i, hσ_flip i x⟩
    · rintro ⟨i, hi⟩
      refine ⟨π i, ?_⟩
      apply σ.injective
      rw [hσ_flip, π.symm_apply_apply, hi]

/- Section 4: Bipartite Assignments, Homomorphism Densities, and Hatami Terms -/

/-- Bipartite vertex assignments mapping `W₀ k` into `α` and `W₁ k` into `β`. -/
abbrev BipAssignment (k : ℕ) (α β : Type*) :=
  ({u : Fin k → Bool // u ∈ W₀ k} → α) × ({v : Fin k → Bool // v ∈ W₁ k} → β)

theorem card_bipAssignment (k : ℕ) (α β : Type*) [Fintype α] [Fintype β] :
    Fintype.card (BipAssignment k α β) =
      Fintype.card α ^ (W₀ k).card * Fintype.card β ^ (W₁ k).card := by
  simp [BipAssignment]

/-- Bipartite edge density of a weight `w : α → β → ℝ`. -/
noncomputable def bipEdgeDensity {α β : Type*} [Fintype α] [Fintype β]
    (w : α → β → ℝ) : ℝ :=
  (∑ a : α, ∑ b : β, w a b) / ((Fintype.card α : ℝ) * (Fintype.card β : ℝ))

/-- Hypercube bipartite homomorphism density of `w : α → β → ℝ`. -/
noncomputable def cubeHomDensity (k : ℕ) {α β : Type*} [Fintype α] [Fintype β]
    (w : α → β → ℝ) : ℝ :=
  (∑ p : BipAssignment k α β,
    ∏ e ∈ (cubeEdges k).attach,
      w (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
        (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩)) /
    (Fintype.card (BipAssignment k α β) : ℝ)

/-- Hypercube subgraph bipartite homomorphism density restricted to `F ⊆ cubeEdges k`. -/
noncomputable def cubeHomDensitySub (k : ℕ)
    (F : Finset ((Fin k → Bool) × (Fin k → Bool))) (hF : F ⊆ cubeEdges k)
    {α β : Type*} [Fintype α] [Fintype β] (w : α → β → ℝ) : ℝ :=
  (∑ p : BipAssignment k α β,
    ∏ e ∈ F.attach,
      w (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges (hF e.2)⟩)
        (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges (hF e.2)⟩)) /
    (Fintype.card (BipAssignment k α β) : ℝ)

/-- Edge-collapsing map `ϕ_e` sending all of `W₀ k` to `e.1` and all of `W₁ k` to `e.2`. -/
def edgeCollapse (k : ℕ) (e : (Fin k → Bool) × (Fin k → Bool))
    (x : Fin k → Bool) : Fin k → Bool :=
  if x ∈ W₀ k then e.1 else e.2

@[simp]
theorem edgeCollapse_of_mem_W₀ {k : ℕ} (e : (Fin k → Bool) × (Fin k → Bool))
    {u : Fin k → Bool} (hu : u ∈ W₀ k) :
    edgeCollapse k e u = e.1 :=
  if_pos hu

@[simp]
theorem edgeCollapse_of_mem_W₁ {k : ℕ} (e : (Fin k → Bool) × (Fin k → Bool))
    {v : Fin k → Bool} (hv : v ∈ W₁ k) :
    edgeCollapse k e v = e.2 :=
  if_neg (mem_W₁_iff_not_mem_W₀.mp hv)

/-- Hatami's product term `R_ϕ(p)` for vertex weights `f, g`, edge weights `we`,
and vertex index map `ϕ : (Fin k → Bool) → (Fin k → Bool)`. -/
def hatamiTerm (k : ℕ) {α β : Type*}
    (f : (Fin k → Bool) → α → ℝ)
    (g : (Fin k → Bool) → β → ℝ)
    (we : ((Fin k → Bool) × (Fin k → Bool)) → α → β → ℝ)
    (ϕ : (Fin k → Bool) → (Fin k → Bool))
    (p : BipAssignment k α β) : ℝ :=
  (∏ u : {u : Fin k → Bool // u ∈ W₀ k}, f (ϕ u.1) (p.1 u)) *
  (∏ v : {v : Fin k → Bool // v ∈ W₁ k}, g (ϕ v.1) (p.2 v)) *
  (∏ e ∈ (cubeEdges k).attach,
    we (ϕ e.1.1, ϕ e.1.2)
      (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
      (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩))

/-- Sum `∑ p, R_ϕ(p)` over all `p : BipAssignment k α β`. -/
def hatamiSum (k : ℕ) {α β : Type*} [Fintype α] [Fintype β]
    (f : (Fin k → Bool) → α → ℝ)
    (g : (Fin k → Bool) → β → ℝ)
    (we : ((Fin k → Bool) × (Fin k → Bool)) → α → β → ℝ)
    (ϕ : (Fin k → Bool) → (Fin k → Bool)) : ℝ :=
  ∑ p : BipAssignment k α β, hatamiTerm k f g we ϕ p

/-- Bipartition- and edge-preserving endomorphisms of `hypercube k`. -/
def IsBipEnd (k : ℕ) (ϕ : (Fin k → Bool) → (Fin k → Bool)) : Prop :=
  (∀ u ∈ W₀ k, ϕ u ∈ W₀ k) ∧
  (∀ v ∈ W₁ k, ϕ v ∈ W₁ k) ∧
  (∀ e ∈ cubeEdges k, (ϕ e.1, ϕ e.2) ∈ cubeEdges k)

theorem isBipEnd_id (k : ℕ) : IsBipEnd k id :=
  ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ h ↦ h⟩

theorem isBipEnd_comp {k : ℕ} {ϕ ψ : (Fin k → Bool) → (Fin k → Bool)}
    (hϕ : IsBipEnd k ϕ) (hψ : IsBipEnd k ψ) : IsBipEnd k (ϕ ∘ ψ) :=
  ⟨fun u hu ↦ hϕ.1 _ (hψ.1 u hu),
   fun v hv ↦ hϕ.2.1 _ (hψ.2.1 v hv),
   fun e he ↦ hϕ.2.2 _ (hψ.2.2 e he)⟩

theorem isBipEnd_edgeCollapse {k : ℕ} {e : (Fin k → Bool) × (Fin k → Bool)}
    (he : e ∈ cubeEdges k) : IsBipEnd k (edgeCollapse k e) := by
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_, fun e' he' ↦ ?_⟩
  · rw [edgeCollapse_of_mem_W₀ e hu]
    exact mem_W₀_of_mem_cubeEdges he
  · rw [edgeCollapse_of_mem_W₁ e hv]
    exact mem_W₁_of_mem_cubeEdges he
  · rw [edgeCollapse_of_mem_W₀ e (mem_W₀_of_mem_cubeEdges he'),
        edgeCollapse_of_mem_W₁ e (mem_W₁_of_mem_cubeEdges he')]
    exact he

theorem edgeCollapse_comp_of_isBipEnd {k : ℕ} (e : (Fin k → Bool) × (Fin k → Bool))
    {τ : (Fin k → Bool) → (Fin k → Bool)} (hτ : IsBipEnd k τ) :
    edgeCollapse k e ∘ τ = edgeCollapse k e := by
  ext x
  by_cases hx : x ∈ W₀ k
  · simp [Function.comp_apply, edgeCollapse_of_mem_W₀ e hx, edgeCollapse_of_mem_W₀ e (hτ.1 x hx)]
  · have hx₁ : x ∈ W₁ k := mem_W₁_iff_not_mem_W₀.mpr hx
    simp [Function.comp_apply, edgeCollapse_of_mem_W₁ e hx₁, edgeCollapse_of_mem_W₁ e (hτ.2.1 x hx₁)]

theorem comp_edgeCollapse_of_isBipEnd {k : ℕ} (e : (Fin k → Bool) × (Fin k → Bool))
    (τ : (Fin k → Bool) → (Fin k → Bool)) :
    τ ∘ edgeCollapse k e = edgeCollapse k (τ e.1, τ e.2) := by
  ext x
  by_cases hx : x ∈ W₀ k
  · simp [Function.comp_apply, hx]
  · simp [Function.comp_apply, edgeCollapse, hx]

theorem hatamiSum_pos {k : ℕ} {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : (Fin k → Bool) → α → ℝ} {g : (Fin k → Bool) → β → ℝ}
    {we : ((Fin k → Bool) × (Fin k → Bool)) → α → β → ℝ}
    (hf : ∀ u ∈ W₀ k, ∀ a, 0 < f u a)
    (hg : ∀ v ∈ W₁ k, ∀ b, 0 < g v b)
    (hwe : ∀ e ∈ cubeEdges k, ∀ a b, 0 < we e a b)
    {ϕ : (Fin k → Bool) → (Fin k → Bool)} (hϕ : IsBipEnd k ϕ) :
    0 < hatamiSum k f g we ϕ := by
  unfold hatamiSum
  refine Finset.sum_pos (fun p _ ↦ ?_) Finset.univ_nonempty
  unfold hatamiTerm
  refine mul_pos (mul_pos ?_ ?_) ?_
  · exact Finset.prod_pos (fun u _ ↦ hf (ϕ u.1) (hϕ.1 u.1 u.2) (p.1 u))
  · exact Finset.prod_pos (fun v _ ↦ hg (ϕ v.1) (hϕ.2.1 v.1 v.2) (p.2 v))
  · exact Finset.prod_pos (fun e _ ↦ hwe (ϕ e.1.1, ϕ e.1.2) (hϕ.2.2 e.1 e.2) _ _)

/- Section 5: Base Cases `k = 1` and `k = 2` (`C₄` Cauchy–Schwarz) -/

theorem hatami_base_one {α β : Type*} [Fintype α] [Fintype β]
    (f : (Fin 1 → Bool) → α → ℝ)
    (g : (Fin 1 → Bool) → β → ℝ)
    (we : ((Fin 1 → Bool) × (Fin 1 → Bool)) → α → β → ℝ) :
    hatamiSum 1 f g we id ^ (cubeEdges 1).card =
      ∏ e ∈ (cubeEdges 1).attach, hatamiSum 1 f g we (edgeCollapse 1 e.1) := by
  have hc : (cubeEdges 1).card = 1 := card_cubeEdges (le_refl 1)
  have h1 : (cubeEdges 1).attach.card = 1 := by simp [hc]
  rcases Finset.card_eq_one.mp h1 with ⟨e₀, he₀⟩
  rw [hc, pow_one, he₀, Finset.prod_singleton]
  have hW₀ : (W₀ 1).card = 1 := card_W₀ (le_refl 1)
  have hW₁ : (W₁ 1).card = 1 := card_W₁ (le_refl 1)
  rcases Finset.card_eq_one.mp hW₀ with ⟨u₀, hu₀⟩
  rcases Finset.card_eq_one.mp hW₁ with ⟨v₀, hv₀⟩
  have heq : edgeCollapse 1 e₀.1 = id := by
    ext x
    by_cases hx : x ∈ W₀ 1
    · have hxu : x = u₀ := Finset.mem_singleton.mp (hu₀ ▸ hx)
      have heu : e₀.1.1 = u₀ := Finset.mem_singleton.mp (hu₀ ▸ mem_W₀_of_mem_cubeEdges e₀.2)
      rw [edgeCollapse_of_mem_W₀ _ hx, hxu, heu, id_eq]
    · have hx₁ : x ∈ W₁ 1 := mem_W₁_iff_not_mem_W₀.mpr hx
      have hxv : x = v₀ := Finset.mem_singleton.mp (hv₀ ▸ hx₁)
      have hev : e₀.1.2 = v₀ := Finset.mem_singleton.mp (hv₀ ▸ mem_W₁_of_mem_cubeEdges e₀.2)
      rw [edgeCollapse_of_mem_W₁ _ hx₁, hxv, hev, id_eq]
  rw [heq]

/-- `C₄` Cauchy–Schwarz inequality in integer-power form. -/
private theorem c4_cauchy_schwarz {α β : Type*} [Fintype α] [Fintype β]
    (A B C D : α → β → ℝ)
    (hA : ∀ x y, 0 ≤ A x y) (hB : ∀ x y, 0 ≤ B x y) :
    (∑ x₀ : α, ∑ x₁ : α, ∑ y₀ : β, ∑ y₁ : β,
      A x₀ y₀ * B x₀ y₁ * C x₁ y₀ * D x₁ y₁) ^ 4 ≤
    (∑ x₀ : α, ∑ x₁ : α, ∑ y₀ : β, ∑ y₁ : β,
      A x₀ y₀ * A x₀ y₁ * A x₁ y₀ * A x₁ y₁) *
    (∑ x₀ : α, ∑ x₁ : α, ∑ y₀ : β, ∑ y₁ : β,
      B x₀ y₀ * B x₀ y₁ * B x₁ y₀ * B x₁ y₁) *
    (∑ x₀ : α, ∑ x₁ : α, ∑ y₀ : β, ∑ y₁ : β,
      C x₀ y₀ * C x₀ y₁ * C x₁ y₀ * C x₁ y₁) *
    (∑ x₀ : α, ∑ x₁ : α, ∑ y₀ : β, ∑ y₁ : β,
      D x₀ y₀ * D x₀ y₁ * D x₁ y₀ * D x₁ y₁) := by
  let Z (P Q R S : α → β → ℝ) : ℝ :=
    ∑ x₀ : α, ∑ x₁ : α, ∑ y₀ : β, ∑ y₁ : β, P x₀ y₀ * Q x₀ y₁ * R x₁ y₀ * S x₁ y₁
  change Z A B C D ^ 4 ≤ Z A A A A * Z B B B B * Z C C C C * Z D D D D
  have hZ1 : Z A B C D ^ 2 ≤ Z A B A B * Z C D C D := by
    have hswap4 : ∀ (P Q R S : α → β → ℝ),
        Z P Q R S = ∑ y : β × β, (∑ x₀ : α, P x₀ y.1 * Q x₀ y.2) *
          (∑ x₁ : α, R x₁ y.1 * S x₁ y.2) := by
      intro P Q R S
      unfold Z
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset α))]
      conv_lhs =>
        arg 2; ext x₁
        rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β))]
        arg 2; ext y₀
        rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β))]
      rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β))]
      refine Finset.sum_congr rfl (fun y₀ _ ↦ ?_)
      rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β))]
      refine Finset.sum_congr rfl (fun y₁ _ ↦ ?_)
      rw [Finset.sum_comm (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset α))]
      refine Finset.sum_congr rfl (fun x₀ _ ↦ ?_)
      refine Finset.sum_congr rfl (fun x₁ _ ↦ by ring)
    rw [hswap4 A B C D, hswap4 A B A B, hswap4 C D C D]
    simp_rw [← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hZ2 : ∀ (P Q : α → β → ℝ), Z P Q P Q ^ 2 ≤ Z P P P P * Z Q Q Q Q := by
    intro P Q
    have hfactor : Z P Q P Q =
        ∑ x : α × α, (∑ y₀ : β, P x.1 y₀ * P x.2 y₀) * (∑ y₁ : β, Q x.1 y₁ * Q x.2 y₁) := by
      unfold Z
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x₀ _ ↦ ?_)
      refine Finset.sum_congr rfl (fun x₁ _ ↦ ?_)
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y₀ _ ↦ ?_)
      refine Finset.sum_congr rfl (fun y₁ _ ↦ by ring)
    have hP_sq : (∑ x : α × α, (∑ y₀ : β, P x.1 y₀ * P x.2 y₀) ^ 2) = Z P P P P := by
      unfold Z
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x₀ _ ↦ ?_)
      refine Finset.sum_congr rfl (fun x₁ _ ↦ ?_)
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y₀ _ ↦ ?_)
      refine Finset.sum_congr rfl (fun y₁ _ ↦ by ring)
    have hQ_sq : (∑ x : α × α, (∑ y₁ : β, Q x.1 y₁ * Q x.2 y₁) ^ 2) = Z Q Q Q Q := by
      unfold Z
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun x₀ _ ↦ ?_)
      refine Finset.sum_congr rfl (fun x₁ _ ↦ ?_)
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y₀ _ ↦ ?_)
      refine Finset.sum_congr rfl (fun y₁ _ ↦ by ring)
    rw [hfactor, ← hP_sq, ← hQ_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hAAAA_nn : 0 ≤ Z A A A A := by
    unfold Z
    exact Finset.sum_nonneg (fun x₀ _ ↦ Finset.sum_nonneg (fun x₁ _ ↦
      Finset.sum_nonneg (fun y₀ _ ↦ Finset.sum_nonneg (fun y₁ _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hA _ _) (hA _ _)) (hA _ _)) (hA _ _)))))
  have hBBBB_nn : 0 ≤ Z B B B B := by
    unfold Z
    exact Finset.sum_nonneg (fun x₀ _ ↦ Finset.sum_nonneg (fun x₁ _ ↦
      Finset.sum_nonneg (fun y₀ _ ↦ Finset.sum_nonneg (fun y₁ _ ↦
        mul_nonneg (mul_nonneg (mul_nonneg (hB _ _) (hB _ _)) (hB _ _)) (hB _ _)))))
  calc
    Z A B C D ^ 4 = (Z A B C D ^ 2) ^ 2 := by ring
    _ ≤ (Z A B A B * Z C D C D) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hZ1 2
    _ = Z A B A B ^ 2 * Z C D C D ^ 2 := by ring
    _ ≤ (Z A A A A * Z B B B B) * (Z C C C C * Z D D D D) :=
      mul_le_mul (hZ2 A B) (hZ2 C D) (sq_nonneg _) (mul_nonneg hAAAA_nn hBBBB_nn)
    _ = Z A A A A * Z B B B B * Z C C C C * Z D D D D := by ring

/-- Explicit expansion of `hatamiSum 2` over the 4 vertices of `Q₂`. -/
private theorem hatamiSum_two_eq {α β : Type*} [Fintype α] [Fintype β]
    (f : (Fin 2 → Bool) → α → ℝ)
    (g : (Fin 2 → Bool) → β → ℝ)
    (we : ((Fin 2 → Bool) × (Fin 2 → Bool)) → α → β → ℝ)
    (ϕ : (Fin 2 → Bool) → (Fin 2 → Bool)) :
    hatamiSum 2 f g we ϕ =
      ∑ x₀ : α, ∑ x₁ : α, ∑ y₀ : β, ∑ y₁ : β,
        f (ϕ (mk2 false false)) x₀ * f (ϕ (mk2 true true)) x₁ *
        g (ϕ (mk2 false true)) y₀ * g (ϕ (mk2 true false)) y₁ *
        we (ϕ (mk2 false false), ϕ (mk2 false true)) x₀ y₀ *
        we (ϕ (mk2 false false), ϕ (mk2 true false)) x₀ y₁ *
        we (ϕ (mk2 true true), ϕ (mk2 false true)) x₁ y₀ *
        we (ϕ (mk2 true true), ϕ (mk2 true false)) x₁ y₁ := by
  let u00 : Fin 2 → Bool := mk2 false false
  let u11 : Fin 2 → Bool := mk2 true true
  let v01 : Fin 2 → Bool := mk2 false true
  let v10 : Fin 2 → Bool := mk2 true false
  have hu00 : u00 ∈ W₀ 2 := by rw [W₀_two_eq]; simp [u00]
  have hu11 : u11 ∈ W₀ 2 := by rw [W₀_two_eq]; simp [u11]
  have hv01 : v01 ∈ W₁ 2 := by rw [W₁_two_eq]; simp [v01]
  have hv10 : v10 ∈ W₁ 2 := by rw [W₁_two_eq]; simp [v10]
  have hne_u : u00 ≠ u11 := by
    intro h; have := congrFun h 0; simp [u00, u11] at this
  have hne_v : v01 ≠ v10 := by
    intro h; have := congrFun h 0; simp [v01, v10] at this
  let eqW₀ : ({u : Fin 2 → Bool // u ∈ W₀ 2} → α) ≃ (α × α) :=
    { toFun := fun p ↦ (p ⟨u00, hu00⟩, p ⟨u11, hu11⟩)
      invFun := fun xy u ↦ if u.1 = u00 then xy.1 else xy.2
      left_inv := fun p ↦ by
        ext ⟨u, hu⟩
        have hmem := hu
        rw [W₀_two_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · simp [u00]
        · have hne' : mk2 true true ≠ u00 := hne_u.symm
          simp [hne', u11]
      right_inv := fun ⟨x₀, x₁⟩ ↦ by
        simp [hne_u.symm] }
  let eqW₁ : ({v : Fin 2 → Bool // v ∈ W₁ 2} → β) ≃ (β × β) :=
    { toFun := fun q ↦ (q ⟨v01, hv01⟩, q ⟨v10, hv10⟩)
      invFun := fun yz v ↦ if v.1 = v01 then yz.1 else yz.2
      left_inv := fun q ↦ by
        ext ⟨v, hv⟩
        have hmem := hv
        rw [W₁_two_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · simp [v01]
        · have hne' : mk2 true false ≠ v01 := hne_v.symm
          simp [hne', v10]
      right_inv := fun ⟨y₀, y₁⟩ ↦ by
        simp [hne_v.symm] }
  let eqAssign : BipAssignment 2 α β ≃ (α × α) × (β × β) :=
    Equiv.prodCongr eqW₀ eqW₁
  let G : (α × α) × (β × β) → ℝ := fun q ↦
    f (ϕ u00) q.1.1 * f (ϕ u11) q.1.2 *
    g (ϕ v01) q.2.1 * g (ϕ v10) q.2.2 *
    we (ϕ u00, ϕ v01) q.1.1 q.2.1 *
    we (ϕ u00, ϕ v10) q.1.1 q.2.2 *
    we (ϕ u11, ϕ v01) q.1.2 q.2.1 *
    we (ϕ u11, ϕ v10) q.1.2 q.2.2
  unfold hatamiSum
  rw [Fintype.sum_equiv eqAssign _ G]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun x₀ _ ↦ Finset.sum_congr rfl (fun x₁ _ ↦ ?_))
    rw [Fintype.sum_prod_type]
  · intro p
    unfold hatamiTerm
    have hprod_u : (∏ u : {u : Fin 2 → Bool // u ∈ W₀ 2}, f (ϕ u.1) (p.1 u)) =
        f (ϕ u00) (p.1 ⟨u00, hu00⟩) * f (ϕ u11) (p.1 ⟨u11, hu11⟩) := by
      have huniv : (Finset.univ : Finset {u : Fin 2 → Bool // u ∈ W₀ 2}) =
          {⟨u00, hu00⟩, ⟨u11, hu11⟩} := by
        ext ⟨u, hu⟩
        have hmem := hu
        rw [W₀_two_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        exact hmem
      have hne_sub : (⟨u00, hu00⟩ : {u // u ∈ W₀ 2}) ≠ ⟨u11, hu11⟩ :=
        fun h ↦ hne_u (congrArg Subtype.val h)
      rw [huniv, Finset.prod_pair hne_sub]
    have hprod_v : (∏ v : {v : Fin 2 → Bool // v ∈ W₁ 2}, g (ϕ v.1) (p.2 v)) =
        g (ϕ v01) (p.2 ⟨v01, hv01⟩) * g (ϕ v10) (p.2 ⟨v10, hv10⟩) := by
      have huniv : (Finset.univ : Finset {v : Fin 2 → Bool // v ∈ W₁ 2}) =
          {⟨v01, hv01⟩, ⟨v10, hv10⟩} := by
        ext ⟨v, hv⟩
        have hmem := hv
        rw [W₁_two_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff]
        exact hmem
      have hne_sub : (⟨v01, hv01⟩ : {v // v ∈ W₁ 2}) ≠ ⟨v10, hv10⟩ :=
        fun h ↦ hne_v (congrArg Subtype.val h)
      rw [huniv, Finset.prod_pair hne_sub]
    have hprod_e : (∏ e ∈ (cubeEdges 2).attach,
        we (ϕ e.1.1, ϕ e.1.2)
          (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
          (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩)) =
        we (ϕ u00, ϕ v01) (p.1 ⟨u00, hu00⟩) (p.2 ⟨v01, hv01⟩) *
        we (ϕ u00, ϕ v10) (p.1 ⟨u00, hu00⟩) (p.2 ⟨v10, hv10⟩) *
        we (ϕ u11, ϕ v01) (p.1 ⟨u11, hu11⟩) (p.2 ⟨v01, hv01⟩) *
        we (ϕ u11, ϕ v10) (p.1 ⟨u11, hu11⟩) (p.2 ⟨v10, hv10⟩) := by
      let F : ((Fin 2 → Bool) × (Fin 2 → Bool)) → ℝ := fun e ↦
        if he : e ∈ cubeEdges 2 then
          we (ϕ e.1, ϕ e.2)
            (p.1 ⟨e.1, mem_W₀_of_mem_cubeEdges he⟩)
            (p.2 ⟨e.2, mem_W₁_of_mem_cubeEdges he⟩)
        else 1
      have hatt : (∏ e ∈ (cubeEdges 2).attach,
          we (ϕ e.1.1, ϕ e.1.2)
            (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
            (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩)) =
          ∏ e ∈ cubeEdges 2, F e := by
        rw [← Finset.prod_attach (cubeEdges 2) F]
        refine Finset.prod_congr rfl (fun e _ ↦ ?_)
        simp [F, e.2]
      have hsub : ∏ e ∈ cubeEdges 2, F e =
          F (u00, v01) * F (u00, v10) * F (u11, v01) * F (u11, v10) := by
        rw [cubeEdges_two_eq, Finset.prod_product, W₀_two_eq, Finset.prod_pair hne_u,
          W₁_two_eq, Finset.prod_pair hne_v, Finset.prod_pair hne_v]
        dsimp [u00, u11, v01, v10]
        ring
      rw [hatt, hsub]
      have he1 : (u00, v01) ∈ cubeEdges 2 := by rw [cubeEdges_two_eq]; simp [hu00, hv01]
      have he2 : (u00, v10) ∈ cubeEdges 2 := by rw [cubeEdges_two_eq]; simp [hu00, hv10]
      have he3 : (u11, v01) ∈ cubeEdges 2 := by rw [cubeEdges_two_eq]; simp [hu11, hv01]
      have he4 : (u11, v10) ∈ cubeEdges 2 := by rw [cubeEdges_two_eq]; simp [hu11, hv10]
      simp only [F, he1, he2, he3, he4, ↓reduceDIte]
    rw [hprod_u, hprod_v, hprod_e]
    simp only [G, eqAssign, eqW₀, eqW₁, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.coe_fn_mk]
    ring

/-- Hatami's Lemma 2.11: Claim 2.10 holds for `k = 2`. -/
theorem hatami_base_two {α β : Type*} [Fintype α] [Fintype β]
    {f : (Fin 2 → Bool) → α → ℝ} {g : (Fin 2 → Bool) → β → ℝ}
    {we : ((Fin 2 → Bool) × (Fin 2 → Bool)) → α → β → ℝ}
    (hf : ∀ u ∈ W₀ 2, ∀ a, 0 ≤ f u a)
    (hg : ∀ v ∈ W₁ 2, ∀ b, 0 ≤ g v b)
    (hwe : ∀ e ∈ cubeEdges 2, ∀ a b, 0 ≤ we e a b) :
    hatamiSum 2 f g we id ^ (cubeEdges 2).card ≤
      ∏ e ∈ (cubeEdges 2).attach, hatamiSum 2 f g we (edgeCollapse 2 e.1) := by
  let u00 : Fin 2 → Bool := mk2 false false
  let u11 : Fin 2 → Bool := mk2 true true
  let v01 : Fin 2 → Bool := mk2 false true
  let v10 : Fin 2 → Bool := mk2 true false
  have hu00 : u00 ∈ W₀ 2 := by rw [W₀_two_eq]; simp [u00]
  have hu11 : u11 ∈ W₀ 2 := by rw [W₀_two_eq]; simp [u11]
  have hv01 : v01 ∈ W₁ 2 := by rw [W₁_two_eq]; simp [v01]
  have hv10 : v10 ∈ W₁ 2 := by rw [W₁_two_eq]; simp [v10]
  have he1 : (u00, v01) ∈ cubeEdges 2 := by rw [cubeEdges_two_eq]; simp [hu00, hv01]
  have he2 : (u00, v10) ∈ cubeEdges 2 := by rw [cubeEdges_two_eq]; simp [hu00, hv10]
  have he3 : (u11, v01) ∈ cubeEdges 2 := by rw [cubeEdges_two_eq]; simp [hu11, hv01]
  have he4 : (u11, v10) ∈ cubeEdges 2 := by rw [cubeEdges_two_eq]; simp [hu11, hv10]
  have hne_u : u00 ≠ u11 := by intro h; have := congrFun h 0; simp [u00, u11] at this
  have hne_v : v01 ≠ v10 := by intro h; have := congrFun h 0; simp [v01, v10] at this
  let A (x : α) (y : β) : ℝ := Real.sqrt (f u00 x) * we (u00, v01) x y * Real.sqrt (g v01 y)
  let B (x : α) (y : β) : ℝ := Real.sqrt (f u00 x) * we (u00, v10) x y * Real.sqrt (g v10 y)
  let C (x : α) (y : β) : ℝ := Real.sqrt (f u11 x) * we (u11, v01) x y * Real.sqrt (g v01 y)
  let D (x : α) (y : β) : ℝ := Real.sqrt (f u11 x) * we (u11, v10) x y * Real.sqrt (g v10 y)
  have hcard : (cubeEdges 2).card = 4 := card_cubeEdges (by omega)
  have hlhs : hatamiSum 2 f g we id =
      ∑ x₀ : α, ∑ x₁ : α, ∑ y₀ : β, ∑ y₁ : β,
        A x₀ y₀ * B x₀ y₁ * C x₁ y₀ * D x₁ y₁ := by
    rw [hatamiSum_two_eq]
    refine Finset.sum_congr rfl (fun x₀ _ ↦ Finset.sum_congr rfl (fun x₁ _ ↦
      Finset.sum_congr rfl (fun y₀ _ ↦ Finset.sum_congr rfl (fun y₁ _ ↦ ?_))))
    dsimp [A, B, C, D, u00, u11, v01, v10]
    have hs1 : Real.sqrt (f u00 x₀) * Real.sqrt (f u00 x₀) = f u00 x₀ :=
      Real.mul_self_sqrt (hf u00 hu00 x₀)
    have hs2 : Real.sqrt (f u11 x₁) * Real.sqrt (f u11 x₁) = f u11 x₁ :=
      Real.mul_self_sqrt (hf u11 hu11 x₁)
    have hs3 : Real.sqrt (g v01 y₀) * Real.sqrt (g v01 y₀) = g v01 y₀ :=
      Real.mul_self_sqrt (hg v01 hv01 y₀)
    have hs4 : Real.sqrt (g v10 y₁) * Real.sqrt (g v10 y₁) = g v10 y₁ :=
      Real.mul_self_sqrt (hg v10 hv10 y₁)
    dsimp [u00, u11, v01, v10] at hs1 hs2 hs3 hs4
    calc
      f (mk2 false false) x₀ * f (mk2 true true) x₁ *
        g (mk2 false true) y₀ * g (mk2 true false) y₁ *
        we (mk2 false false, mk2 false true) x₀ y₀ *
        we (mk2 false false, mk2 true false) x₀ y₁ *
        we (mk2 true true, mk2 false true) x₁ y₀ *
        we (mk2 true true, mk2 true false) x₁ y₁
      _ = (Real.sqrt (f (mk2 false false) x₀) * Real.sqrt (f (mk2 false false) x₀)) *
          (Real.sqrt (f (mk2 true true) x₁) * Real.sqrt (f (mk2 true true) x₁)) *
          (Real.sqrt (g (mk2 false true) y₀) * Real.sqrt (g (mk2 false true) y₀)) *
          (Real.sqrt (g (mk2 true false) y₁) * Real.sqrt (g (mk2 true false) y₁)) *
          we (mk2 false false, mk2 false true) x₀ y₀ *
          we (mk2 false false, mk2 true false) x₀ y₁ *
          we (mk2 true true, mk2 false true) x₁ y₀ *
          we (mk2 true true, mk2 true false) x₁ y₁ := by rw [hs1, hs2, hs3, hs4]
      _ = _ := by ring
  have hcol : ∀ {u v : Fin 2 → Bool} (hu : u ∈ W₀ 2) (hv : v ∈ W₁ 2),
      let P := fun (x : α) (y : β) ↦ Real.sqrt (f u x) * we (u, v) x y * Real.sqrt (g v y)
      hatamiSum 2 f g we (edgeCollapse 2 (u, v)) =
        ∑ x₀ : α, ∑ x₁ : α, ∑ y₀ : β, ∑ y₁ : β,
          P x₀ y₀ * P x₀ y₁ * P x₁ y₀ * P x₁ y₁ := by
    intro u v hu hv P
    rw [hatamiSum_two_eq]
    refine Finset.sum_congr rfl (fun x₀ _ ↦ Finset.sum_congr rfl (fun x₁ _ ↦
      Finset.sum_congr rfl (fun y₀ _ ↦ Finset.sum_congr rfl (fun y₁ _ ↦ ?_))))
    rw [edgeCollapse_of_mem_W₀ _ hu00, edgeCollapse_of_mem_W₀ _ hu11,
        edgeCollapse_of_mem_W₁ _ hv01, edgeCollapse_of_mem_W₁ _ hv10]
    dsimp [P]
    have hs1 : Real.sqrt (f u x₀) * Real.sqrt (f u x₀) = f u x₀ := Real.mul_self_sqrt (hf u hu x₀)
    have hs2 : Real.sqrt (f u x₁) * Real.sqrt (f u x₁) = f u x₁ := Real.mul_self_sqrt (hf u hu x₁)
    have hs3 : Real.sqrt (g v y₀) * Real.sqrt (g v y₀) = g v y₀ := Real.mul_self_sqrt (hg v hv y₀)
    have hs4 : Real.sqrt (g v y₁) * Real.sqrt (g v y₁) = g v y₁ := Real.mul_self_sqrt (hg v hv y₁)
    calc
      f u x₀ * f u x₁ * g v y₀ * g v y₁ *
        we (u, v) x₀ y₀ * we (u, v) x₀ y₁ * we (u, v) x₁ y₀ * we (u, v) x₁ y₁
      _ = (Real.sqrt (f u x₀) * Real.sqrt (f u x₀)) *
          (Real.sqrt (f u x₁) * Real.sqrt (f u x₁)) *
          (Real.sqrt (g v y₀) * Real.sqrt (g v y₀)) *
          (Real.sqrt (g v y₁) * Real.sqrt (g v y₁)) *
          we (u, v) x₀ y₀ * we (u, v) x₀ y₁ * we (u, v) x₁ y₀ * we (u, v) x₁ y₁ := by
        rw [hs1, hs2, hs3, hs4]
      _ = _ := by ring
  have hrhs : (∏ e ∈ (cubeEdges 2).attach, hatamiSum 2 f g we (edgeCollapse 2 e.1)) =
      hatamiSum 2 f g we (edgeCollapse 2 (u00, v01)) *
      hatamiSum 2 f g we (edgeCollapse 2 (u00, v10)) *
      hatamiSum 2 f g we (edgeCollapse 2 (u11, v01)) *
      hatamiSum 2 f g we (edgeCollapse 2 (u11, v10)) := by
    rw [Finset.prod_attach (cubeEdges 2) (fun e ↦ hatamiSum 2 f g we (edgeCollapse 2 e)),
      cubeEdges_two_eq, Finset.prod_product, W₀_two_eq, Finset.prod_pair hne_u,
      W₁_two_eq, Finset.prod_pair hne_v, Finset.prod_pair hne_v]
    dsimp [u00, u11, v01, v10]
    ring
  rw [hcard, hlhs, hrhs, hcol hu00 hv01, hcol hu00 hv10, hcol hu11 hv01, hcol hu11 hv10]
  exact c4_cauchy_schwarz A B C D
    (fun x y ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hwe _ he1 x y)) (Real.sqrt_nonneg _))
    (fun x y ↦ mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hwe _ he2 x y)) (Real.sqrt_nonneg _))

/- Section 6: Hatami's Step 1 (`Q_{d+1} → Q_d`) and Step 2 (`Q_{m+2} → Q₂`) -/

/-- Lift a vertex map `ϕ` on `Q_d` to `Q_{d+1}` by acting on the `d`-bit tail (`id × ϕ`). -/
def liftStep1 {d : ℕ} (ϕ : (Fin d → Bool) → (Fin d → Bool))
    (x : Fin (d + 1) → Bool) : Fin (d + 1) → Bool :=
  consBool (x 0) (ϕ (Fin.tail x))

@[simp]
theorem liftStep1_cons {d : ℕ} (ϕ : (Fin d → Bool) → (Fin d → Bool))
    (b : Bool) (u : Fin d → Bool) :
    liftStep1 ϕ (consBool b u) = consBool b (ϕ u) := by
  simp [liftStep1]

@[simp]
theorem liftStep1_id (d : ℕ) : liftStep1 (id : (Fin d → Bool) → (Fin d → Bool)) = id := by
  ext x
  simp [liftStep1]

theorem isBipEnd_liftStep1 {d : ℕ} {ϕ : (Fin d → Bool) → (Fin d → Bool)}
    (hϕ : IsBipEnd d ϕ) : IsBipEnd (d + 1) (liftStep1 ϕ) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun e he ↦ ?_⟩
  · have hx' : consBool (x 0) (Fin.tail x) ∈ W₀ (d + 1) := by rwa [consBool_self_tail]
    rw [← consBool_self_tail x, liftStep1_cons]
    rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0 <;> rw [hx0] at hx' ⊢
    · exact cons_true_mem_W₀_iff.mpr (hϕ.2.1 _ (cons_true_mem_W₀_iff.mp hx'))
    · exact cons_false_mem_W₀_iff.mpr (hϕ.1 _ (cons_false_mem_W₀_iff.mp hx'))
  · have hy' : consBool (y 0) (Fin.tail y) ∈ W₁ (d + 1) := by rwa [consBool_self_tail]
    rw [← consBool_self_tail y, liftStep1_cons]
    rcases Bool.eq_false_or_eq_true (y 0) with hy0 | hy0 <;> rw [hy0] at hy' ⊢
    · exact cons_true_mem_W₁_iff.mpr (hϕ.1 _ (cons_true_mem_W₁_iff.mp hy'))
    · exact cons_false_mem_W₁_iff.mpr (hϕ.2.1 _ (cons_false_mem_W₁_iff.mp hy'))
  · rcases mem_cubeEdges_iff.mp he with ⟨hx, hy, hadj⟩
    have hx' : consBool (e.1 0) (Fin.tail e.1) ∈ W₀ (d + 1) := by rwa [consBool_self_tail]
    have hy' : consBool (e.2 0) (Fin.tail e.2) ∈ W₁ (d + 1) := by rwa [consBool_self_tail]
    have hadj_c : (hypercube (d + 1)).Adj
        (consBool (e.1 0) (Fin.tail e.1)) (consBool (e.2 0) (Fin.tail e.2)) := by
      rwa [consBool_self_tail, consBool_self_tail]
    change (consBool (e.1 0) (ϕ (Fin.tail e.1)), consBool (e.2 0) (ϕ (Fin.tail e.2))) ∈
      cubeEdges (d + 1)
    rw [mem_cubeEdges_iff]
    dsimp only
    rcases hypercube_adj_cons_iff.mp hadj_c with ⟨hb, htail⟩ | ⟨hb, hadj'⟩
    · rcases Bool.eq_false_or_eq_true (e.1 0) with he1 | he1 <;> rw [he1] at hx' hb ⊢
      · simp only [Bool.not_true] at hb
        rw [hb, htail]
        have hv : Fin.tail e.1 ∈ W₁ d := cons_true_mem_W₀_iff.mp hx'
        have hϕv : ϕ (Fin.tail e.1) ∈ W₁ d := hϕ.2.1 _ hv
        exact ⟨cons_true_mem_W₀_iff.mpr hϕv, cons_false_mem_W₁_iff.mpr hϕv,
          hypercube_adj_cons_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · simp only [Bool.not_false] at hb
        rw [hb, htail]
        have hu : Fin.tail e.1 ∈ W₀ d := cons_false_mem_W₀_iff.mp hx'
        have hϕu : ϕ (Fin.tail e.1) ∈ W₀ d := hϕ.1 _ hu
        exact ⟨cons_false_mem_W₀_iff.mpr hϕu, cons_true_mem_W₁_iff.mpr hϕu,
          hypercube_adj_cons_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · rcases Bool.eq_false_or_eq_true (e.1 0) with he1 | he1 <;> rw [he1] at hx' hb ⊢
      · rw [hb] at hy' ⊢
        have hv : Fin.tail e.1 ∈ W₁ d := cons_true_mem_W₀_iff.mp hx'
        have hu : Fin.tail e.2 ∈ W₀ d := cons_true_mem_W₁_iff.mp hy'
        have hed : (ϕ (Fin.tail e.2), ϕ (Fin.tail e.1)) ∈ cubeEdges d :=
          hϕ.2.2 (Fin.tail e.2, Fin.tail e.1) (mem_cubeEdges_iff.mpr ⟨hu, hv, hadj'.symm⟩)
        rcases mem_cubeEdges_iff.mp hed with ⟨hϕu, hϕv, hϕadj⟩
        exact ⟨cons_true_mem_W₀_iff.mpr hϕv, cons_true_mem_W₁_iff.mpr hϕu,
          hypercube_adj_cons_iff.mpr (Or.inr ⟨rfl, hϕadj.symm⟩)⟩
      · rw [hb] at hy' ⊢
        have hu : Fin.tail e.1 ∈ W₀ d := cons_false_mem_W₀_iff.mp hx'
        have hv : Fin.tail e.2 ∈ W₁ d := cons_false_mem_W₁_iff.mp hy'
        have hed : (ϕ (Fin.tail e.1), ϕ (Fin.tail e.2)) ∈ cubeEdges d :=
          hϕ.2.2 (Fin.tail e.1, Fin.tail e.2) (mem_cubeEdges_iff.mpr ⟨hu, hv, hadj'⟩)
        rcases mem_cubeEdges_iff.mp hed with ⟨hϕu, hϕv, hϕadj⟩
        exact ⟨cons_false_mem_W₀_iff.mpr hϕu, cons_false_mem_W₁_iff.mpr hϕv,
          hypercube_adj_cons_iff.mpr (Or.inr ⟨rfl, hϕadj⟩)⟩

/-- Step 1 reduction identity (`Q_{d+1}` sum rewritten as a `Q_d` sum over `(α × β, α × β)`). -/
private theorem hatamiSum_step1_eq (d : ℕ) {α β : Type*} [Fintype α] [Fintype β]
    (f : (Fin (d + 1) → Bool) → α → ℝ)
    (g : (Fin (d + 1) → Bool) → β → ℝ)
    (we : ((Fin (d + 1) → Bool) × (Fin (d + 1) → Bool)) → α → β → ℝ)
    (ϕ : (Fin d → Bool) → (Fin d → Bool)) :
    let f' : (Fin d → Bool) → (α × β) → ℝ := fun u xy ↦
      f (consBool false u) xy.1 * g (consBool true u) xy.2 *
      we (consBool false u, consBool true u) xy.1 xy.2
    let g' : (Fin d → Bool) → (α × β) → ℝ := fun v xy ↦
      f (consBool true v) xy.1 * g (consBool false v) xy.2 *
      we (consBool true v, consBool false v) xy.1 xy.2
    let we' : ((Fin d → Bool) × (Fin d → Bool)) → (α × β) → (α × β) → ℝ := fun e xy₁ xy₂ ↦
      we (consBool false e.1, consBool false e.2) xy₁.1 xy₂.2 *
      we (consBool true e.2, consBool true e.1) xy₂.1 xy₁.2
    hatamiSum (d + 1) f g we (liftStep1 ϕ) = hatamiSum d f' g' we' ϕ := by
  intro f' g' we'
  have hmem_u0 : ∀ {x : Fin (d + 1) → Bool}, x ∈ W₀ (d + 1) → x 0 = false → Fin.tail x ∈ W₀ d := by
    intro x hx hx0
    rw [← consBool_self_tail x, hx0] at hx
    exact cons_false_mem_W₀_iff.mp hx
  have hmem_u1 : ∀ {x : Fin (d + 1) → Bool}, x ∈ W₀ (d + 1) → x 0 = true → Fin.tail x ∈ W₁ d := by
    intro x hx hx0
    rw [← consBool_self_tail x, hx0] at hx
    exact cons_true_mem_W₀_iff.mp hx
  have hmem_v1 : ∀ {y : Fin (d + 1) → Bool}, y ∈ W₁ (d + 1) → y 0 = true → Fin.tail y ∈ W₀ d := by
    intro y hy hy0
    rw [← consBool_self_tail y, hy0] at hy
    exact cons_true_mem_W₁_iff.mp hy
  have hmem_v0 : ∀ {y : Fin (d + 1) → Bool}, y ∈ W₁ (d + 1) → y 0 = false → Fin.tail y ∈ W₁ d := by
    intro y hy hy0
    rw [← consBool_self_tail y, hy0] at hy
    exact cons_false_mem_W₁_iff.mp hy
  let toAssign : BipAssignment d (α × β) (α × β) ≃ BipAssignment (d + 1) α β :=
    { toFun := fun P ↦
        (fun x ↦ if hx0 : x.1 0 = false then
            (P.1 ⟨Fin.tail x.1, hmem_u0 x.2 hx0⟩).1
          else
            (P.2 ⟨Fin.tail x.1, hmem_u1 x.2 (Bool.eq_true_of_not_eq_false hx0)⟩).1,
         fun y ↦ if hy0 : y.1 0 = true then
            (P.1 ⟨Fin.tail y.1, hmem_v1 y.2 hy0⟩).2
          else
            (P.2 ⟨Fin.tail y.1, hmem_v0 y.2 (Bool.eq_false_iff.mpr hy0)⟩).2)
      invFun := fun p ↦
        (fun u ↦ (p.1 ⟨consBool false u.1, cons_false_mem_W₀_iff.mpr u.2⟩,
                  p.2 ⟨consBool true u.1, cons_true_mem_W₁_iff.mpr u.2⟩),
         fun v ↦ (p.1 ⟨consBool true v.1, cons_true_mem_W₀_iff.mpr v.2⟩,
                  p.2 ⟨consBool false v.1, cons_false_mem_W₁_iff.mpr v.2⟩))
      left_inv := fun P ↦ by
        ext u <;> simp
      right_inv := fun p ↦ by
        ext x
        · dsimp only
          split_ifs with hx0
          · exact congrArg p.1 (Subtype.ext (by dsimp only; rw [← hx0, consBool_self_tail]))
          · have hxt : x.1 0 = true := Bool.eq_true_of_not_eq_false hx0
            exact congrArg p.1 (Subtype.ext (by dsimp only; rw [← hxt, consBool_self_tail]))
        · dsimp only
          split_ifs with hy0
          · exact congrArg p.2 (Subtype.ext (by dsimp only; rw [← hy0, consBool_self_tail]))
          · have hyf : x.1 0 = false := Bool.eq_false_iff.mpr hy0
            exact congrArg p.2 (Subtype.ext (by dsimp only; rw [← hyf, consBool_self_tail])) }
  unfold hatamiSum
  symm
  refine Fintype.sum_equiv toAssign _ _ (fun P ↦ ?_)
  symm
  set p := toAssign P
  have hp_u0 : ∀ u : {u // u ∈ W₀ d},
      p.1 ⟨consBool false u.1, cons_false_mem_W₀_iff.mpr u.2⟩ = (P.1 u).1 := by
    intro u; simp [p, toAssign]
  have hp_u1 : ∀ u : {u // u ∈ W₀ d},
      p.2 ⟨consBool true u.1, cons_true_mem_W₁_iff.mpr u.2⟩ = (P.1 u).2 := by
    intro u; simp [p, toAssign]
  have hp_v1 : ∀ v : {v // v ∈ W₁ d},
      p.1 ⟨consBool true v.1, cons_true_mem_W₀_iff.mpr v.2⟩ = (P.2 v).1 := by
    intro v; simp [p, toAssign]
  have hp_v0 : ∀ v : {v // v ∈ W₁ d},
      p.2 ⟨consBool false v.1, cons_false_mem_W₁_iff.mpr v.2⟩ = (P.2 v).2 := by
    intro v; simp [p, toAssign]
  unfold hatamiTerm
  -- Split W₀ (d + 1)
  have hW₀_prod : (∏ x : {x // x ∈ W₀ (d + 1)}, f (liftStep1 ϕ x.1) (p.1 x)) =
      (∏ u : {u // u ∈ W₀ d}, f (consBool false (ϕ u.1)) (P.1 u).1) *
      (∏ v : {v // v ∈ W₁ d}, f (consBool true (ϕ v.1)) (P.2 v).1) := by
    let Fu : (Fin (d + 1) → Bool) → ℝ := fun x ↦
      if hx : x ∈ W₀ (d + 1) then f (liftStep1 ϕ x) (p.1 ⟨x, hx⟩) else 1
    have hatt : (∏ x : {x // x ∈ W₀ (d + 1)}, f (liftStep1 ϕ x.1) (p.1 x)) =
        ∏ x ∈ W₀ (d + 1), Fu x := by
      rw [← Finset.prod_attach (W₀ (d + 1)) Fu]
      rw [← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun x _ ↦ ?_)
      simp [Fu, x.2]
    have hsplit : W₀ (d + 1) =
        (W₀ d).image (consBool false) ∪ (W₁ d).image (consBool true) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0
        · right; refine ⟨Fin.tail x, hmem_u1 hx hx0, ?_⟩; rw [← hx0, consBool_self_tail]
        · left; refine ⟨Fin.tail x, hmem_u0 hx hx0, ?_⟩; rw [← hx0, consBool_self_tail]
      · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact cons_false_mem_W₀_iff.mpr hu
        · exact cons_true_mem_W₀_iff.mpr hv
    have hdisj : Disjoint ((W₀ d).image (consBool false)) ((W₁ d).image (consBool true)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨u, _, hEq1⟩
      rcases Finset.mem_image.mp hx2 with ⟨v, _, hEq2⟩
      have := congrFun (hEq1.trans hEq2.symm) 0
      dsimp at this
      exact Bool.noConfusion this
    rw [hatt, hsplit, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h ↦ (consBool_injective2.mp h).2),
      Finset.prod_image (fun _ _ _ _ h ↦ (consBool_injective2.mp h).2)]
    congr 1
    · rw [← Finset.prod_attach (W₀ d), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun u _ ↦ ?_)
      have hu' : consBool false u.1 ∈ W₀ (d + 1) := cons_false_mem_W₀_iff.mpr u.2
      dsimp only [Fu]
      rw [dif_pos hu', liftStep1_cons, hp_u0 u]
    · rw [← Finset.prod_attach (W₁ d), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun v _ ↦ ?_)
      have hv' : consBool true v.1 ∈ W₀ (d + 1) := cons_true_mem_W₀_iff.mpr v.2
      dsimp only [Fu]
      rw [dif_pos hv', liftStep1_cons, hp_v1 v]
  -- Split W₁ (d + 1)
  have hW₁_prod : (∏ y : {y // y ∈ W₁ (d + 1)}, g (liftStep1 ϕ y.1) (p.2 y)) =
      (∏ u : {u // u ∈ W₀ d}, g (consBool true (ϕ u.1)) (P.1 u).2) *
      (∏ v : {v // v ∈ W₁ d}, g (consBool false (ϕ v.1)) (P.2 v).2) := by
    let Fv : (Fin (d + 1) → Bool) → ℝ := fun y ↦
      if hy : y ∈ W₁ (d + 1) then g (liftStep1 ϕ y) (p.2 ⟨y, hy⟩) else 1
    have hatt : (∏ y : {y // y ∈ W₁ (d + 1)}, g (liftStep1 ϕ y.1) (p.2 y)) =
        ∏ y ∈ W₁ (d + 1), Fv y := by
      rw [← Finset.prod_attach (W₁ (d + 1)) Fv, ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun y _ ↦ ?_)
      simp [Fv, y.2]
    have hsplit : W₁ (d + 1) =
        (W₀ d).image (consBool true) ∪ (W₁ d).image (consBool false) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · intro hy
        rcases Bool.eq_false_or_eq_true (y 0) with hy0 | hy0
        · left; refine ⟨Fin.tail y, hmem_v1 hy hy0, ?_⟩; rw [← hy0, consBool_self_tail]
        · right; refine ⟨Fin.tail y, hmem_v0 hy hy0, ?_⟩; rw [← hy0, consBool_self_tail]
      · rintro (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
        · exact cons_true_mem_W₁_iff.mpr hu
        · exact cons_false_mem_W₁_iff.mpr hv
    have hdisj : Disjoint ((W₀ d).image (consBool true)) ((W₁ d).image (consBool false)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨u, _, hEq1⟩
      rcases Finset.mem_image.mp hy2 with ⟨v, _, hEq2⟩
      have := congrFun (hEq1.trans hEq2.symm) 0
      dsimp at this
      exact Bool.noConfusion this
    rw [hatt, hsplit, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h ↦ (consBool_injective2.mp h).2),
      Finset.prod_image (fun _ _ _ _ h ↦ (consBool_injective2.mp h).2)]
    congr 1
    · rw [← Finset.prod_attach (W₀ d), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun u _ ↦ ?_)
      have hu' : consBool true u.1 ∈ W₁ (d + 1) := cons_true_mem_W₁_iff.mpr u.2
      dsimp only [Fv]
      rw [dif_pos hu', liftStep1_cons, hp_u1 u]
    · rw [← Finset.prod_attach (W₁ d), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun v _ ↦ ?_)
      have hv' : consBool false v.1 ∈ W₁ (d + 1) := cons_false_mem_W₁_iff.mpr v.2
      dsimp only [Fv]
      rw [dif_pos hv', liftStep1_cons, hp_v0 v]
  -- Split cubeEdges (d + 1)
  have hE_prod : (∏ e ∈ (cubeEdges (d + 1)).attach,
      we (liftStep1 ϕ e.1.1, liftStep1 ϕ e.1.2)
        (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
        (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩)) =
      ((∏ u : {u // u ∈ W₀ d},
          we (consBool false (ϕ u.1), consBool true (ϕ u.1)) (P.1 u).1 (P.1 u).2) *
       (∏ v : {v // v ∈ W₁ d},
          we (consBool true (ϕ v.1), consBool false (ϕ v.1)) (P.2 v).1 (P.2 v).2)) *
      ((∏ e ∈ (cubeEdges d).attach,
          we (consBool false (ϕ e.1.1), consBool false (ϕ e.1.2))
            (P.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩).1
            (P.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩).2) *
       (∏ e ∈ (cubeEdges d).attach,
          we (consBool true (ϕ e.1.2), consBool true (ϕ e.1.1))
            (P.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩).1
            (P.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩).2)) := by
    let Fe : ((Fin (d + 1) → Bool) × (Fin (d + 1) → Bool)) → ℝ := fun e ↦
      if he : e ∈ cubeEdges (d + 1) then
        we (liftStep1 ϕ e.1, liftStep1 ϕ e.2)
          (p.1 ⟨e.1, mem_W₀_of_mem_cubeEdges he⟩)
          (p.2 ⟨e.2, mem_W₁_of_mem_cubeEdges he⟩)
      else 1
    have hatt : (∏ e ∈ (cubeEdges (d + 1)).attach,
        we (liftStep1 ϕ e.1.1, liftStep1 ϕ e.1.2)
          (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
          (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩)) =
        ∏ e ∈ cubeEdges (d + 1), Fe e := by
      rw [← Finset.prod_attach (cubeEdges (d + 1)) Fe]
      refine Finset.prod_congr rfl (fun e _ ↦ ?_)
      simp [Fe, e.2]
    let c₀ : (Fin d → Bool) → (Fin (d + 1) → Bool) × (Fin (d + 1) → Bool) :=
      fun u ↦ (consBool false u, consBool true u)
    let c₁ : (Fin d → Bool) → (Fin (d + 1) → Bool) × (Fin (d + 1) → Bool) :=
      fun v ↦ (consBool true v, consBool false v)
    let p₀ : ((Fin d → Bool) × (Fin d → Bool)) → (Fin (d + 1) → Bool) × (Fin (d + 1) → Bool) :=
      fun e ↦ (consBool false e.1, consBool false e.2)
    let p₁ : ((Fin d → Bool) × (Fin d → Bool)) → (Fin (d + 1) → Bool) × (Fin (d + 1) → Bool) :=
      fun e ↦ (consBool true e.2, consBool true e.1)
    have hc₀ : Function.Injective c₀ :=
      fun _ _ h ↦ (consBool_injective2.mp (Prod.mk.inj h).1).2
    have hc₁ : Function.Injective c₁ :=
      fun _ _ h ↦ (consBool_injective2.mp (Prod.mk.inj h).1).2
    have hp₀ : Function.Injective p₀ :=
      fun _ _ h ↦ Prod.ext (consBool_injective2.mp (Prod.mk.inj h).1).2
        (consBool_injective2.mp (Prod.mk.inj h).2).2
    have hp₁ : Function.Injective p₁ :=
      fun _ _ h ↦ Prod.ext (consBool_injective2.mp (Prod.mk.inj h).2).2
        (consBool_injective2.mp (Prod.mk.inj h).1).2
    have hsplit : cubeEdges (d + 1) =
        ((W₀ d).image c₀ ∪ (W₁ d).image c₁) ∪
        ((cubeEdges d).image p₀ ∪ (cubeEdges d).image p₁) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · intro he
        rcases mem_cubeEdges_iff.mp he with ⟨hx, hy, hadj⟩
        have hx_eta := consBool_self_tail x
        have hy_eta := consBool_self_tail y
        rw [← hx_eta, ← hy_eta] at hadj
        rcases hypercube_adj_cons_iff.mp hadj with ⟨hb, htail⟩ | ⟨hb, hadj'⟩
        · left
          rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0
          · right
            refine ⟨Fin.tail x, hmem_u1 hx hx0, Prod.ext ?_ ?_⟩
            · dsimp only [c₁]; rw [← hx0, hx_eta]
            · dsimp only [c₁]; rw [hx0] at hb; simp at hb; rw [hb.symm, ← htail, hy_eta]
          · left
            refine ⟨Fin.tail x, hmem_u0 hx hx0, Prod.ext ?_ ?_⟩
            · dsimp only [c₀]; rw [← hx0, hx_eta]
            · dsimp only [c₀]; rw [hx0] at hb; simp at hb; rw [hb.symm, ← htail, hy_eta]
        · right
          rcases Bool.eq_false_or_eq_true (x 0) with hx0 | hx0
          · right
            have hy0 : y 0 = true := hb.trans hx0
            refine ⟨(Fin.tail y, Fin.tail x),
              mem_cubeEdges_iff.mpr ⟨hmem_v1 hy hy0, hmem_u1 hx hx0, hadj'.symm⟩, Prod.ext ?_ ?_⟩
            · dsimp only [p₁]; rw [← hx0, hx_eta]
            · dsimp only [p₁]; rw [← hy0, hy_eta]
          · left
            have hy0 : y 0 = false := hb.trans hx0
            refine ⟨(Fin.tail x, Fin.tail y),
              mem_cubeEdges_iff.mpr ⟨hmem_u0 hx hx0, hmem_v0 hy hy0, hadj'⟩, Prod.ext ?_ ?_⟩
            · dsimp only [p₀]; rw [← hx0, hx_eta]
            · dsimp only [p₀]; rw [← hy0, hy_eta]
      · rintro ((⟨u, hu, hEq⟩ | ⟨v, hv, hEq⟩) | (⟨e, he, hEq⟩ | ⟨e, he, hEq⟩))
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact mem_cubeEdges_iff.mpr ⟨cons_false_mem_W₀_iff.mpr hu, cons_true_mem_W₁_iff.mpr hu,
            hypercube_adj_cons_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          exact mem_cubeEdges_iff.mpr ⟨cons_true_mem_W₀_iff.mpr hv, cons_false_mem_W₁_iff.mpr hv,
            hypercube_adj_cons_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rcases mem_cubeEdges_iff.mp he with ⟨hu, hv, hadj⟩
          exact mem_cubeEdges_iff.mpr ⟨cons_false_mem_W₀_iff.mpr hu, cons_false_mem_W₁_iff.mpr hv,
            hypercube_adj_cons_iff.mpr (Or.inr ⟨rfl, hadj⟩)⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rcases mem_cubeEdges_iff.mp he with ⟨hu, hv, hadj⟩
          exact mem_cubeEdges_iff.mpr ⟨cons_true_mem_W₀_iff.mpr hv, cons_true_mem_W₁_iff.mpr hu,
            hypercube_adj_cons_iff.mpr (Or.inr ⟨rfl, hadj.symm⟩)⟩
    have hdisjC : Disjoint ((W₀ d).image c₀) ((W₁ d).image c₁) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u, _, hEq1⟩
      rcases Finset.mem_image.mp h2 with ⟨v, _, hEq2⟩
      have := congrFun (Prod.mk.inj (hEq1.trans hEq2.symm)).1 0
      dsimp [c₀, c₁] at this
      exact Bool.noConfusion this
    have hdisjP : Disjoint ((cubeEdges d).image p₀) ((cubeEdges d).image p₁) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨e1, _, hEq1⟩
      rcases Finset.mem_image.mp h2 with ⟨e2, _, hEq2⟩
      have := congrFun (Prod.mk.inj (hEq1.trans hEq2.symm)).1 0
      dsimp [p₀, p₁] at this
      exact Bool.noConfusion this
    have hdisjCP : Disjoint ((W₀ d).image c₀ ∪ (W₁ d).image c₁)
        ((cubeEdges d).image p₀ ∪ (cubeEdges d).image p₁) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      have hneq : x 0 ≠ y 0 := by
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_image.mp h1 with ⟨u, _, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hx, hy⟩
          rw [← hx, ← hy]; dsimp [c₀]; decide
        · rcases Finset.mem_image.mp h1 with ⟨v, _, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hx, hy⟩
          rw [← hx, ← hy]; dsimp [c₁]; decide
      have heq : x 0 = y 0 := by
        rcases Finset.mem_union.mp h2 with h2 | h2
        · rcases Finset.mem_image.mp h2 with ⟨e, _, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hx, hy⟩
          rw [← hx, ← hy]; rfl
        · rcases Finset.mem_image.mp h2 with ⟨e, _, hEq⟩
          rcases Prod.mk.inj hEq with ⟨hx, hy⟩
          rw [← hx, ← hy]; rfl
      exact hneq heq
    rw [hatt, hsplit, Finset.prod_union hdisjCP, Finset.prod_union hdisjC, Finset.prod_union hdisjP,
      Finset.prod_image (fun _ _ _ _ h ↦ hc₀ h),
      Finset.prod_image (fun _ _ _ _ h ↦ hc₁ h),
      Finset.prod_image (fun _ _ _ _ h ↦ hp₀ h),
      Finset.prod_image (fun _ _ _ _ h ↦ hp₁ h)]
    congr 1
    · congr 1
      · rw [← Finset.prod_attach (W₀ d), ← Finset.univ_eq_attach]
        refine Finset.prod_congr rfl (fun u _ ↦ ?_)
        have he : c₀ u.1 ∈ cubeEdges (d + 1) :=
          mem_cubeEdges_iff.mpr ⟨cons_false_mem_W₀_iff.mpr u.2, cons_true_mem_W₁_iff.mpr u.2,
            hypercube_adj_cons_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
        dsimp only [Fe, c₀]
        rw [dif_pos he, liftStep1_cons, liftStep1_cons, hp_u0 u, hp_u1 u]
      · rw [← Finset.prod_attach (W₁ d), ← Finset.univ_eq_attach]
        refine Finset.prod_congr rfl (fun v _ ↦ ?_)
        have he : c₁ v.1 ∈ cubeEdges (d + 1) :=
          mem_cubeEdges_iff.mpr ⟨cons_true_mem_W₀_iff.mpr v.2, cons_false_mem_W₁_iff.mpr v.2,
            hypercube_adj_cons_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩
        dsimp only [Fe, c₁]
        rw [dif_pos he, liftStep1_cons, liftStep1_cons, hp_v1 v, hp_v0 v]
    · congr 1
      · rw [← Finset.prod_attach (cubeEdges d)]
        refine Finset.prod_congr rfl (fun e _ ↦ ?_)
        rcases mem_cubeEdges_iff.mp e.2 with ⟨hu, hv, hadj⟩
        have he : p₀ e.1 ∈ cubeEdges (d + 1) :=
          mem_cubeEdges_iff.mpr ⟨cons_false_mem_W₀_iff.mpr hu, cons_false_mem_W₁_iff.mpr hv,
            hypercube_adj_cons_iff.mpr (Or.inr ⟨rfl, hadj⟩)⟩
        dsimp only [Fe, p₀]
        rw [dif_pos he, liftStep1_cons, liftStep1_cons, hp_u0 ⟨e.1.1, hu⟩, hp_v0 ⟨e.1.2, hv⟩]
      · rw [← Finset.prod_attach (cubeEdges d)]
        refine Finset.prod_congr rfl (fun e _ ↦ ?_)
        rcases mem_cubeEdges_iff.mp e.2 with ⟨hu, hv, hadj⟩
        have he : p₁ e.1 ∈ cubeEdges (d + 1) :=
          mem_cubeEdges_iff.mpr ⟨cons_true_mem_W₀_iff.mpr hv, cons_true_mem_W₁_iff.mpr hu,
            hypercube_adj_cons_iff.mpr (Or.inr ⟨rfl, hadj.symm⟩)⟩
        dsimp only [Fe, p₁]
        rw [dif_pos he, liftStep1_cons, liftStep1_cons, hp_v1 ⟨e.1.2, hv⟩, hp_u1 ⟨e.1.1, hu⟩]
  rw [hW₀_prod, hW₁_prod, hE_prod]
  have hf'_prod : (∏ u : {u // u ∈ W₀ d}, f' (ϕ u.1) (P.1 u)) =
      (∏ u : {u // u ∈ W₀ d}, f (consBool false (ϕ u.1)) (P.1 u).1) *
      (∏ u : {u // u ∈ W₀ d}, g (consBool true (ϕ u.1)) (P.1 u).2) *
      (∏ u : {u // u ∈ W₀ d},
        we (consBool false (ϕ u.1), consBool true (ϕ u.1)) (P.1 u).1 (P.1 u).2) := by
    simp only [f', Finset.prod_mul_distrib]
  have hg'_prod : (∏ v : {v // v ∈ W₁ d}, g' (ϕ v.1) (P.2 v)) =
      (∏ v : {v // v ∈ W₁ d}, f (consBool true (ϕ v.1)) (P.2 v).1) *
      (∏ v : {v // v ∈ W₁ d}, g (consBool false (ϕ v.1)) (P.2 v).2) *
      (∏ v : {v // v ∈ W₁ d},
        we (consBool true (ϕ v.1), consBool false (ϕ v.1)) (P.2 v).1 (P.2 v).2) := by
    simp only [g', Finset.prod_mul_distrib]
  have hwe'_prod : (∏ e ∈ (cubeEdges d).attach,
      we' (ϕ e.1.1, ϕ e.1.2)
        (P.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
        (P.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩)) =
      (∏ e ∈ (cubeEdges d).attach,
        we (consBool false (ϕ e.1.1), consBool false (ϕ e.1.2))
          (P.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩).1
          (P.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩).2) *
      (∏ e ∈ (cubeEdges d).attach,
        we (consBool true (ϕ e.1.2), consBool true (ϕ e.1.1))
          (P.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩).1
          (P.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩).2) := by
    simp only [we', Finset.prod_mul_distrib]
  rw [hf'_prod, hg'_prod, hwe'_prod]
  ring

/-- Lift a vertex map `ϕ` on `Q₂` to `Q_{m+2}` by acting on the 2-bit prefix (`ϕ × id`). -/
def liftStep2 {m : ℕ} (ϕ : (Fin 2 → Bool) → (Fin 2 → Bool))
    (x : Fin (m + 2) → Bool) : Fin (m + 2) → Bool :=
  cons2 (ϕ (pfx2 x)) (tail2 x)

@[simp]
theorem liftStep2_cons2 {m : ℕ} (ϕ : (Fin 2 → Bool) → (Fin 2 → Bool))
    (s : Fin 2 → Bool) (w : Fin m → Bool) :
    liftStep2 ϕ (cons2 s w) = cons2 (ϕ s) w := by
  simp [liftStep2]

@[simp]
theorem liftStep2_id (m : ℕ) :
    liftStep2 (id : (Fin 2 → Bool) → (Fin 2 → Bool)) =
      (id : (Fin (m + 2) → Bool) → (Fin (m + 2) → Bool)) := by
  ext x
  simp [liftStep2]

theorem cons2_injective2 {m : ℕ} {s₁ s₂ : Fin 2 → Bool} {w₁ w₂ : Fin m → Bool} :
    cons2 s₁ w₁ = cons2 s₂ w₂ ↔ s₁ = s₂ ∧ w₁ = w₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg pfx2 h, by simpa using congrArg tail2 h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem isBipEnd_liftStep2 {m : ℕ} {ϕ : (Fin 2 → Bool) → (Fin 2 → Bool)}
    (hϕ : IsBipEnd 2 ϕ) : IsBipEnd (m + 2) (liftStep2 ϕ) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_, fun e he ↦ ?_⟩
  · rw [← cons2_pfx2_tail2 x] at hx ⊢
    rw [liftStep2_cons2]
    rcases cons2_mem_W₀_iff.mp hx with ⟨hs, hw⟩ | ⟨hs, hw⟩
    · exact cons2_mem_W₀_iff.mpr (Or.inl ⟨hϕ.1 _ hs, hw⟩)
    · exact cons2_mem_W₀_iff.mpr (Or.inr ⟨hϕ.2.1 _ hs, hw⟩)
  · rw [← cons2_pfx2_tail2 y] at hy ⊢
    rw [liftStep2_cons2]
    rcases cons2_mem_W₁_iff.mp hy with ⟨hs, hw⟩ | ⟨hs, hw⟩
    · exact cons2_mem_W₁_iff.mpr (Or.inl ⟨hϕ.1 _ hs, hw⟩)
    · exact cons2_mem_W₁_iff.mpr (Or.inr ⟨hϕ.2.1 _ hs, hw⟩)
  · rcases mem_cubeEdges_iff.mp he with ⟨hx, hy, hadj⟩
    have h1 : liftStep2 ϕ e.1 = cons2 (ϕ (pfx2 e.1)) (tail2 e.1) := rfl
    have h2 : liftStep2 ϕ e.2 = cons2 (ϕ (pfx2 e.2)) (tail2 e.2) := rfl
    rw [← cons2_pfx2_tail2 e.1] at hx hadj
    rw [← cons2_pfx2_tail2 e.2] at hy hadj
    rw [mem_cubeEdges_iff, h1, h2]
    dsimp only
    rcases hypercube_adj_cons2_iff.mp hadj with ⟨hs_adj, htail⟩ | ⟨hs_eq, hw_adj⟩
    · rcases cons2_mem_W₀_iff.mp hx with ⟨hs1, hw1⟩ | ⟨hs1, hw1⟩
      · have hs2 : pfx2 e.2 ∈ W₁ 2 := mem_W₁_of_adj_of_mem_W₀ hs1 hs_adj
        have hed : (ϕ (pfx2 e.1), ϕ (pfx2 e.2)) ∈ cubeEdges 2 :=
          hϕ.2.2 (pfx2 e.1, pfx2 e.2) (mem_cubeEdges_iff.mpr ⟨hs1, hs2, hs_adj⟩)
        rcases mem_cubeEdges_iff.mp hed with ⟨hϕ1, hϕ2, hϕadj⟩
        rw [htail]
        exact ⟨cons2_mem_W₀_iff.mpr (Or.inl ⟨hϕ1, hw1⟩),
          cons2_mem_W₁_iff.mpr (Or.inr ⟨hϕ2, hw1⟩),
          hypercube_adj_cons2_iff.mpr (Or.inl ⟨hϕadj, rfl⟩)⟩
      · have hs2 : pfx2 e.2 ∈ W₀ 2 := mem_W₀_of_adj_of_mem_W₁ hs1 hs_adj.symm
        have hed : (ϕ (pfx2 e.2), ϕ (pfx2 e.1)) ∈ cubeEdges 2 :=
          hϕ.2.2 (pfx2 e.2, pfx2 e.1) (mem_cubeEdges_iff.mpr ⟨hs2, hs1, hs_adj.symm⟩)
        rcases mem_cubeEdges_iff.mp hed with ⟨hϕ2, hϕ1, hϕadj⟩
        rw [htail]
        exact ⟨cons2_mem_W₀_iff.mpr (Or.inr ⟨hϕ1, hw1⟩),
          cons2_mem_W₁_iff.mpr (Or.inl ⟨hϕ2, hw1⟩),
          hypercube_adj_cons2_iff.mpr (Or.inl ⟨hϕadj.symm, rfl⟩)⟩
    · rw [hs_eq] at hy ⊢
      rcases cons2_mem_W₀_iff.mp hx with ⟨hs1, hw1⟩ | ⟨hs1, hw1⟩
      · have hw2 : tail2 e.2 ∈ W₁ m := mem_W₁_of_adj_of_mem_W₀ hw1 hw_adj
        exact ⟨cons2_mem_W₀_iff.mpr (Or.inl ⟨hϕ.1 _ hs1, hw1⟩),
          cons2_mem_W₁_iff.mpr (Or.inl ⟨hϕ.1 _ hs1, hw2⟩),
          hypercube_adj_cons2_iff.mpr (Or.inr ⟨rfl, hw_adj⟩)⟩
      · have hw2 : tail2 e.2 ∈ W₀ m := mem_W₀_of_adj_of_mem_W₁ hw1 hw_adj.symm
        exact ⟨cons2_mem_W₀_iff.mpr (Or.inr ⟨hϕ.2.1 _ hs1, hw1⟩),
          cons2_mem_W₁_iff.mpr (Or.inr ⟨hϕ.2.1 _ hs1, hw2⟩),
          hypercube_adj_cons2_iff.mpr (Or.inr ⟨rfl, hw_adj⟩)⟩

/-- Step 2 reduction identity (`Q_{m+2}` sum rewritten as a `Q₂` sum). -/
private theorem hatamiSum_step2_eq (m : ℕ) {α β : Type*} [Fintype α] [Fintype β]
    (f : (Fin (m + 2) → Bool) → α → ℝ)
    (g : (Fin (m + 2) → Bool) → β → ℝ)
    (we : ((Fin (m + 2) → Bool) × (Fin (m + 2) → Bool)) → α → β → ℝ)
    (ϕ : (Fin 2 → Bool) → (Fin 2 → Bool)) :
    let α'' := ({u : Fin m → Bool // u ∈ W₀ m} → α) × ({v : Fin m → Bool // v ∈ W₁ m} → β)
    let β'' := ({v : Fin m → Bool // v ∈ W₁ m} → α) × ({u : Fin m → Bool // u ∈ W₀ m} → β)
    let f'' : (Fin 2 → Bool) → α'' → ℝ := fun s P ↦
      (∏ u : {u // u ∈ W₀ m}, f (cons2 s u.1) (P.1 u)) *
      (∏ v : {v // v ∈ W₁ m}, g (cons2 s v.1) (P.2 v)) *
      (∏ e ∈ (cubeEdges m).attach,
        we (cons2 s e.1.1, cons2 s e.1.2)
          (P.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
          (P.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩))
    let g'' : (Fin 2 → Bool) → β'' → ℝ := fun t R ↦
      (∏ v : {v // v ∈ W₁ m}, f (cons2 t v.1) (R.1 v)) *
      (∏ u : {u // u ∈ W₀ m}, g (cons2 t u.1) (R.2 u)) *
      (∏ e ∈ (cubeEdges m).attach,
        we (cons2 t e.1.2, cons2 t e.1.1)
          (R.1 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩)
          (R.2 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩))
    let we'' : ((Fin 2 → Bool) × (Fin 2 → Bool)) → α'' → β'' → ℝ := fun e P R ↦
      (∏ u : {u // u ∈ W₀ m}, we (cons2 e.1 u.1, cons2 e.2 u.1) (P.1 u) (R.2 u)) *
      (∏ v : {v // v ∈ W₁ m}, we (cons2 e.2 v.1, cons2 e.1 v.1) (R.1 v) (P.2 v))
    hatamiSum (m + 2) f g we (liftStep2 ϕ) = hatamiSum 2 f'' g'' we'' ϕ := by
  intro α'' β'' f'' g'' we''
  have hW₀_0 : ∀ {x : Fin (m + 2) → Bool}, x ∈ W₀ (m + 2) → pfx2 x ∈ W₀ 2 → tail2 x ∈ W₀ m := by
    intro x hx hs
    rw [← cons2_pfx2_tail2 x, cons2_mem_W₀_iff] at hx
    rcases hx with ⟨_, hw⟩ | ⟨hs1, _⟩
    · exact hw
    · exact absurd hs (mem_W₁_iff_not_mem_W₀.mp hs1)
  have hW₀_1 : ∀ {x : Fin (m + 2) → Bool}, x ∈ W₀ (m + 2) → pfx2 x ∉ W₀ 2 → tail2 x ∈ W₁ m := by
    intro x hx hs
    rw [← cons2_pfx2_tail2 x, cons2_mem_W₀_iff] at hx
    rcases hx with ⟨hs0, _⟩ | ⟨_, hw⟩
    · exact absurd hs0 hs
    · exact hw
  have hW₁_0 : ∀ {y : Fin (m + 2) → Bool}, y ∈ W₁ (m + 2) → pfx2 y ∈ W₀ 2 → tail2 y ∈ W₁ m := by
    intro y hy hs
    rw [← cons2_pfx2_tail2 y, cons2_mem_W₁_iff] at hy
    rcases hy with ⟨_, hw⟩ | ⟨hs1, _⟩
    · exact hw
    · exact absurd hs (mem_W₁_iff_not_mem_W₀.mp hs1)
  have hW₁_1 : ∀ {y : Fin (m + 2) → Bool}, y ∈ W₁ (m + 2) → pfx2 y ∉ W₀ 2 → tail2 y ∈ W₀ m := by
    intro y hy hs
    rw [← cons2_pfx2_tail2 y, cons2_mem_W₁_iff] at hy
    rcases hy with ⟨hs0, _⟩ | ⟨_, hw⟩
    · exact absurd hs0 hs
    · exact hw
  let toAssign : BipAssignment 2 α'' β'' ≃ BipAssignment (m + 2) α β :=
    { toFun := fun Q ↦
        (fun x ↦ if hs : pfx2 x.1 ∈ W₀ 2 then
            (Q.1 ⟨pfx2 x.1, hs⟩).1 ⟨tail2 x.1, hW₀_0 x.2 hs⟩
          else
            (Q.2 ⟨pfx2 x.1, mem_W₁_iff_not_mem_W₀.mpr hs⟩).1 ⟨tail2 x.1, hW₀_1 x.2 hs⟩,
         fun y ↦ if hs : pfx2 y.1 ∈ W₀ 2 then
            (Q.1 ⟨pfx2 y.1, hs⟩).2 ⟨tail2 y.1, hW₁_0 y.2 hs⟩
          else
            (Q.2 ⟨pfx2 y.1, mem_W₁_iff_not_mem_W₀.mpr hs⟩).2 ⟨tail2 y.1, hW₁_1 y.2 hs⟩)
      invFun := fun p ↦
        (fun s ↦
          (fun u ↦ p.1 ⟨cons2 s.1 u.1, cons2_mem_W₀_iff.mpr (Or.inl ⟨s.2, u.2⟩)⟩,
           fun v ↦ p.2 ⟨cons2 s.1 v.1, cons2_mem_W₁_iff.mpr (Or.inl ⟨s.2, v.2⟩)⟩),
         fun t ↦
          (fun v ↦ p.1 ⟨cons2 t.1 v.1, cons2_mem_W₀_iff.mpr (Or.inr ⟨t.2, v.2⟩)⟩,
           fun u ↦ p.2 ⟨cons2 t.1 u.1, cons2_mem_W₁_iff.mpr (Or.inr ⟨t.2, u.2⟩)⟩))
      left_inv := fun Q ↦ by
        ext s u
        · simp [s.2]
        · simp [s.2]
        · simp [mem_W₁_iff_not_mem_W₀.mp s.2]
        · simp [mem_W₁_iff_not_mem_W₀.mp s.2]
      right_inv := fun p ↦ by
        ext x
        · dsimp only
          split_ifs with hs <;> exact congrArg p.1 (Subtype.ext (cons2_pfx2_tail2 x.1))
        · dsimp only
          split_ifs with hs <;> exact congrArg p.2 (Subtype.ext (cons2_pfx2_tail2 x.1)) }
  unfold hatamiSum
  symm
  refine Fintype.sum_equiv toAssign _ _ (fun Q ↦ ?_)
  symm
  set p := toAssign Q
  have hp_su : ∀ (s : {s // s ∈ W₀ 2}) (u : {u // u ∈ W₀ m}),
      p.1 ⟨cons2 s.1 u.1, cons2_mem_W₀_iff.mpr (Or.inl ⟨s.2, u.2⟩)⟩ = (Q.1 s).1 u := by
    intro s u; simp [p, toAssign, s.2]
  have hp_sv : ∀ (s : {s // s ∈ W₀ 2}) (v : {v // v ∈ W₁ m}),
      p.2 ⟨cons2 s.1 v.1, cons2_mem_W₁_iff.mpr (Or.inl ⟨s.2, v.2⟩)⟩ = (Q.1 s).2 v := by
    intro s v; simp [p, toAssign, s.2]
  have hp_tv : ∀ (t : {t // t ∈ W₁ 2}) (v : {v // v ∈ W₁ m}),
      p.1 ⟨cons2 t.1 v.1, cons2_mem_W₀_iff.mpr (Or.inr ⟨t.2, v.2⟩)⟩ = (Q.2 t).1 v := by
    intro t v; simp [p, toAssign, mem_W₁_iff_not_mem_W₀.mp t.2]
  have hp_tu : ∀ (t : {t // t ∈ W₁ 2}) (u : {u // u ∈ W₀ m}),
      p.2 ⟨cons2 t.1 u.1, cons2_mem_W₁_iff.mpr (Or.inr ⟨t.2, u.2⟩)⟩ = (Q.2 t).2 u := by
    intro t u; simp [p, toAssign, mem_W₁_iff_not_mem_W₀.mp t.2]
  unfold hatamiTerm
  -- Split W₀ (m + 2)
  have hW₀_prod : (∏ x : {x // x ∈ W₀ (m + 2)}, f (liftStep2 ϕ x.1) (p.1 x)) =
      (∏ s : {s // s ∈ W₀ 2}, ∏ u : {u // u ∈ W₀ m}, f (cons2 (ϕ s.1) u.1) ((Q.1 s).1 u)) *
      (∏ t : {t // t ∈ W₁ 2}, ∏ v : {v // v ∈ W₁ m}, f (cons2 (ϕ t.1) v.1) ((Q.2 t).1 v)) := by
    let Fu : (Fin (m + 2) → Bool) → ℝ := fun x ↦
      if hx : x ∈ W₀ (m + 2) then f (liftStep2 ϕ x) (p.1 ⟨x, hx⟩) else 1
    have hatt : (∏ x : {x // x ∈ W₀ (m + 2)}, f (liftStep2 ϕ x.1) (p.1 x)) =
        ∏ x ∈ W₀ (m + 2), Fu x := by
      rw [← Finset.prod_attach (W₀ (m + 2)) Fu, ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun x _ ↦ ?_)
      simp [Fu, x.2]
    let c₂ : ((Fin 2 → Bool) × (Fin m → Bool)) → (Fin (m + 2) → Bool) :=
      fun q ↦ cons2 q.1 q.2
    have hc₂ : Function.Injective c₂ :=
      fun _ _ h ↦ Prod.ext (cons2_injective2.mp h).1 (cons2_injective2.mp h).2
    have hsplit : W₀ (m + 2) = (W₀ 2 ×ˢ W₀ m).image c₂ ∪ (W₁ 2 ×ˢ W₁ m).image c₂ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product]
      constructor
      · intro hx
        have heta := cons2_pfx2_tail2 x
        rw [← heta, cons2_mem_W₀_iff] at hx
        rcases hx with ⟨hs, hw⟩ | ⟨hs, hw⟩
        · left; exact ⟨(pfx2 x, tail2 x), ⟨hs, hw⟩, heta⟩
        · right; exact ⟨(pfx2 x, tail2 x), ⟨hs, hw⟩, heta⟩
      · rintro (⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩ | ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩)
        · exact cons2_mem_W₀_iff.mpr (Or.inl ⟨hs, hu⟩)
        · exact cons2_mem_W₀_iff.mpr (Or.inr ⟨ht, hv⟩)
    have hdisj : Disjoint ((W₀ 2 ×ˢ W₀ m).image c₂) ((W₁ 2 ×ˢ W₁ m).image c₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨⟨s, u⟩, h1, hEq1⟩
      rcases Finset.mem_image.mp hx2 with ⟨⟨t, v⟩, h2, hEq2⟩
      have hst : t = s := (cons2_injective2.mp (hEq2.trans hEq1.symm)).1
      rw [hst] at h2
      exact (mem_W₁_iff_not_mem_W₀.mp (Finset.mem_product.mp h2).1) (Finset.mem_product.mp h1).1
    rw [hatt, hsplit, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h ↦ hc₂ h),
      Finset.prod_image (fun _ _ _ _ h ↦ hc₂ h),
      Finset.prod_product, Finset.prod_product]
    congr 1
    · rw [← Finset.prod_attach (W₀ 2), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun s _ ↦ ?_)
      rw [← Finset.prod_attach (W₀ m), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun u _ ↦ ?_)
      have hx : c₂ (s.1, u.1) ∈ W₀ (m + 2) := cons2_mem_W₀_iff.mpr (Or.inl ⟨s.2, u.2⟩)
      dsimp only [Fu, c₂]
      rw [dif_pos hx, liftStep2_cons2, hp_su s u]
    · rw [← Finset.prod_attach (W₁ 2), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun t _ ↦ ?_)
      rw [← Finset.prod_attach (W₁ m), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun v _ ↦ ?_)
      have hx : c₂ (t.1, v.1) ∈ W₀ (m + 2) := cons2_mem_W₀_iff.mpr (Or.inr ⟨t.2, v.2⟩)
      dsimp only [Fu, c₂]
      rw [dif_pos hx, liftStep2_cons2, hp_tv t v]
  -- Split W₁ (m + 2)
  have hW₁_prod : (∏ y : {y // y ∈ W₁ (m + 2)}, g (liftStep2 ϕ y.1) (p.2 y)) =
      (∏ s : {s // s ∈ W₀ 2}, ∏ v : {v // v ∈ W₁ m}, g (cons2 (ϕ s.1) v.1) ((Q.1 s).2 v)) *
      (∏ t : {t // t ∈ W₁ 2}, ∏ u : {u // u ∈ W₀ m}, g (cons2 (ϕ t.1) u.1) ((Q.2 t).2 u)) := by
    let Fv : (Fin (m + 2) → Bool) → ℝ := fun y ↦
      if hy : y ∈ W₁ (m + 2) then g (liftStep2 ϕ y) (p.2 ⟨y, hy⟩) else 1
    have hatt : (∏ y : {y // y ∈ W₁ (m + 2)}, g (liftStep2 ϕ y.1) (p.2 y)) =
        ∏ y ∈ W₁ (m + 2), Fv y := by
      rw [← Finset.prod_attach (W₁ (m + 2)) Fv, ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun y _ ↦ ?_)
      simp [Fv, y.2]
    let c₂ : ((Fin 2 → Bool) × (Fin m → Bool)) → (Fin (m + 2) → Bool) :=
      fun q ↦ cons2 q.1 q.2
    have hc₂ : Function.Injective c₂ :=
      fun _ _ h ↦ Prod.ext (cons2_injective2.mp h).1 (cons2_injective2.mp h).2
    have hsplit : W₁ (m + 2) = (W₀ 2 ×ˢ W₁ m).image c₂ ∪ (W₁ 2 ×ˢ W₀ m).image c₂ := by
      ext y
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product]
      constructor
      · intro hy
        have heta := cons2_pfx2_tail2 y
        rw [← heta, cons2_mem_W₁_iff] at hy
        rcases hy with ⟨hs, hw⟩ | ⟨hs, hw⟩
        · left; exact ⟨(pfx2 y, tail2 y), ⟨hs, hw⟩, heta⟩
        · right; exact ⟨(pfx2 y, tail2 y), ⟨hs, hw⟩, heta⟩
      · rintro (⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩ | ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩)
        · exact cons2_mem_W₁_iff.mpr (Or.inl ⟨hs, hv⟩)
        · exact cons2_mem_W₁_iff.mpr (Or.inr ⟨ht, hu⟩)
    have hdisj : Disjoint ((W₀ 2 ×ˢ W₁ m).image c₂) ((W₁ 2 ×ˢ W₀ m).image c₂) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨⟨s, v⟩, h1, hEq1⟩
      rcases Finset.mem_image.mp hy2 with ⟨⟨t, u⟩, h2, hEq2⟩
      have hst : t = s := (cons2_injective2.mp (hEq2.trans hEq1.symm)).1
      rw [hst] at h2
      exact (mem_W₁_iff_not_mem_W₀.mp (Finset.mem_product.mp h2).1) (Finset.mem_product.mp h1).1
    rw [hatt, hsplit, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h ↦ hc₂ h),
      Finset.prod_image (fun _ _ _ _ h ↦ hc₂ h),
      Finset.prod_product, Finset.prod_product]
    congr 1
    · rw [← Finset.prod_attach (W₀ 2), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun s _ ↦ ?_)
      rw [← Finset.prod_attach (W₁ m), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun v _ ↦ ?_)
      have hy : c₂ (s.1, v.1) ∈ W₁ (m + 2) := cons2_mem_W₁_iff.mpr (Or.inl ⟨s.2, v.2⟩)
      dsimp only [Fv, c₂]
      rw [dif_pos hy, liftStep2_cons2, hp_sv s v]
    · rw [← Finset.prod_attach (W₁ 2), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun t _ ↦ ?_)
      rw [← Finset.prod_attach (W₀ m), ← Finset.univ_eq_attach]
      refine Finset.prod_congr rfl (fun u _ ↦ ?_)
      have hy : c₂ (t.1, u.1) ∈ W₁ (m + 2) := cons2_mem_W₁_iff.mpr (Or.inr ⟨t.2, u.2⟩)
      dsimp only [Fv, c₂]
      rw [dif_pos hy, liftStep2_cons2, hp_tu t u]
  -- Split cubeEdges (m + 2)
  have hE_prod : (∏ e ∈ (cubeEdges (m + 2)).attach,
      we (liftStep2 ϕ e.1.1, liftStep2 ϕ e.1.2)
        (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
        (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩)) =
      ((∏ e₂ ∈ (cubeEdges 2).attach, ∏ u : {u // u ∈ W₀ m},
          we (cons2 (ϕ e₂.1.1) u.1, cons2 (ϕ e₂.1.2) u.1)
            ((Q.1 ⟨e₂.1.1, mem_W₀_of_mem_cubeEdges e₂.2⟩).1 u)
            ((Q.2 ⟨e₂.1.2, mem_W₁_of_mem_cubeEdges e₂.2⟩).2 u)) *
       (∏ e₂ ∈ (cubeEdges 2).attach, ∏ v : {v // v ∈ W₁ m},
          we (cons2 (ϕ e₂.1.2) v.1, cons2 (ϕ e₂.1.1) v.1)
            ((Q.2 ⟨e₂.1.2, mem_W₁_of_mem_cubeEdges e₂.2⟩).1 v)
            ((Q.1 ⟨e₂.1.1, mem_W₀_of_mem_cubeEdges e₂.2⟩).2 v))) *
      ((∏ s : {s // s ∈ W₀ 2}, ∏ em ∈ (cubeEdges m).attach,
          we (cons2 (ϕ s.1) em.1.1, cons2 (ϕ s.1) em.1.2)
            ((Q.1 s).1 ⟨em.1.1, mem_W₀_of_mem_cubeEdges em.2⟩)
            ((Q.1 s).2 ⟨em.1.2, mem_W₁_of_mem_cubeEdges em.2⟩)) *
       (∏ t : {t // t ∈ W₁ 2}, ∏ em ∈ (cubeEdges m).attach,
          we (cons2 (ϕ t.1) em.1.2, cons2 (ϕ t.1) em.1.1)
            ((Q.2 t).1 ⟨em.1.2, mem_W₁_of_mem_cubeEdges em.2⟩)
            ((Q.2 t).2 ⟨em.1.1, mem_W₀_of_mem_cubeEdges em.2⟩))) := by
    let Fe : ((Fin (m + 2) → Bool) × (Fin (m + 2) → Bool)) → ℝ := fun e ↦
      if he : e ∈ cubeEdges (m + 2) then
        we (liftStep2 ϕ e.1, liftStep2 ϕ e.2)
          (p.1 ⟨e.1, mem_W₀_of_mem_cubeEdges he⟩)
          (p.2 ⟨e.2, mem_W₁_of_mem_cubeEdges he⟩)
      else 1
    have hatt : (∏ e ∈ (cubeEdges (m + 2)).attach,
        we (liftStep2 ϕ e.1.1, liftStep2 ϕ e.1.2)
          (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
          (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩)) =
        ∏ e ∈ cubeEdges (m + 2), Fe e := by
      rw [← Finset.prod_attach (cubeEdges (m + 2)) Fe]
      refine Finset.prod_congr rfl (fun e _ ↦ ?_)
      simp [Fe, e.2]
    let c₀ : (((Fin 2 → Bool) × (Fin 2 → Bool)) × (Fin m → Bool)) →
        ((Fin (m + 2) → Bool) × (Fin (m + 2) → Bool)) :=
      fun q ↦ (cons2 q.1.1 q.2, cons2 q.1.2 q.2)
    let c₁ : (((Fin 2 → Bool) × (Fin 2 → Bool)) × (Fin m → Bool)) →
        ((Fin (m + 2) → Bool) × (Fin (m + 2) → Bool)) :=
      fun q ↦ (cons2 q.1.2 q.2, cons2 q.1.1 q.2)
    let p₀ : ((Fin 2 → Bool) × ((Fin m → Bool) × (Fin m → Bool))) →
        ((Fin (m + 2) → Bool) × (Fin (m + 2) → Bool)) :=
      fun q ↦ (cons2 q.1 q.2.1, cons2 q.1 q.2.2)
    let p₁ : ((Fin 2 → Bool) × ((Fin m → Bool) × (Fin m → Bool))) →
        ((Fin (m + 2) → Bool) × (Fin (m + 2) → Bool)) :=
      fun q ↦ (cons2 q.1 q.2.2, cons2 q.1 q.2.1)
    have hc₀ : Function.Injective c₀ := fun _ _ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Prod.ext (cons2_injective2.mp h1).1 (cons2_injective2.mp h2).1)
        (cons2_injective2.mp h1).2
    have hc₁ : Function.Injective c₁ := fun _ _ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (Prod.ext (cons2_injective2.mp h2).1 (cons2_injective2.mp h1).1)
        (cons2_injective2.mp h1).2
    have hp₀ : Function.Injective p₀ := fun _ _ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (cons2_injective2.mp h1).1
        (Prod.ext (cons2_injective2.mp h1).2 (cons2_injective2.mp h2).2)
    have hp₁ : Function.Injective p₁ := fun _ _ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (cons2_injective2.mp h1).1
        (Prod.ext (cons2_injective2.mp h2).2 (cons2_injective2.mp h1).2)
    have hsplit : cubeEdges (m + 2) =
        ((cubeEdges 2 ×ˢ W₀ m).image c₀ ∪ (cubeEdges 2 ×ˢ W₁ m).image c₁) ∪
        ((W₀ 2 ×ˢ cubeEdges m).image p₀ ∪ (W₁ 2 ×ˢ cubeEdges m).image p₁) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product]
      constructor
      · intro he
        rcases mem_cubeEdges_iff.mp he with ⟨hx, hy, hadj⟩
        have hx_eta := cons2_pfx2_tail2 x
        have hy_eta := cons2_pfx2_tail2 y
        rw [← hx_eta, ← hy_eta] at hadj
        rcases hypercube_adj_cons2_iff.mp hadj with ⟨hs_adj, htail⟩ | ⟨hs_eq, hw_adj⟩
        · left
          by_cases hs0 : pfx2 x ∈ W₀ 2
          · left
            have hs1 : pfx2 y ∈ W₁ 2 := mem_W₁_of_adj_of_mem_W₀ hs0 hs_adj
            refine ⟨((pfx2 x, pfx2 y), tail2 x),
              ⟨mem_cubeEdges_iff.mpr ⟨hs0, hs1, hs_adj⟩, hW₀_0 hx hs0⟩, Prod.ext hx_eta ?_⟩
            dsimp only [c₀]; rw [← htail]; exact hy_eta
          · right
            have hs1 : pfx2 x ∈ W₁ 2 := mem_W₁_iff_not_mem_W₀.mpr hs0
            have hs2 : pfx2 y ∈ W₀ 2 := mem_W₀_of_adj_of_mem_W₁ hs1 hs_adj.symm
            refine ⟨((pfx2 y, pfx2 x), tail2 x),
              ⟨mem_cubeEdges_iff.mpr ⟨hs2, hs1, hs_adj.symm⟩, hW₀_1 hx hs0⟩, Prod.ext hx_eta ?_⟩
            dsimp only [c₁]; rw [← htail]; exact hy_eta
        · right
          by_cases hs0 : pfx2 x ∈ W₀ 2
          · left
            have hy_s0 : pfx2 y ∈ W₀ 2 := hs_eq.symm ▸ hs0
            refine ⟨(pfx2 x, (tail2 x, tail2 y)),
              ⟨hs0, mem_cubeEdges_iff.mpr ⟨hW₀_0 hx hs0, hW₁_0 hy hy_s0, hw_adj⟩⟩,
              Prod.ext hx_eta ?_⟩
            dsimp only [p₀]; rw [← hs_eq]; exact hy_eta
          · right
            have hs1 : pfx2 x ∈ W₁ 2 := mem_W₁_iff_not_mem_W₀.mpr hs0
            have hy_s0 : pfx2 y ∉ W₀ 2 := hs_eq.symm ▸ hs0
            refine ⟨(pfx2 x, (tail2 y, tail2 x)),
              ⟨hs1, mem_cubeEdges_iff.mpr ⟨hW₁_1 hy hy_s0, hW₀_1 hx hs0, hw_adj.symm⟩⟩,
              Prod.ext hx_eta ?_⟩
            dsimp only [p₁]; rw [← hs_eq]; exact hy_eta
      · rintro ((⟨⟨e₂, u⟩, ⟨he₂, hu⟩, hEq⟩ | ⟨⟨e₂, v⟩, ⟨he₂, hv⟩, hEq⟩) |
                (⟨⟨s, em⟩, ⟨hs, hem⟩, hEq⟩ | ⟨⟨t, em⟩, ⟨ht, hem⟩, hEq⟩))
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rcases mem_cubeEdges_iff.mp he₂ with ⟨hs, ht, hadj⟩
          exact mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inl ⟨hs, hu⟩),
            cons2_mem_W₁_iff.mpr (Or.inr ⟨ht, hu⟩),
            hypercube_adj_cons2_iff.mpr (Or.inl ⟨hadj, rfl⟩)⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rcases mem_cubeEdges_iff.mp he₂ with ⟨hs, ht, hadj⟩
          exact mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inr ⟨ht, hv⟩),
            cons2_mem_W₁_iff.mpr (Or.inl ⟨hs, hv⟩),
            hypercube_adj_cons2_iff.mpr (Or.inl ⟨hadj.symm, rfl⟩)⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rcases mem_cubeEdges_iff.mp hem with ⟨hu, hv, hadj⟩
          exact mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inl ⟨hs, hu⟩),
            cons2_mem_W₁_iff.mpr (Or.inl ⟨hs, hv⟩),
            hypercube_adj_cons2_iff.mpr (Or.inr ⟨rfl, hadj⟩)⟩
        · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          rcases mem_cubeEdges_iff.mp hem with ⟨hu, hv, hadj⟩
          exact mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inr ⟨ht, hv⟩),
            cons2_mem_W₁_iff.mpr (Or.inr ⟨ht, hu⟩),
            hypercube_adj_cons2_iff.mpr (Or.inr ⟨rfl, hadj.symm⟩)⟩
    have hdisjC : Disjoint ((cubeEdges 2 ×ˢ W₀ m).image c₀) ((cubeEdges 2 ×ˢ W₁ m).image c₁) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨⟨e1, u⟩, hm1, hEq1⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨e2, v⟩, hm2, hEq2⟩
      have hx0 : pfx2 x ∈ W₀ 2 := by
        rw [← (Prod.mk.inj hEq1).1]; dsimp only [c₀]; rw [pfx2_cons2]
        exact mem_W₀_of_mem_cubeEdges (Finset.mem_product.mp hm1).1
      have hx1 : pfx2 x ∉ W₀ 2 := by
        rw [← (Prod.mk.inj hEq2).1]; dsimp only [c₁]; rw [pfx2_cons2]
        exact mem_W₁_iff_not_mem_W₀.mp (mem_W₁_of_mem_cubeEdges (Finset.mem_product.mp hm2).1)
      exact hx1 hx0
    have hdisjP : Disjoint ((W₀ 2 ×ˢ cubeEdges m).image p₀) ((W₁ 2 ×ˢ cubeEdges m).image p₁) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨⟨s, em1⟩, hm1, hEq1⟩
      rcases Finset.mem_image.mp h2 with ⟨⟨t, em2⟩, hm2, hEq2⟩
      have hx0 : pfx2 x ∈ W₀ 2 := by
        rw [← (Prod.mk.inj hEq1).1]; dsimp only [p₀]; rw [pfx2_cons2]
        exact (Finset.mem_product.mp hm1).1
      have hx1 : pfx2 x ∉ W₀ 2 := by
        rw [← (Prod.mk.inj hEq2).1]; dsimp only [p₁]; rw [pfx2_cons2]
        exact mem_W₁_iff_not_mem_W₀.mp (Finset.mem_product.mp hm2).1
      exact hx1 hx0
    have hdisjCP : Disjoint
        ((cubeEdges 2 ×ˢ W₀ m).image c₀ ∪ (cubeEdges 2 ×ˢ W₁ m).image c₁)
        ((W₀ 2 ×ˢ cubeEdges m).image p₀ ∪ (W₁ 2 ×ˢ cubeEdges m).image p₁) := by
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      have hne : pfx2 x ≠ pfx2 y := by
        rcases Finset.mem_union.mp h1 with h1 | h1
        · rcases Finset.mem_image.mp h1 with ⟨⟨e₂, u⟩, hm, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simp only [pfx2_cons2]
          exact (hypercube 2).ne_of_adj (adj_of_mem_cubeEdges (Finset.mem_product.mp hm).1)
        · rcases Finset.mem_image.mp h1 with ⟨⟨e₂, v⟩, hm, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
          simp only [pfx2_cons2]
          exact (hypercube 2).ne_of_adj (adj_of_mem_cubeEdges (Finset.mem_product.mp hm).1).symm
      have heq : pfx2 x = pfx2 y := by
        rcases Finset.mem_union.mp h2 with h2 | h2
        · rcases Finset.mem_image.mp h2 with ⟨⟨s, em⟩, _, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp
        · rcases Finset.mem_image.mp h2 with ⟨⟨t, em⟩, _, hEq⟩
          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; simp
      exact hne heq
    rw [hatt, hsplit, Finset.prod_union hdisjCP, Finset.prod_union hdisjC, Finset.prod_union hdisjP,
      Finset.prod_image (fun _ _ _ _ h ↦ hc₀ h),
      Finset.prod_image (fun _ _ _ _ h ↦ hc₁ h),
      Finset.prod_image (fun _ _ _ _ h ↦ hp₀ h),
      Finset.prod_image (fun _ _ _ _ h ↦ hp₁ h),
      Finset.prod_product, Finset.prod_product, Finset.prod_product, Finset.prod_product]
    congr 1
    · congr 1
      · rw [← Finset.prod_attach (cubeEdges 2)]
        refine Finset.prod_congr rfl (fun e₂ _ ↦ ?_)
        rw [← Finset.prod_attach (W₀ m), ← Finset.univ_eq_attach]
        refine Finset.prod_congr rfl (fun u _ ↦ ?_)
        rcases mem_cubeEdges_iff.mp e₂.2 with ⟨hs, ht, hadj⟩
        have he : c₀ (e₂.1, u.1) ∈ cubeEdges (m + 2) :=
          mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inl ⟨hs, u.2⟩),
            cons2_mem_W₁_iff.mpr (Or.inr ⟨ht, u.2⟩),
            hypercube_adj_cons2_iff.mpr (Or.inl ⟨hadj, rfl⟩)⟩
        dsimp only [Fe, c₀]
        rw [dif_pos he, liftStep2_cons2, liftStep2_cons2, hp_su ⟨e₂.1.1, hs⟩ u, hp_tu ⟨e₂.1.2, ht⟩ u]
      · rw [← Finset.prod_attach (cubeEdges 2)]
        refine Finset.prod_congr rfl (fun e₂ _ ↦ ?_)
        rw [← Finset.prod_attach (W₁ m), ← Finset.univ_eq_attach]
        refine Finset.prod_congr rfl (fun v _ ↦ ?_)
        rcases mem_cubeEdges_iff.mp e₂.2 with ⟨hs, ht, hadj⟩
        have he : c₁ (e₂.1, v.1) ∈ cubeEdges (m + 2) :=
          mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inr ⟨ht, v.2⟩),
            cons2_mem_W₁_iff.mpr (Or.inl ⟨hs, v.2⟩),
            hypercube_adj_cons2_iff.mpr (Or.inl ⟨hadj.symm, rfl⟩)⟩
        dsimp only [Fe, c₁]
        rw [dif_pos he, liftStep2_cons2, liftStep2_cons2, hp_tv ⟨e₂.1.2, ht⟩ v, hp_sv ⟨e₂.1.1, hs⟩ v]
    · congr 1
      · rw [← Finset.prod_attach (W₀ 2), ← Finset.univ_eq_attach]
        refine Finset.prod_congr rfl (fun s _ ↦ ?_)
        rw [← Finset.prod_attach (cubeEdges m)]
        refine Finset.prod_congr rfl (fun em _ ↦ ?_)
        rcases mem_cubeEdges_iff.mp em.2 with ⟨hu, hv, hadj⟩
        have he : p₀ (s.1, em.1) ∈ cubeEdges (m + 2) :=
          mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inl ⟨s.2, hu⟩),
            cons2_mem_W₁_iff.mpr (Or.inl ⟨s.2, hv⟩),
            hypercube_adj_cons2_iff.mpr (Or.inr ⟨rfl, hadj⟩)⟩
        dsimp only [Fe, p₀]
        rw [dif_pos he, liftStep2_cons2, liftStep2_cons2, hp_su s ⟨em.1.1, hu⟩, hp_sv s ⟨em.1.2, hv⟩]
      · rw [← Finset.prod_attach (W₁ 2), ← Finset.univ_eq_attach]
        refine Finset.prod_congr rfl (fun t _ ↦ ?_)
        rw [← Finset.prod_attach (cubeEdges m)]
        refine Finset.prod_congr rfl (fun em _ ↦ ?_)
        rcases mem_cubeEdges_iff.mp em.2 with ⟨hu, hv, hadj⟩
        have he : p₁ (t.1, em.1) ∈ cubeEdges (m + 2) :=
          mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inr ⟨t.2, hv⟩),
            cons2_mem_W₁_iff.mpr (Or.inr ⟨t.2, hu⟩),
            hypercube_adj_cons2_iff.mpr (Or.inr ⟨rfl, hadj.symm⟩)⟩
        dsimp only [Fe, p₁]
        rw [dif_pos he, liftStep2_cons2, liftStep2_cons2, hp_tv t ⟨em.1.2, hv⟩, hp_tu t ⟨em.1.1, hu⟩]
  rw [hW₀_prod, hW₁_prod, hE_prod]
  have hf''_prod : (∏ s : {s // s ∈ W₀ 2}, f'' (ϕ s.1) (Q.1 s)) =
      (∏ s : {s // s ∈ W₀ 2}, ∏ u : {u // u ∈ W₀ m}, f (cons2 (ϕ s.1) u.1) ((Q.1 s).1 u)) *
      (∏ s : {s // s ∈ W₀ 2}, ∏ v : {v // v ∈ W₁ m}, g (cons2 (ϕ s.1) v.1) ((Q.1 s).2 v)) *
      (∏ s : {s // s ∈ W₀ 2}, ∏ em ∈ (cubeEdges m).attach,
        we (cons2 (ϕ s.1) em.1.1, cons2 (ϕ s.1) em.1.2)
          ((Q.1 s).1 ⟨em.1.1, mem_W₀_of_mem_cubeEdges em.2⟩)
          ((Q.1 s).2 ⟨em.1.2, mem_W₁_of_mem_cubeEdges em.2⟩)) := by
    simp only [f'', Finset.prod_mul_distrib]
  have hg''_prod : (∏ t : {t // t ∈ W₁ 2}, g'' (ϕ t.1) (Q.2 t)) =
      (∏ t : {t // t ∈ W₁ 2}, ∏ v : {v // v ∈ W₁ m}, f (cons2 (ϕ t.1) v.1) ((Q.2 t).1 v)) *
      (∏ t : {t // t ∈ W₁ 2}, ∏ u : {u // u ∈ W₀ m}, g (cons2 (ϕ t.1) u.1) ((Q.2 t).2 u)) *
      (∏ t : {t // t ∈ W₁ 2}, ∏ em ∈ (cubeEdges m).attach,
        we (cons2 (ϕ t.1) em.1.2, cons2 (ϕ t.1) em.1.1)
          ((Q.2 t).1 ⟨em.1.2, mem_W₁_of_mem_cubeEdges em.2⟩)
          ((Q.2 t).2 ⟨em.1.1, mem_W₀_of_mem_cubeEdges em.2⟩)) := by
    simp only [g'', Finset.prod_mul_distrib]
  have hwe''_prod : (∏ e₂ ∈ (cubeEdges 2).attach,
      we'' (ϕ e₂.1.1, ϕ e₂.1.2)
        (Q.1 ⟨e₂.1.1, mem_W₀_of_mem_cubeEdges e₂.2⟩)
        (Q.2 ⟨e₂.1.2, mem_W₁_of_mem_cubeEdges e₂.2⟩)) =
      (∏ e₂ ∈ (cubeEdges 2).attach, ∏ u : {u // u ∈ W₀ m},
        we (cons2 (ϕ e₂.1.1) u.1, cons2 (ϕ e₂.1.2) u.1)
          ((Q.1 ⟨e₂.1.1, mem_W₀_of_mem_cubeEdges e₂.2⟩).1 u)
          ((Q.2 ⟨e₂.1.2, mem_W₁_of_mem_cubeEdges e₂.2⟩).2 u)) *
      (∏ e₂ ∈ (cubeEdges 2).attach, ∏ v : {v // v ∈ W₁ m},
        we (cons2 (ϕ e₂.1.2) v.1, cons2 (ϕ e₂.1.1) v.1)
          ((Q.2 ⟨e₂.1.2, mem_W₁_of_mem_cubeEdges e₂.2⟩).1 v)
          ((Q.1 ⟨e₂.1.1, mem_W₀_of_mem_cubeEdges e₂.2⟩).2 v)) := by
    simp only [we'', Finset.prod_mul_distrib]
  rw [hf''_prod, hg''_prod, hwe''_prod]
  ring

theorem step2_ineq (m : ℕ) {α β : Type*} [Fintype α] [Fintype β]
    {f : (Fin (m + 2) → Bool) → α → ℝ} {g : (Fin (m + 2) → Bool) → β → ℝ}
    {we : ((Fin (m + 2) → Bool) × (Fin (m + 2) → Bool)) → α → β → ℝ}
    (hf : ∀ u ∈ W₀ (m + 2), ∀ a, 0 ≤ f u a)
    (hg : ∀ v ∈ W₁ (m + 2), ∀ b, 0 ≤ g v b)
    (hwe : ∀ e ∈ cubeEdges (m + 2), ∀ a b, 0 ≤ we e a b) :
    hatamiSum (m + 2) f g we id ^ 4 ≤
      ∏ e' ∈ (cubeEdges 2).attach,
        hatamiSum (m + 2) f g we (liftStep2 (edgeCollapse 2 e'.1)) := by
  have hid := hatamiSum_step2_eq m f g we id
  rw [liftStep2_id] at hid
  have hcol := fun e' : {e // e ∈ cubeEdges 2} ↦ hatamiSum_step2_eq m f g we (edgeCollapse 2 e'.1)
  have hcard : (cubeEdges 2).card = 4 := card_cubeEdges (by omega)
  rw [← hcard, hid]
  simp_rw [hcol]
  refine hatami_base_two (fun s hs P ↦ ?_) (fun t ht R ↦ ?_) (fun e₂ he₂ P R ↦ ?_)
  · refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact Finset.prod_nonneg (fun u _ ↦ hf _ (cons2_mem_W₀_iff.mpr (Or.inl ⟨hs, u.2⟩)) _)
    · exact Finset.prod_nonneg (fun v _ ↦ hg _ (cons2_mem_W₁_iff.mpr (Or.inl ⟨hs, v.2⟩)) _)
    · refine Finset.prod_nonneg (fun em _ ↦ ?_)
      rcases mem_cubeEdges_iff.mp em.2 with ⟨hu, hv, hadj⟩
      exact hwe _ (mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inl ⟨hs, hu⟩),
        cons2_mem_W₁_iff.mpr (Or.inl ⟨hs, hv⟩),
        hypercube_adj_cons2_iff.mpr (Or.inr ⟨rfl, hadj⟩)⟩) _ _
  · refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact Finset.prod_nonneg (fun v _ ↦ hf _ (cons2_mem_W₀_iff.mpr (Or.inr ⟨ht, v.2⟩)) _)
    · exact Finset.prod_nonneg (fun u _ ↦ hg _ (cons2_mem_W₁_iff.mpr (Or.inr ⟨ht, u.2⟩)) _)
    · refine Finset.prod_nonneg (fun em _ ↦ ?_)
      rcases mem_cubeEdges_iff.mp em.2 with ⟨hu, hv, hadj⟩
      exact hwe _ (mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inr ⟨ht, hv⟩),
        cons2_mem_W₁_iff.mpr (Or.inr ⟨ht, hu⟩),
        hypercube_adj_cons2_iff.mpr (Or.inr ⟨rfl, hadj.symm⟩)⟩) _ _
  · rcases mem_cubeEdges_iff.mp he₂ with ⟨hs, ht, hadj⟩
    refine mul_nonneg ?_ ?_
    · refine Finset.prod_nonneg (fun u _ ↦ hwe _ ?_ _ _)
      exact mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inl ⟨hs, u.2⟩),
        cons2_mem_W₁_iff.mpr (Or.inr ⟨ht, u.2⟩),
        hypercube_adj_cons2_iff.mpr (Or.inl ⟨hadj, rfl⟩)⟩
    · refine Finset.prod_nonneg (fun v _ ↦ hwe _ ?_ _ _)
      exact mem_cubeEdges_iff.mpr ⟨cons2_mem_W₀_iff.mpr (Or.inr ⟨ht, v.2⟩),
        cons2_mem_W₁_iff.mpr (Or.inl ⟨hs, v.2⟩),
        hypercube_adj_cons2_iff.mpr (Or.inl ⟨hadj.symm, rfl⟩)⟩

theorem collapse_00_01 {m : ℕ} (e : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) :
    liftStep1 (edgeCollapse (m + 1) e) ∘ liftStep2 (edgeCollapse 2 (mk2 false false, mk2 false true)) =
      edgeCollapse (m + 2) (consBool false e.1, consBool false e.2) := by
  funext x
  rw [← cons2_pfx2_tail2 x]
  simp only [Function.comp_apply, liftStep2_cons2]
  by_cases hx : cons2 (pfx2 x) (tail2 x) ∈ W₀ (m + 2)
  · rw [edgeCollapse_of_mem_W₀ _ hx]
    rcases cons2_mem_W₀_iff.mp hx with ⟨hs, hw⟩ | ⟨hs, hw⟩
    · rw [edgeCollapse_of_mem_W₀ _ hs]
      change liftStep1 (edgeCollapse (m + 1) e) (consBool false (consBool false (tail2 x))) = _
      rw [liftStep1_cons, edgeCollapse_of_mem_W₀ _ (cons_false_mem_W₀_iff.mpr hw)]
    · rw [edgeCollapse_of_mem_W₁ _ hs]
      change liftStep1 (edgeCollapse (m + 1) e) (consBool false (consBool true (tail2 x))) = _
      rw [liftStep1_cons, edgeCollapse_of_mem_W₀ _ (cons_true_mem_W₀_iff.mpr hw)]
  · have hx₁ : cons2 (pfx2 x) (tail2 x) ∈ W₁ (m + 2) := mem_W₁_iff_not_mem_W₀.mpr hx
    rw [edgeCollapse_of_mem_W₁ _ hx₁]
    rcases cons2_mem_W₁_iff.mp hx₁ with ⟨hs, hw⟩ | ⟨hs, hw⟩
    · rw [edgeCollapse_of_mem_W₀ _ hs]
      change liftStep1 (edgeCollapse (m + 1) e) (consBool false (consBool false (tail2 x))) = _
      rw [liftStep1_cons, edgeCollapse_of_mem_W₁ _ (cons_false_mem_W₁_iff.mpr hw)]
    · rw [edgeCollapse_of_mem_W₁ _ hs]
      change liftStep1 (edgeCollapse (m + 1) e) (consBool false (consBool true (tail2 x))) = _
      rw [liftStep1_cons, edgeCollapse_of_mem_W₁ _ (cons_true_mem_W₁_iff.mpr hw)]

theorem collapse_11_10 {m : ℕ} (e : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) :
    liftStep1 (edgeCollapse (m + 1) e) ∘ liftStep2 (edgeCollapse 2 (mk2 true true, mk2 true false)) =
      edgeCollapse (m + 2) (consBool true e.2, consBool true e.1) := by
  funext x
  rw [← cons2_pfx2_tail2 x]
  simp only [Function.comp_apply, liftStep2_cons2]
  by_cases hx : cons2 (pfx2 x) (tail2 x) ∈ W₀ (m + 2)
  · rw [edgeCollapse_of_mem_W₀ _ hx]
    rcases cons2_mem_W₀_iff.mp hx with ⟨hs, hw⟩ | ⟨hs, hw⟩
    · rw [edgeCollapse_of_mem_W₀ _ hs]
      change liftStep1 (edgeCollapse (m + 1) e) (consBool true (consBool true (tail2 x))) = _
      rw [liftStep1_cons, edgeCollapse_of_mem_W₁ _ (cons_true_mem_W₁_iff.mpr hw)]
    · rw [edgeCollapse_of_mem_W₁ _ hs]
      change liftStep1 (edgeCollapse (m + 1) e) (consBool true (consBool false (tail2 x))) = _
      rw [liftStep1_cons, edgeCollapse_of_mem_W₁ _ (cons_false_mem_W₁_iff.mpr hw)]
  · have hx₁ : cons2 (pfx2 x) (tail2 x) ∈ W₁ (m + 2) := mem_W₁_iff_not_mem_W₀.mpr hx
    rw [edgeCollapse_of_mem_W₁ _ hx₁]
    rcases cons2_mem_W₁_iff.mp hx₁ with ⟨hs, hw⟩ | ⟨hs, hw⟩
    · rw [edgeCollapse_of_mem_W₀ _ hs]
      change liftStep1 (edgeCollapse (m + 1) e) (consBool true (consBool true (tail2 x))) = _
      rw [liftStep1_cons, edgeCollapse_of_mem_W₀ _ (cons_true_mem_W₀_iff.mpr hw)]
    · rw [edgeCollapse_of_mem_W₁ _ hs]
      change liftStep1 (edgeCollapse (m + 1) e) (consBool true (consBool false (tail2 x))) = _
      rw [liftStep1_cons, edgeCollapse_of_mem_W₀ _ (cons_false_mem_W₀_iff.mpr hw)]

/- Section 7: Hatami's Hypercube Hölder Inequality (`hatami_cube_holder`) -/

theorem isBipEnd_of_isCubeAut {k : ℕ} {σ : Equiv.Perm (Fin k → Bool)}
    (hσ : IsCubeAut k σ) : IsBipEnd k σ :=
  ⟨fun x hx ↦ (hσ.1 x).mp hx,
   fun _ hy ↦ (isCubeAut_mem_W₁ hσ).mp hy,
   fun _ he ↦ (isCubeAut_mem_cubeEdges hσ).mp he⟩

private theorem hatamiSum_pullback (k : ℕ) {α β : Type*} [Fintype α] [Fintype β]
    (f : (Fin k → Bool) → α → ℝ)
    (g : (Fin k → Bool) → β → ℝ)
    (we : ((Fin k → Bool) × (Fin k → Bool)) → α → β → ℝ)
    (Φ ψ : (Fin k → Bool) → (Fin k → Bool)) :
    hatamiSum k (fun u ↦ f (Φ u)) (fun v ↦ g (Φ v)) (fun e ↦ we (Φ e.1, Φ e.2)) ψ =
      hatamiSum k f g we (Φ ∘ ψ) :=
  rfl

theorem hatamiSum_comp_isCubeAut {k : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (f : (Fin k → Bool) → α → ℝ)
    (g : (Fin k → Bool) → β → ℝ)
    (we : ((Fin k → Bool) × (Fin k → Bool)) → α → β → ℝ)
    (ϕ : (Fin k → Bool) → (Fin k → Bool))
    {σ : Equiv.Perm (Fin k → Bool)} (hσ : IsCubeAut k σ) :
    hatamiSum k f g we (ϕ ∘ σ) = hatamiSum k f g we ϕ := by
  have hσ_inv := isCubeAut_inv hσ
  let eqW₀ : {u : Fin k → Bool // u ∈ W₀ k} ≃ {u : Fin k → Bool // u ∈ W₀ k} :=
    { toFun := fun u ↦ ⟨σ u.1, (hσ.1 u.1).mp u.2⟩
      invFun := fun u ↦ ⟨σ⁻¹ u.1, (hσ_inv.1 u.1).mp u.2⟩
      left_inv := fun u ↦ by ext; simp
      right_inv := fun u ↦ by ext; simp }
  let eqW₁ : {v : Fin k → Bool // v ∈ W₁ k} ≃ {v : Fin k → Bool // v ∈ W₁ k} :=
    { toFun := fun v ↦ ⟨σ v.1, (isCubeAut_mem_W₁ hσ).mp v.2⟩
      invFun := fun v ↦ ⟨σ⁻¹ v.1, (isCubeAut_mem_W₁ hσ_inv).mp v.2⟩
      left_inv := fun v ↦ by ext; simp
      right_inv := fun v ↦ by ext; simp }
  let eqE : {e // e ∈ cubeEdges k} ≃ {e // e ∈ cubeEdges k} :=
    { toFun := fun e ↦ ⟨(σ e.1.1, σ e.1.2), (isCubeAut_mem_cubeEdges hσ).mp e.2⟩
      invFun := fun e ↦ ⟨(σ⁻¹ e.1.1, σ⁻¹ e.1.2), (isCubeAut_mem_cubeEdges hσ_inv).mp e.2⟩
      left_inv := fun e ↦ by ext <;> simp
      right_inv := fun e ↦ by ext <;> simp }
  let eqAssign : BipAssignment k α β ≃ BipAssignment k α β :=
    { toFun := fun q ↦ (fun u ↦ q.1 (eqW₀ u), fun v ↦ q.2 (eqW₁ v))
      invFun := fun p ↦ (fun u ↦ p.1 (eqW₀.symm u), fun v ↦ p.2 (eqW₁.symm v))
      left_inv := fun q ↦ by ext x <;> simp
      right_inv := fun p ↦ by ext x <;> simp }
  unfold hatamiSum
  symm
  refine Fintype.sum_equiv eqAssign _ _ (fun q ↦ ?_)
  symm
  unfold hatamiTerm
  congr 1
  · congr 1
    · exact Fintype.prod_equiv eqW₀ _ _ (fun _ ↦ rfl)
    · exact Fintype.prod_equiv eqW₁ _ _ (fun _ ↦ rfl)
  · rw [← Finset.univ_eq_attach]
    exact Fintype.prod_equiv eqE _ _ (fun _ ↦ rfl)

private theorem hatamiSum_ulift.{u₁, u₂} (k : ℕ) {α : Type u₁} {β : Type u₂}
    [Fintype α] [Fintype β]
    (f : (Fin k → Bool) → α → ℝ)
    (g : (Fin k → Bool) → β → ℝ)
    (we : ((Fin k → Bool) × (Fin k → Bool)) → α → β → ℝ)
    (ϕ : (Fin k → Bool) → (Fin k → Bool)) :
    hatamiSum k (fun u (a : ULift.{u₂} α) ↦ f u a.down)
      (fun v (b : ULift.{u₁} β) ↦ g v b.down)
      (fun e (a : ULift.{u₂} α) (b : ULift.{u₁} β) ↦ we e a.down b.down) ϕ =
      hatamiSum k f g we ϕ := by
  let eqAssign : BipAssignment k (ULift.{u₂} α) (ULift.{u₁} β) ≃ BipAssignment k α β :=
    { toFun := fun P ↦ (fun u ↦ (P.1 u).down, fun v ↦ (P.2 v).down)
      invFun := fun p ↦ (fun u ↦ ULift.up (p.1 u), fun v ↦ ULift.up (p.2 v))
      left_inv := fun P ↦ by ext x <;> rfl
      right_inv := fun p ↦ by ext x <;> rfl }
  unfold hatamiSum
  exact Fintype.sum_equiv eqAssign _ _ (fun _ ↦ rfl)

private theorem prod_cubeEdges_two_attach (H : (Fin 2 → Bool) × (Fin 2 → Bool) → ℝ) :
    ∏ e' ∈ (cubeEdges 2).attach, H e'.1 =
      H (mk2 false false, mk2 false true) *
      H (mk2 true true, mk2 true false) *
      H (mk2 false false, mk2 true false) *
      H (mk2 true true, mk2 false true) := by
  have hne_u : mk2 false false ≠ mk2 true true := by
    intro h; have := congrFun h 0; simp at this
  have hne_v : mk2 false true ≠ mk2 true false := by
    intro h; have := congrFun h 0; simp at this
  rw [Finset.prod_attach (cubeEdges 2) H, cubeEdges_two_eq, Finset.prod_product,
    W₀_two_eq, Finset.prod_pair hne_u, W₁_two_eq, Finset.prod_pair hne_v, Finset.prod_pair hne_v]
  ring

private theorem nat_lt_two_pow (t : ℕ) : (t : ℝ) < (2 : ℝ) ^ t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    push_cast
    linarith

private theorem le_of_forall_le_add_half_pow {X Y B : ℝ}
    (h : ∀ t : ℕ, X ≤ Y + B * (1 / 2 : ℝ) ^ t) : X ≤ Y := by
  by_contra hlt
  have hε : 0 < X - Y := sub_pos.mpr (lt_of_not_ge hlt)
  by_cases hB : B ≤ 0
  · have h0 := h 0
    simp only [pow_zero, mul_one] at h0
    linarith
  · rcases exists_nat_gt (B / (X - Y)) with ⟨t, ht⟩
    have h2t : B / (X - Y) < (2 : ℝ) ^ t := lt_trans ht (nat_lt_two_pow t)
    have h2t_pos : 0 < (2 : ℝ) ^ t := pow_pos (by norm_num) t
    have hmul' : B < (2 : ℝ) ^ t * (X - Y) := (div_lt_iff₀ hε).mp h2t
    have hmul : B < (X - Y) * (2 : ℝ) ^ t := by linarith
    have hdiv : B * (1 / 2 : ℝ) ^ t < X - Y := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ h2t_pos]
      exact hmul
    have ht_ineq := h t
    linarith

private theorem hatami_inductive_step.{u} (m : ℕ)
    (ih : ∀ {α β : Type u} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
      {f : (Fin (m + 1) → Bool) → α → ℝ}
      {g : (Fin (m + 1) → Bool) → β → ℝ}
      {we : ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) → α → β → ℝ},
      (∀ u ∈ W₀ (m + 1), ∀ a, 0 < f u a) →
      (∀ v ∈ W₁ (m + 1), ∀ b, 0 < g v b) →
      (∀ e ∈ cubeEdges (m + 1), ∀ a b, 0 < we e a b) →
      hatamiSum (m + 1) f g we id ^ (cubeEdges (m + 1)).card ≤
        ∏ e ∈ (cubeEdges (m + 1)).attach, hatamiSum (m + 1) f g we (edgeCollapse (m + 1) e.1))
    {α β : Type u} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : (Fin (m + 2) → Bool) → α → ℝ}
    {g : (Fin (m + 2) → Bool) → β → ℝ}
    {we : ((Fin (m + 2) → Bool) × (Fin (m + 2) → Bool)) → α → β → ℝ}
    (hf : ∀ u ∈ W₀ (m + 2), ∀ a, 0 < f u a)
    (hg : ∀ v ∈ W₁ (m + 2), ∀ b, 0 < g v b)
    (hwe : ∀ e ∈ cubeEdges (m + 2), ∀ a b, 0 < we e a b) :
    hatamiSum (m + 2) f g we id ^ (cubeEdges (m + 2)).card ≤
      ∏ e ∈ (cubeEdges (m + 2)).attach, hatamiSum (m + 2) f g we (edgeCollapse (m + 2) e.1) := by
  classical
  have hm1 : 1 ≤ m + 1 := by omega
  have hm2 : 1 ≤ m + 2 := by omega
  let D := (cubeEdges (m + 1)).card
  let E := (cubeEdges (m + 2)).card
  have hD_pos : 0 < D := Finset.card_pos.mpr (cubeEdges_nonempty hm1)
  have hE_pos : 0 < E := Finset.card_pos.mpr (cubeEdges_nonempty hm2)
  have hD_real : 0 < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hE_real : 0 < (E : ℝ) := Nat.cast_pos.mpr hE_pos
  let e00_10 : (Fin 2 → Bool) × (Fin 2 → Bool) := (mk2 false false, mk2 true false)
  let e11_01 : (Fin 2 → Bool) × (Fin 2 → Bool) := (mk2 true true, mk2 false true)
  have he00_10 : e00_10 ∈ cubeEdges 2 := by
    rw [cubeEdges_two_eq, Finset.mem_product, W₀_two_eq, W₁_two_eq]; simp [e00_10]
  have he11_01 : e11_01 ∈ cubeEdges 2 := by
    rw [cubeEdges_two_eq, Finset.mem_product, W₀_two_eq, W₁_two_eq]; simp [e11_01]
  let ed₀ : {e // e ∈ cubeEdges (m + 1)} → (Fin (m + 2) → Bool) × (Fin (m + 2) → Bool) :=
    fun e ↦ (consBool false e.1.1, consBool false e.1.2)
  let ed₁ : {e // e ∈ cubeEdges (m + 1)} → (Fin (m + 2) → Bool) × (Fin (m + 2) → Bool) :=
    fun e ↦ (consBool true e.1.2, consBool true e.1.1)
  have hed₀ : ∀ e : {e // e ∈ cubeEdges (m + 1)}, ed₀ e ∈ cubeEdges (m + 2) := by
    intro e
    rcases mem_cubeEdges_iff.mp e.2 with ⟨hu, hv, hadj⟩
    exact mem_cubeEdges_iff.mpr ⟨cons_false_mem_W₀_iff.mpr hu,
      cons_false_mem_W₁_iff.mpr hv, hypercube_adj_cons_iff.mpr (Or.inr ⟨rfl, hadj⟩)⟩
  have hed₁ : ∀ e : {e // e ∈ cubeEdges (m + 1)}, ed₁ e ∈ cubeEdges (m + 2) := by
    intro e
    rcases mem_cubeEdges_iff.mp e.2 with ⟨hu, hv, hadj⟩
    exact mem_cubeEdges_iff.mpr ⟨cons_true_mem_W₀_iff.mpr hv,
      cons_true_mem_W₁_iff.mpr hu, hypercube_adj_cons_iff.mpr (Or.inr ⟨rfl, hadj.symm⟩)⟩
  let η₀ : {e // e ∈ cubeEdges (m + 1)} → ((Fin (m + 2) → Bool) → (Fin (m + 2) → Bool)) :=
    fun e ↦ liftStep1 (edgeCollapse (m + 1) e.1) ∘ liftStep2 (edgeCollapse 2 e00_10)
  let η₁ : {e // e ∈ cubeEdges (m + 1)} → ((Fin (m + 2) → Bool) → (Fin (m + 2) → Bool)) :=
    fun e ↦ liftStep1 (edgeCollapse (m + 1) e.1) ∘ liftStep2 (edgeCollapse 2 e11_01)
  have hη₀ : ∀ e : {e // e ∈ cubeEdges (m + 1)}, IsBipEnd (m + 2) (η₀ e) := fun e ↦
    isBipEnd_comp (isBipEnd_liftStep1 (isBipEnd_edgeCollapse e.2))
      (isBipEnd_liftStep2 (isBipEnd_edgeCollapse he00_10))
  have hη₁ : ∀ e : {e // e ∈ cubeEdges (m + 1)}, IsBipEnd (m + 2) (η₁ e) := fun e ↦
    isBipEnd_comp (isBipEnd_liftStep1 (isBipEnd_edgeCollapse e.2))
      (isBipEnd_liftStep2 (isBipEnd_edgeCollapse he11_01))
  -- Step 3 one-step log inequality for any Ψ with IsBipEnd (m + 2) Ψ
  have hstep3 : ∀ (Ψ : (Fin (m + 2) → Bool) → (Fin (m + 2) → Bool)),
      IsBipEnd (m + 2) Ψ →
      (4 * (D : ℝ)) * Real.log (hatamiSum (m + 2) f g we Ψ) ≤
        ∑ e ∈ (cubeEdges (m + 1)).attach,
          (Real.log (hatamiSum (m + 2) f g we (Ψ ∘ edgeCollapse (m + 2) (ed₀ e))) +
           Real.log (hatamiSum (m + 2) f g we (Ψ ∘ edgeCollapse (m + 2) (ed₁ e))) +
           Real.log (hatamiSum (m + 2) f g we (Ψ ∘ η₀ e)) +
           Real.log (hatamiSum (m + 2) f g we (Ψ ∘ η₁ e))) := by
    intro Ψ hΨ
    let fΨ : (Fin (m + 2) → Bool) → α → ℝ := fun u ↦ f (Ψ u)
    let gΨ : (Fin (m + 2) → Bool) → β → ℝ := fun v ↦ g (Ψ v)
    let weΨ : ((Fin (m + 2) → Bool) × (Fin (m + 2) → Bool)) → α → β → ℝ :=
      fun e ↦ we (Ψ e.1, Ψ e.2)
    have hfΨ : ∀ u ∈ W₀ (m + 2), ∀ a, 0 < fΨ u a :=
      fun u hu a ↦ hf (Ψ u) (hΨ.1 u hu) a
    have hgΨ : ∀ v ∈ W₁ (m + 2), ∀ b, 0 < gΨ v b :=
      fun v hv b ↦ hg (Ψ v) (hΨ.2.1 v hv) b
    have hweΨ : ∀ e ∈ cubeEdges (m + 2), ∀ a b, 0 < weΨ e a b :=
      fun e he a b ↦ hwe (Ψ e.1, Ψ e.2) (hΨ.2.2 e he) a b
    -- Step 1 via ih on Q_{m+1}
    have hstep1_log : (D : ℝ) * Real.log (hatamiSum (m + 2) f g we Ψ) ≤
        ∑ e ∈ (cubeEdges (m + 1)).attach,
          Real.log (hatamiSum (m + 2) f g we (Ψ ∘ liftStep1 (edgeCollapse (m + 1) e.1))) := by
      have hid1 := hatamiSum_step1_eq (m + 1) fΨ gΨ weΨ id
      rw [liftStep1_id] at hid1
      have hcol1 := fun e : {e // e ∈ cubeEdges (m + 1)} ↦
        hatamiSum_step1_eq (m + 1) fΨ gΨ weΨ (edgeCollapse (m + 1) e.1)
      have h1 : hatamiSum (m + 2) fΨ gΨ weΨ id ^ D ≤
          ∏ e ∈ (cubeEdges (m + 1)).attach,
            hatamiSum (m + 2) fΨ gΨ weΨ (liftStep1 (edgeCollapse (m + 1) e.1)) := by
        rw [hid1]
        simp_rw [hcol1]
        refine ih (α := α × β) (β := α × β)
          (fun u hu xy ↦ ?_) (fun v hv xy ↦ ?_) (fun e he xy₁ xy₂ ↦ ?_)
        · exact mul_pos (mul_pos (hfΨ _ (cons_false_mem_W₀_iff.mpr hu) _)
            (hgΨ _ (cons_true_mem_W₁_iff.mpr hu) _))
            (hweΨ _ (mem_cubeEdges_iff.mpr ⟨cons_false_mem_W₀_iff.mpr hu,
              cons_true_mem_W₁_iff.mpr hu,
              hypercube_adj_cons_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩) _ _)
        · exact mul_pos (mul_pos (hfΨ _ (cons_true_mem_W₀_iff.mpr hv) _)
            (hgΨ _ (cons_false_mem_W₁_iff.mpr hv) _))
            (hweΨ _ (mem_cubeEdges_iff.mpr ⟨cons_true_mem_W₀_iff.mpr hv,
              cons_false_mem_W₁_iff.mpr hv,
              hypercube_adj_cons_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩) _ _)
        · rcases mem_cubeEdges_iff.mp he with ⟨hu, hv, hadj⟩
          exact mul_pos
            (hweΨ _ (mem_cubeEdges_iff.mpr ⟨cons_false_mem_W₀_iff.mpr hu,
              cons_false_mem_W₁_iff.mpr hv,
              hypercube_adj_cons_iff.mpr (Or.inr ⟨rfl, hadj⟩)⟩) _ _)
            (hweΨ _ (mem_cubeEdges_iff.mpr ⟨cons_true_mem_W₀_iff.mpr hv,
              cons_true_mem_W₁_iff.mpr hu,
              hypercube_adj_cons_iff.mpr (Or.inr ⟨rfl, hadj.symm⟩)⟩) _ _)
      dsimp only [fΨ, gΨ, weΨ] at h1
      rw [hatamiSum_pullback, Function.comp_id] at h1
      simp_rw [hatamiSum_pullback] at h1
      have hpos_lhs : 0 < hatamiSum (m + 2) f g we Ψ := hatamiSum_pos hf hg hwe hΨ
      have hpos_fac : ∀ e ∈ (cubeEdges (m + 1)).attach,
          0 < hatamiSum (m + 2) f g we (Ψ ∘ liftStep1 (edgeCollapse (m + 1) e.1)) :=
        fun e _ ↦ hatamiSum_pos hf hg hwe
          (isBipEnd_comp hΨ (isBipEnd_liftStep1 (isBipEnd_edgeCollapse e.2)))
      have hlog := (Real.log_le_log_iff (pow_pos hpos_lhs D)
        (Finset.prod_pos hpos_fac)).mpr h1
      rwa [Real.log_pow, Real.log_prod (fun e he ↦ ne_of_gt (hpos_fac e he))] at hlog
    -- Step 2 on each Ψ ∘ liftStep1 (edgeCollapse (m + 1) e.1)
    have hstep2_log : ∀ e ∈ (cubeEdges (m + 1)).attach,
        4 * Real.log (hatamiSum (m + 2) f g we (Ψ ∘ liftStep1 (edgeCollapse (m + 1) e.1))) ≤
          Real.log (hatamiSum (m + 2) f g we (Ψ ∘ edgeCollapse (m + 2) (ed₀ e))) +
          Real.log (hatamiSum (m + 2) f g we (Ψ ∘ edgeCollapse (m + 2) (ed₁ e))) +
          Real.log (hatamiSum (m + 2) f g we (Ψ ∘ η₀ e)) +
          Real.log (hatamiSum (m + 2) f g we (Ψ ∘ η₁ e)) := by
      intro e _
      let Φ := Ψ ∘ liftStep1 (edgeCollapse (m + 1) e.1)
      have hΦ : IsBipEnd (m + 2) Φ :=
        isBipEnd_comp hΨ (isBipEnd_liftStep1 (isBipEnd_edgeCollapse e.2))
      have h2 := step2_ineq m
        (f := fun u ↦ f (Φ u)) (g := fun v ↦ g (Φ v)) (we := fun d ↦ we (Φ d.1, Φ d.2))
        (fun u hu a ↦ le_of_lt (hf _ (hΦ.1 u hu) a))
        (fun v hv b ↦ le_of_lt (hg _ (hΦ.2.1 v hv) b))
        (fun d hd a b ↦ le_of_lt (hwe _ (hΦ.2.2 d hd) a b))
      rw [hatamiSum_pullback, Function.comp_id] at h2
      simp_rw [hatamiSum_pullback] at h2
      rw [prod_cubeEdges_two_attach (fun d ↦
        hatamiSum (m + 2) f g we (Φ ∘ liftStep2 (edgeCollapse 2 d)))] at h2
      have hc0 : Φ ∘ liftStep2 (edgeCollapse 2 (mk2 false false, mk2 false true)) =
          Ψ ∘ edgeCollapse (m + 2) (ed₀ e) := by
        dsimp only [Φ, ed₀]
        rw [Function.comp_assoc, collapse_00_01]
      have hc1 : Φ ∘ liftStep2 (edgeCollapse 2 (mk2 true true, mk2 true false)) =
          Ψ ∘ edgeCollapse (m + 2) (ed₁ e) := by
        dsimp only [Φ, ed₁]
        rw [Function.comp_assoc, collapse_11_10]
      have hc2 : Φ ∘ liftStep2 (edgeCollapse 2 (mk2 false false, mk2 true false)) = Ψ ∘ η₀ e := by
        dsimp only [Φ, η₀, e00_10]
        rw [Function.comp_assoc]
      have hc3 : Φ ∘ liftStep2 (edgeCollapse 2 (mk2 true true, mk2 false true)) = Ψ ∘ η₁ e := by
        dsimp only [Φ, η₁, e11_01]
        rw [Function.comp_assoc]
      rw [hc0, hc1, hc2, hc3] at h2
      have hpΦ : 0 < hatamiSum (m + 2) f g we Φ := hatamiSum_pos hf hg hwe hΦ
      have hp0 : 0 < hatamiSum (m + 2) f g we (Ψ ∘ edgeCollapse (m + 2) (ed₀ e)) :=
        hatamiSum_pos hf hg hwe (isBipEnd_comp hΨ (isBipEnd_edgeCollapse (hed₀ e)))
      have hp1 : 0 < hatamiSum (m + 2) f g we (Ψ ∘ edgeCollapse (m + 2) (ed₁ e)) :=
        hatamiSum_pos hf hg hwe (isBipEnd_comp hΨ (isBipEnd_edgeCollapse (hed₁ e)))
      have hp2 : 0 < hatamiSum (m + 2) f g we (Ψ ∘ η₀ e) :=
        hatamiSum_pos hf hg hwe (isBipEnd_comp hΨ (hη₀ e))
      have hp3 : 0 < hatamiSum (m + 2) f g we (Ψ ∘ η₁ e) :=
        hatamiSum_pos hf hg hwe (isBipEnd_comp hΨ (hη₁ e))
      have hlog := (Real.log_le_log_iff (pow_pos hpΦ 4)
        (mul_pos (mul_pos (mul_pos hp0 hp1) hp2) hp3)).mpr h2
      rw [Real.log_pow,
        Real.log_mul (ne_of_gt (mul_pos (mul_pos hp0 hp1) hp2)) (ne_of_gt hp3),
        Real.log_mul (ne_of_gt (mul_pos hp0 hp1)) (ne_of_gt hp2),
        Real.log_mul (ne_of_gt hp0) (ne_of_gt hp1)] at hlog
      norm_num at hlog
      exact hlog
    have hsum2 := Finset.sum_le_sum hstep2_log
    rw [← Finset.mul_sum] at hsum2
    linarith
  -- Symmetrized average over IsCubeAut (m + 2)
  let Aut : Finset (Equiv.Perm (Fin (m + 2) → Bool)) :=
    Finset.univ.filter (IsCubeAut (m + 2))
  have h1_mem : (1 : Equiv.Perm (Fin (m + 2) → Bool)) ∈ Aut :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCubeAut_one (m + 2)⟩
  let A := Aut.card
  have hA_pos : 0 < A := Finset.card_pos.mpr ⟨1, h1_mem⟩
  have hA_real : 0 < (A : ℝ) := Nat.cast_pos.mpr hA_pos
  let L : (Fin (m + 2) → Bool) × (Fin (m + 2) → Bool) → ℝ :=
    fun e ↦ Real.log (hatamiSum (m + 2) f g we (edgeCollapse (m + 2) e))
  rcases cubeEdges_nonempty hm2 with ⟨e₀, he₀⟩
  let S_L : ℝ := ∑ σ ∈ Aut, L (σ e₀.1, σ e₀.2)
  have hSL_const : ∀ e ∈ cubeEdges (m + 2), ∑ σ ∈ Aut, L (σ e.1, σ e.2) = S_L := by
    intro e he
    rcases exists_isCubeAut_map_edge he he₀ with ⟨π, hπ, hπe⟩
    refine Finset.sum_bij (fun σ _ ↦ σ * π⁻¹) ?_ ?_ ?_ ?_
    · intro σ hσ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isCubeAut_mul (Finset.mem_filter.mp hσ).2 (isCubeAut_inv hπ)⟩
    · intro σ₁ _ σ₂ _ hEq
      exact mul_right_cancel hEq
    · intro τ hτ
      refine ⟨τ * π, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isCubeAut_mul (Finset.mem_filter.mp hτ).2 hπ⟩, ?_⟩
      exact mul_inv_cancel_right τ π
    · intro σ _
      rcases Prod.mk.inj hπe with ⟨hπ1, hπ2⟩
      dsimp only [L]
      rw [← hπ1, ← hπ2]
      simp
  have hSL_sum : (E : ℝ) * S_L =
      (A : ℝ) * ∑ e ∈ (cubeEdges (m + 2)).attach, L e.1 := by
    rw [Finset.sum_attach (cubeEdges (m + 2)) L]
    calc
      (E : ℝ) * S_L = ∑ _e ∈ cubeEdges (m + 2), S_L := by
        simp [E, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ e ∈ cubeEdges (m + 2), ∑ σ ∈ Aut, L (σ e.1, σ e.2) :=
        Finset.sum_congr rfl (fun e he ↦ (hSL_const e he).symm)
      _ = ∑ σ ∈ Aut, ∑ e ∈ cubeEdges (m + 2), L (σ e.1, σ e.2) := Finset.sum_comm
      _ = ∑ _σ ∈ Aut, ∑ e' ∈ cubeEdges (m + 2), L e' := by
        refine Finset.sum_congr rfl (fun σ hσ ↦ ?_)
        have hσ' : IsCubeAut (m + 2) σ := (Finset.mem_filter.mp hσ).2
        refine Finset.sum_bij (fun e _ ↦ (σ e.1, σ e.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro e he
          exact (isCubeAut_mem_cubeEdges hσ').mp he
        · intro e₁ _ e₂ _ hEq
          exact Prod.ext (σ.injective (Prod.mk.inj hEq).1)
            (σ.injective (Prod.mk.inj hEq).2)
        · intro e' he'
          refine ⟨(σ⁻¹ e'.1, σ⁻¹ e'.2),
            (isCubeAut_mem_cubeEdges (isCubeAut_inv hσ')).mp he', ?_⟩
          simp
      _ = (A : ℝ) * ∑ e' ∈ cubeEdges (m + 2), L e' := by
        simp [A, Finset.sum_const, nsmul_eq_mul]
  let Avg : ((Fin (m + 2) → Bool) → (Fin (m + 2) → Bool)) → ℝ :=
    fun Φ ↦ ∑ σ ∈ Aut, Real.log (hatamiSum (m + 2) f g we ((σ : _ → _) ∘ Φ))
  have hAvg_step : ∀ Φ, IsBipEnd (m + 2) Φ →
      (4 * (D : ℝ)) * Avg Φ ≤
        (2 * (D : ℝ)) * S_L +
        ∑ e ∈ (cubeEdges (m + 1)).attach, (Avg (Φ ∘ η₀ e) + Avg (Φ ∘ η₁ e)) := by
    intro Φ hΦ
    have hσ_ineq : ∀ σ ∈ Aut,
        (4 * (D : ℝ)) * Real.log (hatamiSum (m + 2) f g we ((σ : _ → _) ∘ Φ)) ≤
          ∑ e ∈ (cubeEdges (m + 1)).attach,
            (Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ edgeCollapse (m + 2) (ed₀ e))) +
             Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ edgeCollapse (m + 2) (ed₁ e))) +
             Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ η₀ e)) +
             Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ η₁ e))) :=
      fun σ hσ ↦ hstep3 _ (isBipEnd_comp (isBipEnd_of_isCubeAut (Finset.mem_filter.mp hσ).2) hΦ)
    have hsum := Finset.sum_le_sum hσ_ineq
    rw [← Finset.mul_sum, Finset.sum_comm] at hsum
    have hrhs : (∑ e ∈ (cubeEdges (m + 1)).attach, ∑ σ ∈ Aut,
          (Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ edgeCollapse (m + 2) (ed₀ e))) +
           Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ edgeCollapse (m + 2) (ed₁ e))) +
           Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ η₀ e)) +
           Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ η₁ e)))) =
        (2 * (D : ℝ)) * S_L +
        ∑ e ∈ (cubeEdges (m + 1)).attach, (Avg (Φ ∘ η₀ e) + Avg (Φ ∘ η₁ e)) := by
      have hterm : ∀ e ∈ (cubeEdges (m + 1)).attach,
          (∑ σ ∈ Aut,
            (Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ edgeCollapse (m + 2) (ed₀ e))) +
             Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ edgeCollapse (m + 2) (ed₁ e))) +
             Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ η₀ e)) +
             Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ η₁ e)))) =
          (S_L + S_L) + (Avg (Φ ∘ η₀ e) + Avg (Φ ∘ η₁ e)) := by
        intro e _
        simp only [Finset.sum_add_distrib]
        have hc0 : ∀ σ : Equiv.Perm (Fin (m + 2) → Bool),
            ((σ : _ → _) ∘ Φ) ∘ edgeCollapse (m + 2) (ed₀ e) =
              edgeCollapse (m + 2) (σ (Φ (ed₀ e).1), σ (Φ (ed₀ e).2)) := by
          intro σ
          rw [Function.comp_assoc, comp_edgeCollapse_of_isBipEnd, comp_edgeCollapse_of_isBipEnd]
        have hc1 : ∀ σ : Equiv.Perm (Fin (m + 2) → Bool),
            ((σ : _ → _) ∘ Φ) ∘ edgeCollapse (m + 2) (ed₁ e) =
              edgeCollapse (m + 2) (σ (Φ (ed₁ e).1), σ (Φ (ed₁ e).2)) := by
          intro σ
          rw [Function.comp_assoc, comp_edgeCollapse_of_isBipEnd, comp_edgeCollapse_of_isBipEnd]
        have hs0 : (∑ σ ∈ Aut,
            Real.log (hatamiSum (m + 2) f g we
              (((σ : _ → _) ∘ Φ) ∘ edgeCollapse (m + 2) (ed₀ e)))) = S_L := by
          simp_rw [hc0]
          exact hSL_const (Φ (ed₀ e).1, Φ (ed₀ e).2) (hΦ.2.2 _ (hed₀ e))
        have hs1 : (∑ σ ∈ Aut,
            Real.log (hatamiSum (m + 2) f g we
              (((σ : _ → _) ∘ Φ) ∘ edgeCollapse (m + 2) (ed₁ e)))) = S_L := by
          simp_rw [hc1]
          exact hSL_const (Φ (ed₁ e).1, Φ (ed₁ e).2) (hΦ.2.2 _ (hed₁ e))
        have hs2 : (∑ σ ∈ Aut,
            Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ η₀ e))) =
            Avg (Φ ∘ η₀ e) := by
          dsimp only [Avg]
          simp_rw [Function.comp_assoc]
        have hs3 : (∑ σ ∈ Aut,
            Real.log (hatamiSum (m + 2) f g we (((σ : _ → _) ∘ Φ) ∘ η₁ e))) =
            Avg (Φ ∘ η₁ e) := by
          dsimp only [Avg]
          simp_rw [Function.comp_assoc]
        rw [hs0, hs1, hs2, hs3]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const]
      have hcard_att : (cubeEdges (m + 1)).attach.card = D := Finset.card_attach
      rw [hcard_att, nsmul_eq_mul]
      ring
    rw [hrhs] at hsum
    exact hsum
  let EndSet : Finset ((Fin (m + 2) → Bool) → (Fin (m + 2) → Bool)) :=
    Finset.univ.filter (IsBipEnd (m + 2))
  have hend_ne : EndSet.Nonempty :=
    ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isBipEnd_id (m + 2)⟩⟩
  let M : ℝ := EndSet.sup' hend_ne (fun ψ ↦ Real.log (hatamiSum (m + 2) f g we ψ))
  have hAvg_bound : ∀ Φ, IsBipEnd (m + 2) Φ → Avg Φ ≤ (A : ℝ) * M := by
    intro Φ hΦ
    have hle : ∀ σ ∈ Aut,
        Real.log (hatamiSum (m + 2) f g we ((σ : _ → _) ∘ Φ)) ≤ M := by
      intro σ hσ
      have hmem : ((σ : _ → _) ∘ Φ) ∈ EndSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          isBipEnd_comp (isBipEnd_of_isCubeAut (Finset.mem_filter.mp hσ).2) hΦ⟩
      exact Finset.le_sup' (f := fun ψ ↦ Real.log (hatamiSum (m + 2) f g we ψ)) hmem
    calc
      Avg Φ ≤ ∑ _σ ∈ Aut, M := Finset.sum_le_sum hle
      _ = (A : ℝ) * M := by simp [A, Finset.sum_const, nsmul_eq_mul]
  have hAvg_iter : ∀ (t : ℕ) (Φ : (Fin (m + 2) → Bool) → (Fin (m + 2) → Bool)),
      IsBipEnd (m + 2) Φ →
      Avg Φ ≤ (1 - (1 / 2 : ℝ) ^ t) * S_L + ((A : ℝ) * M) * (1 / 2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
      intro Φ hΦ
      simp only [pow_zero, sub_self, zero_mul, zero_add, mul_one]
      exact hAvg_bound Φ hΦ
    | succ t iht =>
      intro Φ hΦ
      let Rt : ℝ := (1 - (1 / 2 : ℝ) ^ t) * S_L + ((A : ℝ) * M) * (1 / 2 : ℝ) ^ t
      have hsum_η : (∑ e ∈ (cubeEdges (m + 1)).attach, (Avg (Φ ∘ η₀ e) + Avg (Φ ∘ η₁ e))) ≤
          (2 * (D : ℝ)) * Rt := by
        calc
          (∑ e ∈ (cubeEdges (m + 1)).attach, (Avg (Φ ∘ η₀ e) + Avg (Φ ∘ η₁ e)))
            ≤ ∑ _e ∈ (cubeEdges (m + 1)).attach, (Rt + Rt) :=
              Finset.sum_le_sum (fun e _ ↦ add_le_add
                (iht _ (isBipEnd_comp hΦ (hη₀ e)))
                (iht _ (isBipEnd_comp hΦ (hη₁ e))))
          _ = (2 * (D : ℝ)) * Rt := by
              rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
              ring
      have hst := hAvg_step Φ hΦ
      have h4D : (4 * (D : ℝ)) * Avg Φ ≤
          (4 * (D : ℝ)) *
            ((1 - (1 / 2 : ℝ) ^ (t + 1)) * S_L + ((A : ℝ) * M) * (1 / 2 : ℝ) ^ (t + 1)) := by
        have hident : (2 * (D : ℝ)) * S_L + (2 * (D : ℝ)) * Rt =
            (4 * (D : ℝ)) *
              ((1 - (1 / 2 : ℝ) ^ (t + 1)) * S_L + ((A : ℝ) * M) * (1 / 2 : ℝ) ^ (t + 1)) := by
          dsimp only [Rt]
          rw [pow_succ]
          ring
        linarith
      exact le_of_mul_le_mul_left h4D (by positivity)
  have hAvg_id : Avg id = (A : ℝ) * Real.log (hatamiSum (m + 2) f g we id) := by
    have hcongr : ∀ σ ∈ Aut,
        Real.log (hatamiSum (m + 2) f g we ((σ : _ → _) ∘ id)) =
          Real.log (hatamiSum (m + 2) f g we id) := by
      intro σ hσ
      rw [Function.comp_id, ← Function.id_comp (σ : _ → _),
        hatamiSum_comp_isCubeAut f g we id (Finset.mem_filter.mp hσ).2]
    dsimp only [Avg]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  let sumL : ℝ := ∑ e ∈ (cubeEdges (m + 2)).attach, L e.1
  have hall_t : ∀ t : ℕ,
      (E : ℝ) * Real.log (hatamiSum (m + 2) f g we id) ≤
        sumL + ((E : ℝ) * M - sumL) * (1 / 2 : ℝ) ^ t := by
    intro t
    have ht := hAvg_iter t id (isBipEnd_id (m + 2))
    rw [hAvg_id] at ht
    have hmulE : (E : ℝ) * ((A : ℝ) * Real.log (hatamiSum (m + 2) f g we id)) ≤
        (E : ℝ) * ((1 - (1 / 2 : ℝ) ^ t) * S_L + ((A : ℝ) * M) * (1 / 2 : ℝ) ^ t) :=
      mul_le_mul_of_nonneg_left ht (le_of_lt hE_real)
    have hrhs_eq : (E : ℝ) * ((1 - (1 / 2 : ℝ) ^ t) * S_L + ((A : ℝ) * M) * (1 / 2 : ℝ) ^ t) =
        (A : ℝ) * (sumL + ((E : ℝ) * M - sumL) * (1 / 2 : ℝ) ^ t) := by
      calc
        (E : ℝ) * ((1 - (1 / 2 : ℝ) ^ t) * S_L + ((A : ℝ) * M) * (1 / 2 : ℝ) ^ t)
          = (1 - (1 / 2 : ℝ) ^ t) * ((E : ℝ) * S_L) +
              (A : ℝ) * ((E : ℝ) * M * (1 / 2 : ℝ) ^ t) := by ring
        _ = (1 - (1 / 2 : ℝ) ^ t) * ((A : ℝ) * sumL) +
              (A : ℝ) * ((E : ℝ) * M * (1 / 2 : ℝ) ^ t) := by rw [hSL_sum]
        _ = (A : ℝ) * (sumL + ((E : ℝ) * M - sumL) * (1 / 2 : ℝ) ^ t) := by ring
    have hA_mul : (A : ℝ) * ((E : ℝ) * Real.log (hatamiSum (m + 2) f g we id)) ≤
        (A : ℝ) * (sumL + ((E : ℝ) * M - sumL) * (1 / 2 : ℝ) ^ t) := by
      linarith
    exact le_of_mul_le_mul_left hA_mul hA_real
  have hlog_final : (E : ℝ) * Real.log (hatamiSum (m + 2) f g we id) ≤ sumL :=
    le_of_forall_le_add_half_pow hall_t
  have hpos_id : 0 < hatamiSum (m + 2) f g we id :=
    hatamiSum_pos hf hg hwe (isBipEnd_id (m + 2))
  have hpos_col : ∀ e ∈ (cubeEdges (m + 2)).attach,
      0 < hatamiSum (m + 2) f g we (edgeCollapse (m + 2) e.1) :=
    fun e _ ↦ hatamiSum_pos hf hg hwe (isBipEnd_edgeCollapse e.2)
  have hlhs_log : (E : ℝ) * Real.log (hatamiSum (m + 2) f g we id) =
      Real.log (hatamiSum (m + 2) f g we id ^ E) :=
    (Real.log_pow (hatamiSum (m + 2) f g we id) E).symm
  have hrhs_log : sumL =
      Real.log (∏ e ∈ (cubeEdges (m + 2)).attach,
        hatamiSum (m + 2) f g we (edgeCollapse (m + 2) e.1)) :=
    (Real.log_prod (fun e he ↦ ne_of_gt (hpos_col e he))).symm
  rw [hlhs_log, hrhs_log] at hlog_final
  exact (Real.log_le_log_iff (pow_pos hpos_id E) (Finset.prod_pos hpos_col)).mp hlog_final

private theorem hatami_cube_holder_pos_same_univ.{u} :
    ∀ (k : ℕ) (_ : 1 ≤ k) {α β : Type u} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
      {f : (Fin k → Bool) → α → ℝ}
      {g : (Fin k → Bool) → β → ℝ}
      {we : ((Fin k → Bool) × (Fin k → Bool)) → α → β → ℝ},
      (∀ u ∈ W₀ k, ∀ a, 0 < f u a) →
      (∀ v ∈ W₁ k, ∀ b, 0 < g v b) →
      (∀ e ∈ cubeEdges k, ∀ a b, 0 < we e a b) →
      hatamiSum k f g we id ^ (cubeEdges k).card ≤
        ∏ e ∈ (cubeEdges k).attach, hatamiSum k f g we (edgeCollapse k e.1) := by
  intro k
  induction k with
  | zero =>
    intro hk
    omega
  | succ k₀ ih =>
    rcases k₀ with _ | k₁
    · intro _ α β _ _ _ _ f g we _ _ _
      exact le_of_eq (hatami_base_one f g we)
    · rcases k₁ with _ | m'
      · intro _ α β _ _ _ _ f g we hf hg hwe
        exact hatami_base_two
          (fun u hu a ↦ le_of_lt (hf u hu a))
          (fun v hv b ↦ le_of_lt (hg v hv b))
          (fun e he a b ↦ le_of_lt (hwe e he a b))
      · intro _ α β _ _ _ _ f g we hf hg hwe
        exact hatami_inductive_step (m' + 1) (ih (by omega)) hf hg hwe

private theorem hatami_cube_holder_pos.{u₁, u₂} {k : ℕ} (hk : 1 ≤ k)
    {α : Type u₁} {β : Type u₂} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : (Fin k → Bool) → α → ℝ}
    {g : (Fin k → Bool) → β → ℝ}
    {we : ((Fin k → Bool) × (Fin k → Bool)) → α → β → ℝ}
    (hf : ∀ u ∈ W₀ k, ∀ a, 0 < f u a)
    (hg : ∀ v ∈ W₁ k, ∀ b, 0 < g v b)
    (hwe : ∀ e ∈ cubeEdges k, ∀ a b, 0 < we e a b) :
    hatamiSum k f g we id ^ (cubeEdges k).card ≤
      ∏ e ∈ (cubeEdges k).attach, hatamiSum k f g we (edgeCollapse k e.1) := by
  have hul := hatami_cube_holder_pos_same_univ.{max u₁ u₂} k hk
    (α := ULift.{u₂} α) (β := ULift.{u₁} β)
    (f := fun u a ↦ f u a.down)
    (g := fun v b ↦ g v b.down)
    (we := fun e a b ↦ we e a.down b.down)
    (fun u hu a ↦ hf u hu a.down)
    (fun v hv b ↦ hg v hv b.down)
    (fun e he a b ↦ hwe e he a.down b.down)
  rw [hatamiSum_ulift] at hul
  simp_rw [hatamiSum_ulift] at hul
  exact hul

/-- Hatami's hypercube Hölder inequality (Claim 2.10) in polynomial-exponent form. -/
theorem hatami_cube_holder {k : ℕ} (hk : 1 ≤ k) {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : (Fin k → Bool) → α → ℝ}
    {g : (Fin k → Bool) → β → ℝ}
    {we : ((Fin k → Bool) × (Fin k → Bool)) → α → β → ℝ}
    (hf : ∀ u ∈ W₀ k, ∀ a, 0 ≤ f u a)
    (hg : ∀ v ∈ W₁ k, ∀ b, 0 ≤ g v b)
    (hwe : ∀ e ∈ cubeEdges k, ∀ a b, 0 ≤ we e a b) :
    hatamiSum k f g we id ^ (cubeEdges k).card ≤
      ∏ e ∈ (cubeEdges k).attach, hatamiSum k f g we (edgeCollapse k e.1) := by
  let Flhs : ℝ → ℝ := fun ε ↦
    hatamiSum k (fun u a ↦ f u a + ε) (fun v b ↦ g v b + ε)
      (fun e a b ↦ we e a b + ε) id ^ (cubeEdges k).card
  let Frhs : ℝ → ℝ := fun ε ↦
    ∏ e ∈ (cubeEdges k).attach,
      hatamiSum k (fun u a ↦ f u a + ε) (fun v b ↦ g v b + ε)
        (fun e' a b ↦ we e' a b + ε) (edgeCollapse k e.1)
  have hcont_lhs : Continuous Flhs := by
    dsimp only [Flhs, hatamiSum, hatamiTerm]
    fun_prop
  have hcont_rhs : Continuous Frhs := by
    dsimp only [Frhs, hatamiSum, hatamiTerm]
    fun_prop
  have hseq : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hle_n : ∀ n : ℕ, Flhs ((1 : ℝ) / ((n : ℝ) + 1)) ≤ Frhs ((1 : ℝ) / ((n : ℝ) + 1)) := by
    intro n
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    exact hatami_cube_holder_pos hk
      (fun u hu a ↦ add_pos_of_nonneg_of_pos (hf u hu a) hε)
      (fun v hv b ↦ add_pos_of_nonneg_of_pos (hg v hv b) hε)
      (fun e he a b ↦ add_pos_of_nonneg_of_pos (hwe e he a b) hε)
  have hlim : Flhs 0 ≤ Frhs 0 :=
    le_of_tendsto_of_tendsto'
      ((hcont_lhs.tendsto 0).comp hseq)
      ((hcont_rhs.tendsto 0).comp hseq)
      hle_n
  simpa only [Flhs, Frhs, add_zero] using hlim

/- Section 8: Subgraph Homomorphism Bound, Bipartite Sidorenko, and Dimension Monotonicity -/

theorem cubeHomDensity_nonneg {k : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) :
    0 ≤ cubeHomDensity k w :=
  div_nonneg
    (Finset.sum_nonneg (fun _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ hw _ _)))
    (Nat.cast_nonneg _)

theorem cubeHomDensitySub_nonneg {k : ℕ}
    (F : Finset ((Fin k → Bool) × (Fin k → Bool))) (hF : F ⊆ cubeEdges k)
    {α β : Type*} [Fintype α] [Fintype β]
    {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) :
    0 ≤ cubeHomDensitySub k F hF w :=
  div_nonneg
    (Finset.sum_nonneg (fun _ _ ↦ Finset.prod_nonneg (fun _ _ ↦ hw _ _)))
    (Nat.cast_nonneg _)

private theorem cubeHomDensity_subgraph_le_of_nonneg {k : ℕ} (hk : 1 ≤ k)
    (F : Finset ((Fin k → Bool) × (Fin k → Bool))) (hF : F ⊆ cubeEdges k)
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) :
    cubeHomDensitySub k F hF w ^ (cubeEdges k).card ≤
      cubeHomDensity k w ^ F.card := by
  let N : ℝ := (Fintype.card (BipAssignment k α β) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hfilt : (cubeEdges k).filter (· ∈ F) = F := by
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hF h, h⟩⟩
  let we : ((Fin k → Bool) × (Fin k → Bool)) → α → β → ℝ :=
    fun e a b ↦ if e ∈ F then w a b else 1
  have hholder := hatami_cube_holder hk
    (f := fun _ (_ : α) ↦ (1 : ℝ))
    (g := fun _ (_ : β) ↦ (1 : ℝ))
    (we := we)
    (fun _ _ _ ↦ zero_le_one)
    (fun _ _ _ ↦ zero_le_one)
    (fun e _ a b ↦ by dsimp only [we]; split_ifs <;> [exact hw a b; exact zero_le_one])
  have hlhs : hatamiSum k (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) we id =
      N * cubeHomDensitySub k F hF w := by
    have hmul : N * cubeHomDensitySub k F hF w =
        ∑ p : BipAssignment k α β,
          ∏ e ∈ F.attach,
            w (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges (hF e.2)⟩)
              (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges (hF e.2)⟩) := by
      unfold cubeHomDensitySub
      exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
    rw [hmul]
    unfold hatamiSum
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    unfold hatamiTerm
    simp only [Finset.prod_const_one, one_mul, id_eq]
    let P : (Fin k → Bool) × (Fin k → Bool) → ℝ := fun e ↦
      if he : e ∈ cubeEdges k then
        w (p.1 ⟨e.1, mem_W₀_of_mem_cubeEdges he⟩) (p.2 ⟨e.2, mem_W₁_of_mem_cubeEdges he⟩)
      else 1
    have h1 : (∏ e ∈ (cubeEdges k).attach,
        we (e.1.1, e.1.2)
          (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
          (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩)) =
        ∏ e ∈ (cubeEdges k).attach, (if e.1 ∈ F then P e.1 else 1) := by
      refine Finset.prod_congr rfl (fun e _ ↦ ?_)
      dsimp only [we, P]
      rw [dif_pos e.2]
    rw [h1, Finset.prod_attach (cubeEdges k) (fun e ↦ if e ∈ F then P e else 1),
      ← Finset.prod_filter, hfilt, ← Finset.prod_attach F P]
    refine Finset.prod_congr rfl (fun e _ ↦ ?_)
    dsimp only [P]
    rw [dif_pos (hF e.2)]
  have hrhs_term : ∀ e₀ ∈ (cubeEdges k).attach,
      hatamiSum k (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) we (edgeCollapse k e₀.1) =
        N * (if e₀.1 ∈ F then cubeHomDensity k w else 1) := by
    intro e₀ _
    by_cases hmem : e₀.1 ∈ F
    · rw [if_pos hmem]
      have hmul : N * cubeHomDensity k w =
          ∑ p : BipAssignment k α β,
            ∏ e ∈ (cubeEdges k).attach,
              w (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
                (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩) := by
        unfold cubeHomDensity
        exact mul_div_cancel₀ _ (ne_of_gt hN_pos)
      rw [hmul]
      unfold hatamiSum
      refine Finset.sum_congr rfl (fun p _ ↦ ?_)
      unfold hatamiTerm
      simp only [Finset.prod_const_one, one_mul]
      refine Finset.prod_congr rfl (fun e _ ↦ ?_)
      have hc0 := edgeCollapse_of_mem_W₀ e₀.1 (mem_W₀_of_mem_cubeEdges e.2)
      have hc1 := edgeCollapse_of_mem_W₁ e₀.1 (mem_W₁_of_mem_cubeEdges e.2)
      dsimp only [we]
      rw [hc0, hc1, Prod.mk.eta, if_pos hmem]
    · rw [if_neg hmem, mul_one]
      unfold hatamiSum
      have hconst : ∀ p : BipAssignment k α β,
          hatamiTerm k (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) we (edgeCollapse k e₀.1) p = 1 := by
        intro p
        unfold hatamiTerm
        simp only [Finset.prod_const_one, one_mul]
        refine Finset.prod_eq_one (fun e _ ↦ ?_)
        have hc0 := edgeCollapse_of_mem_W₀ e₀.1 (mem_W₀_of_mem_cubeEdges e.2)
        have hc1 := edgeCollapse_of_mem_W₁ e₀.1 (mem_W₁_of_mem_cubeEdges e.2)
        dsimp only [we]
        rw [hc0, hc1, Prod.mk.eta, if_neg hmem]
      simp [hconst, N]
  have hrhs : (∏ e₀ ∈ (cubeEdges k).attach,
      hatamiSum k (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ (1 : ℝ)) we (edgeCollapse k e₀.1)) =
      N ^ (cubeEdges k).card * cubeHomDensity k w ^ F.card := by
    rw [Finset.prod_congr rfl hrhs_term, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_attach,
      Finset.prod_attach (cubeEdges k) (fun e₀ ↦ if e₀ ∈ F then cubeHomDensity k w else 1),
      ← Finset.prod_filter, hfilt, Finset.prod_const]
  rw [hlhs, hrhs, mul_pow] at hholder
  exact le_of_mul_le_mul_left hholder (pow_pos hN_pos _)

/-- Subgraph homomorphism density bound (Hatami Theorem 2.6 / Claim 2.10 corollary):
restricting the edge product to `F ⊆ cubeEdges k` satisfies
`(cubeHomDensitySub k F hF w) ^ |E(Q_k)| ≤ (cubeHomDensity k w) ^ |F|`. -/
theorem cubeHomDensity_subgraph_le {k : ℕ} (hk : 1 ≤ k)
    (F : Finset ((Fin k → Bool) × (Fin k → Bool))) (hF : F ⊆ cubeEdges k)
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b ∧ w a b ≤ 1) :
    cubeHomDensitySub k F hF w ^ (cubeEdges k).card ≤
      cubeHomDensity k w ^ F.card :=
  cubeHomDensity_subgraph_le_of_nonneg hk F hF (fun a b ↦ (hw a b).1)

/-- Bipartite Sidorenko inequality for hypercubes:
`bipEdgeDensity w ^ (k * 2 ^ (k - 1)) ≤ cubeHomDensity k w`. -/
theorem cubeHomDensity_ge_pow {k : ℕ} (hk : 1 ≤ k)
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b) :
    bipEdgeDensity w ^ (k * 2 ^ (k - 1)) ≤ cubeHomDensity k w := by
  rcases cubeEdges_nonempty hk with ⟨e₀, he₀⟩
  have hF : ({e₀} : Finset ((Fin k → Bool) × (Fin k → Bool))) ⊆ cubeEdges k :=
    Finset.singleton_subset_iff.mpr he₀
  have hsub_ineq := cubeHomDensity_subgraph_le_of_nonneg hk {e₀} hF hw
  rw [card_cubeEdges hk, Finset.card_singleton, pow_one] at hsub_ineq
  have hsub_eq : cubeHomDensitySub k {e₀} hF w = bipEdgeDensity w := by
    let u₀ : {u : Fin k → Bool // u ∈ W₀ k} := ⟨e₀.1, mem_W₀_of_mem_cubeEdges he₀⟩
    let v₀ : {v : Fin k → Bool // v ∈ W₁ k} := ⟨e₀.2, mem_W₁_of_mem_cubeEdges he₀⟩
    let R₀ := {u : {u : Fin k → Bool // u ∈ W₀ k} // u ≠ u₀} → α
    let R₁ := {v : {v : Fin k → Bool // v ∈ W₁ k} // v ≠ v₀} → β
    let eq₀ : ({u : Fin k → Bool // u ∈ W₀ k} → α) ≃ α × R₀ :=
      Equiv.piSplitAt u₀ (fun _ ↦ α)
    let eq₁ : ({v : Fin k → Bool // v ∈ W₁ k} → β) ≃ β × R₁ :=
      Equiv.piSplitAt v₀ (fun _ ↦ β)
    let eqAssign : BipAssignment k α β ≃ (α × R₀) × (β × R₁) :=
      Equiv.prodCongr eq₀ eq₁
    have hcard : Fintype.card (BipAssignment k α β) =
        (Fintype.card α * Fintype.card R₀) * (Fintype.card β * Fintype.card R₁) := by
      rw [Fintype.card_congr eqAssign, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    have hsum : (∑ p : BipAssignment k α β,
        ∏ e ∈ ({e₀} : Finset ((Fin k → Bool) × (Fin k → Bool))).attach,
          w (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges (hF e.2)⟩)
            (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges (hF e.2)⟩)) =
        (Fintype.card R₀ : ℝ) * (Fintype.card R₁ : ℝ) * ∑ a : α, ∑ b : β, w a b := by
      have hprod1 : ∀ p : BipAssignment k α β,
          (∏ e ∈ ({e₀} : Finset ((Fin k → Bool) × (Fin k → Bool))).attach,
            w (p.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges (hF e.2)⟩)
              (p.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges (hF e.2)⟩)) =
          w (p.1 u₀) (p.2 v₀) := by
        intro p
        have hatt1 : ({e₀} : Finset ((Fin k → Bool) × (Fin k → Bool))).attach =
            {⟨e₀, Finset.mem_singleton_self e₀⟩} := by
          ext ⟨x, hx⟩
          simp only [Finset.mem_attach, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
          exact Finset.mem_singleton.mp hx
        rw [hatt1, Finset.prod_singleton]
      simp_rw [hprod1]
      rw [Fintype.sum_equiv eqAssign
        (fun x : BipAssignment k α β ↦ w (x.1 u₀) (x.2 v₀))
        (fun q : (α × R₀) × (β × R₁) ↦ w q.1.1 q.2.1) (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [← Finset.mul_sum]
      ring
    unfold cubeHomDensitySub bipEdgeDensity
    rw [hsum, hcard]
    push_cast
    have hR0_pos : (0 : ℝ) < Fintype.card R₀ := Nat.cast_pos.mpr Fintype.card_pos
    have hR1_pos : (0 : ℝ) < Fintype.card R₁ := Nat.cast_pos.mpr Fintype.card_pos
    have hα_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hβ_pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
    field_simp
  rwa [hsub_eq] at hsub_ineq

/-- Dimension monotonicity of hypercube homomorphism density:
`(cubeHomDensity k w) ^ (2 * (k + 1)) ≤ (cubeHomDensity (k + 1) w) ^ k`. -/
theorem cubeHomDensity_monotone {k : ℕ} (hk : 1 ≤ k)
    {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {w : α → β → ℝ} (hw : ∀ a b, 0 ≤ w a b ∧ w a b ≤ 1) :
    cubeHomDensity k w ^ (2 * (k + 1)) ≤ cubeHomDensity (k + 1) w ^ k := by
  let emb0 : ((Fin k → Bool) × (Fin k → Bool)) → ((Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) :=
    fun e ↦ (consBool false e.1, consBool false e.2)
  have hemb0 : Function.Injective emb0 :=
    fun _ _ h ↦ Prod.ext (consBool_injective2.mp (Prod.mk.inj h).1).2
      (consBool_injective2.mp (Prod.mk.inj h).2).2
  let F₀ : Finset ((Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) := (cubeEdges k).image emb0
  have hF₀ : F₀ ⊆ cubeEdges (k + 1) := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rcases mem_cubeEdges_iff.mp he with ⟨hu, hv, hadj⟩
    exact mem_cubeEdges_iff.mpr ⟨cons_false_mem_W₀_iff.mpr hu, cons_false_mem_W₁_iff.mpr hv,
      hypercube_adj_cons_iff.mpr (Or.inr ⟨rfl, hadj⟩)⟩
  have hF₀_card : F₀.card = k * 2 ^ (k - 1) := by
    rw [Finset.card_image_of_injective _ hemb0, card_cubeEdges hk]
  have hsub_eq : cubeHomDensitySub (k + 1) F₀ hF₀ w = cubeHomDensity k w := by
    have hmem_u0 : ∀ {x : Fin (k + 1) → Bool}, x ∈ W₀ (k + 1) → x 0 = false → Fin.tail x ∈ W₀ k := by
      intro x hx hx0; rw [← consBool_self_tail x, hx0] at hx; exact cons_false_mem_W₀_iff.mp hx
    have hmem_u1 : ∀ {x : Fin (k + 1) → Bool}, x ∈ W₀ (k + 1) → x 0 = true → Fin.tail x ∈ W₁ k := by
      intro x hx hx0; rw [← consBool_self_tail x, hx0] at hx; exact cons_true_mem_W₀_iff.mp hx
    have hmem_v0 : ∀ {y : Fin (k + 1) → Bool}, y ∈ W₁ (k + 1) → y 0 = false → Fin.tail y ∈ W₁ k := by
      intro y hy hy0; rw [← consBool_self_tail y, hy0] at hy; exact cons_false_mem_W₁_iff.mp hy
    have hmem_v1 : ∀ {y : Fin (k + 1) → Bool}, y ∈ W₁ (k + 1) → y 0 = true → Fin.tail y ∈ W₀ k := by
      intro y hy hy0; rw [← consBool_self_tail y, hy0] at hy; exact cons_true_mem_W₁_iff.mp hy
    let splitAssign : BipAssignment (k + 1) α β ≃ BipAssignment k α β × BipAssignment k β α :=
      { toFun := fun P ↦
          ((fun u ↦ P.1 ⟨consBool false u.1, cons_false_mem_W₀_iff.mpr u.2⟩,
            fun v ↦ P.2 ⟨consBool false v.1, cons_false_mem_W₁_iff.mpr v.2⟩),
           (fun u ↦ P.2 ⟨consBool true u.1, cons_true_mem_W₁_iff.mpr u.2⟩,
            fun v ↦ P.1 ⟨consBool true v.1, cons_true_mem_W₀_iff.mpr v.2⟩))
        invFun := fun pq ↦
          (fun x ↦ if hx0 : x.1 0 = false then
              pq.1.1 ⟨Fin.tail x.1, hmem_u0 x.2 hx0⟩
            else
              pq.2.2 ⟨Fin.tail x.1, hmem_u1 x.2 (Bool.eq_true_of_not_eq_false hx0)⟩,
           fun y ↦ if hy0 : y.1 0 = false then
              pq.1.2 ⟨Fin.tail y.1, hmem_v0 y.2 hy0⟩
            else
              pq.2.1 ⟨Fin.tail y.1, hmem_v1 y.2 (Bool.eq_true_of_not_eq_false hy0)⟩)
        left_inv := fun P ↦ by
          ext x
          · dsimp only
            split_ifs with hx0
            · exact congrArg P.1 (Subtype.ext (by dsimp only; rw [← hx0, consBool_self_tail]))
            · have hxt : x.1 0 = true := Bool.eq_true_of_not_eq_false hx0
              exact congrArg P.1 (Subtype.ext (by dsimp only; rw [← hxt, consBool_self_tail]))
          · dsimp only
            split_ifs with hy0
            · exact congrArg P.2 (Subtype.ext (by dsimp only; rw [← hy0, consBool_self_tail]))
            · have hyt : x.1 0 = true := Bool.eq_true_of_not_eq_false hy0
              exact congrArg P.2 (Subtype.ext (by dsimp only; rw [← hyt, consBool_self_tail]))
        right_inv := fun pq ↦ by
          ext u <;> simp }
    have hcard : Fintype.card (BipAssignment (k + 1) α β) =
        Fintype.card (BipAssignment k α β) * Fintype.card (BipAssignment k β α) := by
      rw [Fintype.card_congr splitAssign, Fintype.card_prod]
    have hprod_eq : ∀ P : BipAssignment (k + 1) α β,
        (∏ e' ∈ F₀.attach,
          w (P.1 ⟨e'.1.1, mem_W₀_of_mem_cubeEdges (hF₀ e'.2)⟩)
            (P.2 ⟨e'.1.2, mem_W₁_of_mem_cubeEdges (hF₀ e'.2)⟩)) =
        ∏ e ∈ (cubeEdges k).attach,
          w ((splitAssign P).1.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
            ((splitAssign P).1.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩) := by
      intro P
      let Q : ((Fin (k + 1) → Bool) × (Fin (k + 1) → Bool)) → ℝ := fun e' ↦
        if he' : e' ∈ cubeEdges (k + 1) then
          w (P.1 ⟨e'.1, mem_W₀_of_mem_cubeEdges he'⟩)
            (P.2 ⟨e'.2, mem_W₁_of_mem_cubeEdges he'⟩)
        else 1
      have h1 : (∏ e' ∈ F₀.attach,
          w (P.1 ⟨e'.1.1, mem_W₀_of_mem_cubeEdges (hF₀ e'.2)⟩)
            (P.2 ⟨e'.1.2, mem_W₁_of_mem_cubeEdges (hF₀ e'.2)⟩)) =
          ∏ e' ∈ F₀.attach, Q e'.1 := by
        refine Finset.prod_congr rfl (fun e' _ ↦ ?_)
        dsimp only [Q]
        rw [dif_pos (hF₀ e'.2)]
      rw [h1, Finset.prod_attach F₀ Q,
        Finset.prod_image (fun _ _ _ _ h ↦ hemb0 h),
        ← Finset.prod_attach (cubeEdges k) (fun e ↦ Q (emb0 e))]
      refine Finset.prod_congr rfl (fun e _ ↦ ?_)
      have he' : emb0 e.1 ∈ cubeEdges (k + 1) :=
        hF₀ (Finset.mem_image_of_mem emb0 e.2)
      dsimp only [Q, emb0, splitAssign]
      rw [dif_pos he']
      rfl
    unfold cubeHomDensitySub cubeHomDensity
    simp_rw [hprod_eq]
    rw [Fintype.sum_equiv splitAssign
      (fun P : BipAssignment (k + 1) α β ↦
        ∏ e ∈ (cubeEdges k).attach,
          w ((splitAssign P).1.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
            ((splitAssign P).1.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩))
      (fun pq : BipAssignment k α β × BipAssignment k β α ↦
        ∏ e ∈ (cubeEdges k).attach,
          w (pq.1.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩)
            (pq.1.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩))
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hcard]
    push_cast
    have hA_pos : (0 : ℝ) < Fintype.card (BipAssignment k α β) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hB_pos : (0 : ℝ) < Fintype.card (BipAssignment k β α) :=
      Nat.cast_pos.mpr Fintype.card_pos
    field_simp
  have hsub := cubeHomDensity_subgraph_le (by omega : 1 ≤ k + 1) F₀ hF₀ hw
  rw [hsub_eq, hF₀_card, card_cubeEdges (by omega : 1 ≤ k + 1)] at hsub
  have hpow_k : (k + 1) * 2 ^ ((k + 1) - 1) = (2 * (k + 1)) * 2 ^ (k - 1) := by
    have hk_eq : (k + 1) - 1 = (k - 1) + 1 := by omega
    rw [hk_eq, pow_succ]
    ring
  rw [hpow_k,
    pow_mul (cubeHomDensity k w) (2 * (k + 1)) (2 ^ (k - 1)),
    pow_mul (cubeHomDensity (k + 1) w) k (2 ^ (k - 1))] at hsub
  have hnn_k : 0 ≤ cubeHomDensity k w ^ (2 * (k + 1)) :=
    pow_nonneg (cubeHomDensity_nonneg (fun a b ↦ (hw a b).1)) _
  have hnn_k1 : 0 ≤ cubeHomDensity (k + 1) w ^ k :=
    pow_nonneg (cubeHomDensity_nonneg (fun a b ↦ (hw a b).1)) _
  exact (pow_le_pow_iff_left₀ (n := 2 ^ (k - 1)) hnn_k hnn_k1 (by positivity)).mp hsub

/- Section 9: Injective Bipartite Copies and Greedy Vertex-Disjoint Packing -/

/-- Indicator weight `1` / `0` of adjacency in `H` between `U` and `W`. -/
abbrev bipAdjWeight {γ : Type*} (H : SimpleGraph γ) [DecidableRel H.Adj]
    (U W : Finset γ) (u : U) (v : W) : ℝ :=
  if H.Adj u.1 v.1 then (1 : ℝ) else 0

theorem bipAdjWeight_bounds {γ : Type*} (H : SimpleGraph γ) [DecidableRel H.Adj]
    (U W : Finset γ) (u : U) (v : W) :
    0 ≤ bipAdjWeight H U W u v ∧ bipAdjWeight H U W u v ≤ 1 := by
  dsimp only [bipAdjWeight]
  split_ifs <;> norm_num

theorem bipEdgeDensity_bipAdjWeight_le_one {γ : Type*} (H : SimpleGraph γ) [DecidableRel H.Adj]
    (U W : Finset γ) :
    bipEdgeDensity (bipAdjWeight H U W) ≤ 1 := by
  unfold bipEdgeDensity
  by_cases hden : (Fintype.card U : ℝ) * (Fintype.card W : ℝ) = 0
  · rw [hden, div_zero]
    exact zero_le_one
  · have hpos : 0 < (Fintype.card U : ℝ) * (Fintype.card W : ℝ) :=
      lt_of_le_of_ne (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Ne.symm hden)
    rw [div_le_one hpos]
    calc
      (∑ u : U, ∑ v : W, bipAdjWeight H U W u v)
          ≤ ∑ _u : U, ∑ _v : W, (1 : ℝ) :=
            Finset.sum_le_sum (fun u _ ↦
              Finset.sum_le_sum (fun v _ ↦ (bipAdjWeight_bounds H U W u v).2))
      _ = (Fintype.card U : ℝ) * (Fintype.card W : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]

private theorem sum_bipAdjWeight_eq_card_edges {γ : Type*}
    (H : SimpleGraph γ) [DecidableRel H.Adj] (U W : Finset γ) :
    (∑ u : U, ∑ v : W, bipAdjWeight H U W u v) =
      (((U ×ˢ W).filter (fun uv ↦ H.Adj uv.1 uv.2)).card : ℝ) := by
  dsimp only [bipAdjWeight]
  calc
    (∑ u : U, ∑ v : W, if H.Adj u.1 v.1 then (1 : ℝ) else 0)
        = ∑ u : U, ∑ v ∈ W, (if H.Adj u.1 v then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun u _ ↦
            Finset.sum_coe_sort W (fun v ↦ if H.Adj u.1 v then (1 : ℝ) else 0))
    _ = ∑ u ∈ U, ∑ v ∈ W, (if H.Adj u v then (1 : ℝ) else 0) :=
          Finset.sum_coe_sort U (fun u ↦ ∑ v ∈ W, if H.Adj u v then (1 : ℝ) else 0)
    _ = (((U ×ˢ W).filter (fun uv ↦ H.Adj uv.1 uv.2)).card : ℝ) := by
          rw [← Finset.sum_product U W (fun uv ↦ if H.Adj uv.1 uv.2 then (1 : ℝ) else 0),
            Finset.sum_boole]

theorem card_bipAssignment_finset {k M : ℕ} (hk : 1 ≤ k) {γ : Type*}
    {U W : Finset γ} (hU : U.card = M) (hW : W.card = M) :
    Fintype.card (BipAssignment k U W) = M ^ (2 ^ k) := by
  have hc0 : Fintype.card {u : Fin k → Bool // u ∈ W₀ k} = 2 ^ (k - 1) :=
    (Fintype.card_congr (Equiv.refl _)).trans ((Fintype.card_coe (W₀ k)).trans (card_W₀ hk))
  have hc1 : Fintype.card {v : Fin k → Bool // v ∈ W₁ k} = 2 ^ (k - 1) :=
    (Fintype.card_congr (Equiv.refl _)).trans ((Fintype.card_coe (W₁ k)).trans (card_W₁ hk))
  have hcU : Fintype.card U = M := (Fintype.card_coe U).trans hU
  have hcW : Fintype.card W = M := (Fintype.card_coe W).trans hW
  unfold BipAssignment
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hc0, hc1, hcU, hcW, ← pow_add]
  congr 1
  have hk1 : k = (k - 1) + 1 := by omega
  conv_rhs => rw [hk1, pow_succ]
  omega

/-- Finset of all bipartite homomorphisms `q : BipAssignment k U W` preserving all `cubeEdges k`. -/
def bipHomCopies (k : ℕ) {γ : Type*} [DecidableEq γ]
    (H : SimpleGraph γ) [DecidableRel H.Adj] (U W : Finset γ) :
    Finset (BipAssignment k U W) :=
  Finset.univ.filter (fun q ↦
    ∀ e ∈ (cubeEdges k).attach,
      H.Adj (q.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩).1
        (q.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩).1)

/-- Finset of injective bipartite homomorphisms `q : BipAssignment k U W` where `q.1` and `q.2`
are injective and all `cubeEdges k` map to edges of `H`. -/
def injBipCopies (k : ℕ) {γ : Type*} [DecidableEq γ]
    (H : SimpleGraph γ) [DecidableRel H.Adj] (U W : Finset γ) :
    Finset (BipAssignment k U W) :=
  Finset.univ.filter (fun q ↦
    Function.Injective q.1 ∧
    Function.Injective q.2 ∧
    ∀ e ∈ (cubeEdges k).attach,
      H.Adj (q.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges e.2⟩).1
        (q.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges e.2⟩).1)

/-- Convert an injective bipartite homomorphism `q ∈ injBipCopies k H U W` (for `Disjoint U W`)
into a `SimpleGraph.Copy (hypercube k) H`. -/
def copyOfInjBip {k : ℕ} {γ : Type*} [DecidableEq γ]
    {H : SimpleGraph γ} [DecidableRel H.Adj] {U W : Finset γ}
    (_hk : 1 ≤ k) (hdisj : Disjoint U W)
    (q : BipAssignment k U W) (hq : q ∈ injBipCopies k H U W) :
    Copy (hypercube k) H where
  toHom :=
    { toFun := fun x ↦
        if hx : x ∈ W₀ k then
          (q.1 ⟨x, hx⟩).1
        else
          (q.2 ⟨x, mem_W₁_iff_not_mem_W₀.mpr hx⟩).1
      map_rel' := by
        rcases (Finset.mem_filter.mp hq).2 with ⟨_, _, hadj_all⟩
        intro x y hxy
        by_cases hx : x ∈ W₀ k
        · have hy : y ∈ W₁ k := mem_W₁_of_adj_of_mem_W₀ hx hxy
          have hy_not : y ∉ W₀ k := mem_W₁_iff_not_mem_W₀.mp hy
          rw [dif_pos hx, dif_neg hy_not]
          have he : (x, y) ∈ cubeEdges k := mem_cubeEdges_iff.mpr ⟨hx, hy, hxy⟩
          exact hadj_all ⟨(x, y), he⟩ (Finset.mem_attach _ _)
        · have hx₁ : x ∈ W₁ k := mem_W₁_iff_not_mem_W₀.mpr hx
          have hy₀ : y ∈ W₀ k := mem_W₀_of_adj_of_mem_W₁ hx₁ hxy.symm
          rw [dif_neg hx, dif_pos hy₀]
          have he : (y, x) ∈ cubeEdges k := mem_cubeEdges_iff.mpr ⟨hy₀, hx₁, hxy.symm⟩
          exact (hadj_all ⟨(y, x), he⟩ (Finset.mem_attach _ _)).symm }
  injective' := by
    rcases (Finset.mem_filter.mp hq).2 with ⟨hinj1, hinj2, _⟩
    intro x y hEq
    change (if hx : x ∈ W₀ k then (q.1 ⟨x, hx⟩).1
      else (q.2 ⟨x, mem_W₁_iff_not_mem_W₀.mpr hx⟩).1) =
      (if hy : y ∈ W₀ k then (q.1 ⟨y, hy⟩).1
      else (q.2 ⟨y, mem_W₁_iff_not_mem_W₀.mpr hy⟩).1) at hEq
    by_cases hx : x ∈ W₀ k <;> by_cases hy : y ∈ W₀ k
    · rw [dif_pos hx, dif_pos hy] at hEq
      exact congrArg Subtype.val (hinj1 (Subtype.ext hEq))
    · rw [dif_pos hx, dif_neg hy] at hEq
      have hmemU : (q.1 ⟨x, hx⟩).1 ∈ U := (q.1 ⟨x, hx⟩).2
      have hmemW : (q.1 ⟨x, hx⟩).1 ∈ W := hEq ▸ (q.2 ⟨y, mem_W₁_iff_not_mem_W₀.mpr hy⟩).2
      exact False.elim (Finset.disjoint_left.mp hdisj hmemU hmemW)
    · rw [dif_neg hx, dif_pos hy] at hEq
      have hmemU : (q.2 ⟨x, mem_W₁_iff_not_mem_W₀.mpr hx⟩).1 ∈ U := hEq ▸ (q.1 ⟨y, hy⟩).2
      have hmemW : (q.2 ⟨x, mem_W₁_iff_not_mem_W₀.mpr hx⟩).1 ∈ W :=
        (q.2 ⟨x, mem_W₁_iff_not_mem_W₀.mpr hx⟩).2
      exact False.elim (Finset.disjoint_left.mp hdisj hmemU hmemW)
    · rw [dif_neg hx, dif_neg hy] at hEq
      exact congrArg Subtype.val (hinj2 (Subtype.ext hEq))

theorem copyOfInjBip_mem_U {k : ℕ} {γ : Type*} [DecidableEq γ]
    {H : SimpleGraph γ} [DecidableRel H.Adj] {U W : Finset γ}
    (hk : 1 ≤ k) (hdisj : Disjoint U W)
    (q : BipAssignment k U W) (hq : q ∈ injBipCopies k H U W)
    {x : Fin k → Bool} (hx : x ∈ W₀ k) :
    copyOfInjBip hk hdisj q hq x ∈ U := by
  change (if hx' : x ∈ W₀ k then (q.1 ⟨x, hx'⟩).1 else _) ∈ U
  rw [dif_pos hx]
  exact (q.1 ⟨x, hx⟩).2

theorem copyOfInjBip_mem_W {k : ℕ} {γ : Type*} [DecidableEq γ]
    {H : SimpleGraph γ} [DecidableRel H.Adj] {U W : Finset γ}
    (hk : 1 ≤ k) (hdisj : Disjoint U W)
    (q : BipAssignment k U W) (hq : q ∈ injBipCopies k H U W)
    {x : Fin k → Bool} (hx : x ∈ W₁ k) :
    copyOfInjBip hk hdisj q hq x ∈ W := by
  have hx_not : x ∉ W₀ k := mem_W₁_iff_not_mem_W₀.mp hx
  change (if hx' : x ∈ W₀ k then (q.1 ⟨x, hx'⟩).1
    else (q.2 ⟨x, mem_W₁_iff_not_mem_W₀.mpr hx'⟩).1) ∈ W
  rw [dif_neg hx_not]
  exact (q.2 ⟨x, hx⟩).2

theorem copyOfInjBip_mem_union {k : ℕ} {γ : Type*} [DecidableEq γ]
    {H : SimpleGraph γ} [DecidableRel H.Adj] {U W : Finset γ}
    (hk : 1 ≤ k) (hdisj : Disjoint U W)
    (q : BipAssignment k U W) (hq : q ∈ injBipCopies k H U W)
    (x : Fin k → Bool) :
    copyOfInjBip hk hdisj q hq x ∈ U ∪ W := by
  by_cases hx : x ∈ W₀ k
  · exact Finset.mem_union_left W (copyOfInjBip_mem_U hk hdisj q hq hx)
  · exact Finset.mem_union_right U
      (copyOfInjBip_mem_W hk hdisj q hq (mem_W₁_iff_not_mem_W₀.mpr hx))

private def bipSubHomCopies (k : ℕ)
    (F : Finset ((Fin k → Bool) × (Fin k → Bool))) (hF : F ⊆ cubeEdges k)
    {γ : Type*} [DecidableEq γ] (H : SimpleGraph γ) [DecidableRel H.Adj]
    (U W : Finset γ) : Finset (BipAssignment k U W) :=
  Finset.univ.filter (fun q ↦
    ∀ e ∈ F.attach,
      H.Adj (q.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges (hF e.2)⟩).1
        (q.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges (hF e.2)⟩).1)

private theorem card_bipSubHomCopies_eq {k M : ℕ} (hk : 1 ≤ k)
    (F : Finset ((Fin k → Bool) × (Fin k → Bool))) (hF : F ⊆ cubeEdges k)
    {γ : Type*} [DecidableEq γ] (H : SimpleGraph γ) [DecidableRel H.Adj]
    {U W : Finset γ} (hU : U.card = M) (hW : W.card = M) (hM : 0 < M) :
    ((bipSubHomCopies k F hF H U W).card : ℝ) =
      ((M : ℝ) ^ (2 ^ k)) * cubeHomDensitySub k F hF (bipAdjWeight H U W) := by
  have hcard : Fintype.card (BipAssignment k U W) = M ^ (2 ^ k) :=
    card_bipAssignment_finset hk hU hW
  have hN_pos : 0 < (Fintype.card (BipAssignment k U W) : ℝ) := by
    rw [hcard]
    positivity
  unfold cubeHomDensitySub
  have hcast : ((M : ℝ) ^ (2 ^ k)) = (Fintype.card (BipAssignment k U W) : ℝ) := by
    rw [hcard]
    push_cast
    rfl
  rw [hcast, mul_div_cancel₀ _ (ne_of_gt hN_pos)]
  have hterm : ∀ q : BipAssignment k U W,
      (∏ e ∈ F.attach,
        bipAdjWeight H U W
          (q.1 ⟨e.1.1, mem_W₀_of_mem_cubeEdges (hF e.2)⟩)
          (q.2 ⟨e.1.2, mem_W₁_of_mem_cubeEdges (hF e.2)⟩)) =
      if q ∈ bipSubHomCopies k F hF H U W then (1 : ℝ) else 0 := by
    intro q
    by_cases hq : q ∈ bipSubHomCopies k F hF H U W
    · rw [if_pos hq]
      have hall := (Finset.mem_filter.mp hq).2
      exact Finset.prod_eq_one (fun e he ↦ if_pos (hall e he))
    · rw [if_neg hq]
      simp only [bipSubHomCopies, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases Classical.not_forall.mp hq with ⟨e, he⟩
      rw [Classical.not_imp] at he
      exact Finset.prod_eq_zero he.1 (if_neg he.2)
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem card_bipHomCopies_eq {k M : ℕ} (hk : 1 ≤ k)
    {γ : Type*} [DecidableEq γ] (H : SimpleGraph γ) [DecidableRel H.Adj]
    {U W : Finset γ} (hU : U.card = M) (hW : W.card = M) (hM : 0 < M) :
    ((bipHomCopies k H U W).card : ℝ) =
      ((M : ℝ) ^ (2 ^ k)) * cubeHomDensity k (bipAdjWeight H U W) :=
  card_bipSubHomCopies_eq hk (cubeEdges k) Finset.Subset.rfl H hU hW hM

private theorem card_bad_fst_le {k M : ℕ} (hk : 1 ≤ k)
    {γ : Type*} [DecidableEq γ] (H : SimpleGraph γ) [DecidableRel H.Adj]
    {U W : Finset γ} (hU : U.card = M) (hW : W.card = M) (hM : 0 < M)
    (hp : 0 < bipEdgeDensity (bipAdjWeight H U W))
    {u₁ u₂ : {u : Fin k → Bool // u ∈ W₀ k}} (hu_ne : u₁ ≠ u₂) :
    ((M : ℝ) * bipEdgeDensity (bipAdjWeight H U W) ^ k) *
      (((bipHomCopies k H U W).filter (fun q ↦ q.1 u₁ = q.1 u₂)).card : ℝ) ≤
      ((M : ℝ) ^ (2 ^ k)) * cubeHomDensity k (bipAdjWeight H U W) := by
  rcases Finset.card_pos.mp (hU ▸ hM) with ⟨uU, huU⟩
  rcases Finset.card_pos.mp (hW ▸ hM) with ⟨vW, hvW⟩
  have : Nonempty U := ⟨⟨uU, huU⟩⟩
  have : Nonempty W := ⟨⟨vW, hvW⟩⟩
  let F₀ : Finset ((Fin k → Bool) × (Fin k → Bool)) := (cubeEdges k).filter (fun e ↦ e.1 ≠ u₁.1)
  have hF₀ : F₀ ⊆ cubeEdges k := Finset.filter_subset _ _
  have hF₀_card : k + F₀.card = (cubeEdges k).card := by
    let F₀c := (cubeEdges k).filter (fun e ↦ e.1 = u₁.1)
    have hdisjF : Disjoint F₀c F₀ := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      exact h2 h1
    have hunionF : F₀c ∪ F₀ = cubeEdges k := by
      ext e
      simp only [F₀c, F₀, Finset.mem_union, Finset.mem_filter]
      by_cases h : e.1 = u₁.1 <;> simp [h]
    have hcard_c : F₀c.card = k := card_cubeEdges_fst_eq u₁.2
    have hsum_c := (Finset.card_union_of_disjoint hdisjF).symm.trans (congrArg Finset.card hunionF)
    omega
  let SubHom := bipSubHomCopies k F₀ hF₀ H U W
  let SubEq := SubHom.filter (fun q ↦ q.1 u₁ = q.1 u₂)
  have hBad_sub : (bipHomCopies k H U W).filter (fun q ↦ q.1 u₁ = q.1 u₂) ⊆ SubEq := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_hom, hq_eq⟩
    have hall := (Finset.mem_filter.mp hq_hom).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun e _ ↦ hall ⟨e.1, hF₀ e.2⟩ (Finset.mem_attach _ _)⟩, hq_eq⟩
  have hbij : (SubEq ×ˢ (Finset.univ : Finset U)).card = SubHom.card := by
    refine Finset.card_bij (fun p _ ↦ (Function.update p.1.1 u₁ p.2, p.1.2)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp_sub, _⟩
      have hall := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_sub).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦ ?_⟩
      have hne_val : e.1.1 ≠ u₁.1 := (Finset.mem_filter.mp e.2).2
      have hne_sub : (⟨e.1.1, mem_W₀_of_mem_cubeEdges (hF₀ e.2)⟩ :
          {u : Fin k → Bool // u ∈ W₀ k}) ≠ u₁ := fun h ↦ hne_val (congrArg Subtype.val h)
      dsimp only
      rw [Function.update_of_ne hne_sub]
      exact hall e he
    · intro a ha b hb hEq
      have ha_eq : a.1.1 u₁ = a.1.1 u₂ := (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
      have hb_eq : b.1.1 u₁ = b.1.1 u₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2
      have h1 : Function.update a.1.1 u₁ a.2 = Function.update b.1.1 u₁ b.2 := (Prod.mk.inj hEq).1
      have h2 : a.1.2 = b.1.2 := (Prod.mk.inj hEq).2
      have hval : a.2 = b.2 := by
        have h := congrFun h1 u₁
        simpa only [Function.update_self] using h
      have hfun : a.1.1 = b.1.1 := by
        funext u
        by_cases hu : u = u₁
        · subst hu
          have hu₂ := congrFun h1 u₂
          rw [Function.update_of_ne hu_ne.symm, Function.update_of_ne hu_ne.symm] at hu₂
          rw [ha_eq, hb_eq, hu₂]
        · have hu' := congrFun h1 u
          simpa only [Function.update_of_ne hu] using hu'
      exact Prod.ext (Prod.ext hfun h2) hval
    · intro q hq
      have hall := (Finset.mem_filter.mp hq).2
      let q₀ : BipAssignment k U W := (Function.update q.1 u₁ (q.1 u₂), q.2)
      have hq₀_sub : q₀ ∈ SubHom := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦ ?_⟩
        have hne_val : e.1.1 ≠ u₁.1 := (Finset.mem_filter.mp e.2).2
        have hne_sub : (⟨e.1.1, mem_W₀_of_mem_cubeEdges (hF₀ e.2)⟩ :
            {u : Fin k → Bool // u ∈ W₀ k}) ≠ u₁ := fun h ↦ hne_val (congrArg Subtype.val h)
        dsimp only [q₀]
        rw [Function.update_of_ne hne_sub]
        exact hall e he
      have hq₀_eq : q₀.1 u₁ = q₀.1 u₂ := by
        dsimp only [q₀]
        rw [Function.update_self, Function.update_of_ne hu_ne.symm]
      refine ⟨(q₀, q.1 u₁),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq₀_sub, hq₀_eq⟩, Finset.mem_univ _⟩, ?_⟩
      ext x
      · dsimp only [q₀]
        by_cases hx : x = u₁
        · subst hx; simp
        · simp [hx]
      · rfl
  have hbad_nat : ((bipHomCopies k H U W).filter (fun q ↦ q.1 u₁ = q.1 u₂)).card * M ≤
      SubHom.card := by
    have hcU : (Finset.univ : Finset U).card = M := by
      rw [Finset.card_univ, Fintype.card_coe, hU]
    calc
      ((bipHomCopies k H U W).filter (fun q ↦ q.1 u₁ = q.1 u₂)).card * M
          ≤ SubEq.card * M := Nat.mul_le_mul_right M (Finset.card_le_card hBad_sub)
      _ = (SubEq ×ˢ (Finset.univ : Finset U)).card := by rw [Finset.card_product, hcU]
      _ = SubHom.card := hbij
  have hbad_real : (M : ℝ) *
      (((bipHomCopies k H U W).filter (fun q ↦ q.1 u₁ = q.1 u₂)).card : ℝ) ≤
      ((M : ℝ) ^ (2 ^ k)) * cubeHomDensitySub k F₀ hF₀ (bipAdjWeight H U W) := by
    have h1 : (((bipHomCopies k H U W).filter (fun q ↦ q.1 u₁ = q.1 u₂)).card : ℝ) * (M : ℝ) ≤
        (SubHom.card : ℝ) := by exact_mod_cast hbad_nat
    rw [mul_comm, ← card_bipSubHomCopies_eq hk F₀ hF₀ H hU hW hM]
    exact h1
  let p := bipEdgeDensity (bipAdjWeight H U W)
  let sub := cubeHomDensitySub k F₀ hF₀ (bipAdjWeight H U W)
  let hom := cubeHomDensity k (bipAdjWeight H U W)
  let E := (cubeEdges k).card
  have hE_pos : E ≠ 0 := by
    dsimp only [E]
    rw [card_cubeEdges hk]
    positivity
  have hsub_nn : 0 ≤ sub :=
    cubeHomDensitySub_nonneg F₀ hF₀ (fun a b ↦ (bipAdjWeight_bounds H U W a b).1)
  have hhom_nn : 0 ≤ hom :=
    cubeHomDensity_nonneg (fun a b ↦ (bipAdjWeight_bounds H U W a b).1)
  have hsub_pow : sub ^ E ≤ hom ^ F₀.card :=
    cubeHomDensity_subgraph_le hk F₀ hF₀ (bipAdjWeight_bounds H U W)
  have hp_pow : (p ^ k) ^ E ≤ hom ^ k := by
    have hsid : p ^ E ≤ hom := by
      dsimp only [E]
      rw [card_cubeEdges hk]
      exact cubeHomDensity_ge_pow hk (fun a b ↦ (bipAdjWeight_bounds H U W a b).1)
    have hsid_k : (p ^ E) ^ k ≤ hom ^ k :=
      pow_le_pow_left₀ (pow_nonneg hp.le E) hsid k
    rwa [← pow_mul, Nat.mul_comm, pow_mul] at hsid_k
  have hprod_pow : (p ^ k * sub) ^ E ≤ hom ^ E := by
    calc
      (p ^ k * sub) ^ E = (p ^ k) ^ E * sub ^ E := mul_pow (p ^ k) sub E
      _ ≤ hom ^ k * hom ^ F₀.card :=
            mul_le_mul hp_pow hsub_pow (pow_nonneg hsub_nn E) (pow_nonneg hhom_nn k)
      _ = hom ^ (k + F₀.card) := (pow_add hom k F₀.card).symm
      _ = hom ^ E := by rw [hF₀_card]
  have hpk_sub : p ^ k * sub ≤ hom :=
    (pow_le_pow_iff_left₀ (mul_nonneg (pow_nonneg hp.le k) hsub_nn) hhom_nn hE_pos).mp hprod_pow
  calc
    ((M : ℝ) * p ^ k) *
        (((bipHomCopies k H U W).filter (fun q ↦ q.1 u₁ = q.1 u₂)).card : ℝ)
        = p ^ k * ((M : ℝ) *
            (((bipHomCopies k H U W).filter (fun q ↦ q.1 u₁ = q.1 u₂)).card : ℝ)) := by ring
    _ ≤ p ^ k * (((M : ℝ) ^ (2 ^ k)) * sub) :=
          mul_le_mul_of_nonneg_left hbad_real (pow_nonneg hp.le k)
    _ = ((M : ℝ) ^ (2 ^ k)) * (p ^ k * sub) := by ring
    _ ≤ ((M : ℝ) ^ (2 ^ k)) * hom :=
          mul_le_mul_of_nonneg_left hpk_sub (by positivity)

private theorem card_bad_snd_le {k M : ℕ} (hk : 1 ≤ k)
    {γ : Type*} [DecidableEq γ] (H : SimpleGraph γ) [DecidableRel H.Adj]
    {U W : Finset γ} (hU : U.card = M) (hW : W.card = M) (hM : 0 < M)
    (hp : 0 < bipEdgeDensity (bipAdjWeight H U W))
    {v₁ v₂ : {v : Fin k → Bool // v ∈ W₁ k}} (hv_ne : v₁ ≠ v₂) :
    ((M : ℝ) * bipEdgeDensity (bipAdjWeight H U W) ^ k) *
      (((bipHomCopies k H U W).filter (fun q ↦ q.2 v₁ = q.2 v₂)).card : ℝ) ≤
      ((M : ℝ) ^ (2 ^ k)) * cubeHomDensity k (bipAdjWeight H U W) := by
  rcases Finset.card_pos.mp (hU ▸ hM) with ⟨uU, huU⟩
  rcases Finset.card_pos.mp (hW ▸ hM) with ⟨vW, hvW⟩
  have : Nonempty U := ⟨⟨uU, huU⟩⟩
  have : Nonempty W := ⟨⟨vW, hvW⟩⟩
  let F₁ : Finset ((Fin k → Bool) × (Fin k → Bool)) := (cubeEdges k).filter (fun e ↦ e.2 ≠ v₁.1)
  have hF₁ : F₁ ⊆ cubeEdges k := Finset.filter_subset _ _
  have hF₁_card : k + F₁.card = (cubeEdges k).card := by
    let F₁c := (cubeEdges k).filter (fun e ↦ e.2 = v₁.1)
    have hdisjF : Disjoint F₁c F₁ := by
      rw [Finset.disjoint_filter]
      intro _ _ h1 h2
      exact h2 h1
    have hunionF : F₁c ∪ F₁ = cubeEdges k := by
      ext e
      simp only [F₁c, F₁, Finset.mem_union, Finset.mem_filter]
      by_cases h : e.2 = v₁.1 <;> simp [h]
    have hcard_c : F₁c.card = k := card_cubeEdges_snd_eq v₁.2
    have hsum_c := (Finset.card_union_of_disjoint hdisjF).symm.trans (congrArg Finset.card hunionF)
    omega
  let SubHom := bipSubHomCopies k F₁ hF₁ H U W
  let SubEq := SubHom.filter (fun q ↦ q.2 v₁ = q.2 v₂)
  have hBad_sub : (bipHomCopies k H U W).filter (fun q ↦ q.2 v₁ = q.2 v₂) ⊆ SubEq := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_hom, hq_eq⟩
    have hall := (Finset.mem_filter.mp hq_hom).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun e _ ↦ hall ⟨e.1, hF₁ e.2⟩ (Finset.mem_attach _ _)⟩, hq_eq⟩
  have hbij : (SubEq ×ˢ (Finset.univ : Finset W)).card = SubHom.card := by
    refine Finset.card_bij (fun p _ ↦ (p.1.1, Function.update p.1.2 v₁ p.2)) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp_sub, _⟩
      have hall := (Finset.mem_filter.mp (Finset.mem_filter.mp hp_sub).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦ ?_⟩
      have hne_val : e.1.2 ≠ v₁.1 := (Finset.mem_filter.mp e.2).2
      have hne_sub : (⟨e.1.2, mem_W₁_of_mem_cubeEdges (hF₁ e.2)⟩ :
          {v : Fin k → Bool // v ∈ W₁ k}) ≠ v₁ := fun h ↦ hne_val (congrArg Subtype.val h)
      dsimp only
      rw [Function.update_of_ne hne_sub]
      exact hall e he
    · intro a ha b hb hEq
      have ha_eq : a.1.2 v₁ = a.1.2 v₂ := (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).2
      have hb_eq : b.1.2 v₁ = b.1.2 v₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).2
      have h1 : a.1.1 = b.1.1 := (Prod.mk.inj hEq).1
      have h2 : Function.update a.1.2 v₁ a.2 = Function.update b.1.2 v₁ b.2 := (Prod.mk.inj hEq).2
      have hval : a.2 = b.2 := by
        have h := congrFun h2 v₁
        simpa only [Function.update_self] using h
      have hfun : a.1.2 = b.1.2 := by
        funext v
        by_cases hv : v = v₁
        · subst hv
          have hv₂ := congrFun h2 v₂
          rw [Function.update_of_ne hv_ne.symm, Function.update_of_ne hv_ne.symm] at hv₂
          rw [ha_eq, hb_eq, hv₂]
        · have hv' := congrFun h2 v
          simpa only [Function.update_of_ne hv] using hv'
      exact Prod.ext (Prod.ext h1 hfun) hval
    · intro q hq
      have hall := (Finset.mem_filter.mp hq).2
      let q₀ : BipAssignment k U W := (q.1, Function.update q.2 v₁ (q.2 v₂))
      have hq₀_sub : q₀ ∈ SubHom := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he ↦ ?_⟩
        have hne_val : e.1.2 ≠ v₁.1 := (Finset.mem_filter.mp e.2).2
        have hne_sub : (⟨e.1.2, mem_W₁_of_mem_cubeEdges (hF₁ e.2)⟩ :
            {v : Fin k → Bool // v ∈ W₁ k}) ≠ v₁ := fun h ↦ hne_val (congrArg Subtype.val h)
        dsimp only [q₀]
        rw [Function.update_of_ne hne_sub]
        exact hall e he
      have hq₀_eq : q₀.2 v₁ = q₀.2 v₂ := by
        dsimp only [q₀]
        rw [Function.update_self, Function.update_of_ne hv_ne.symm]
      refine ⟨(q₀, q.2 v₁),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq₀_sub, hq₀_eq⟩, Finset.mem_univ _⟩, ?_⟩
      ext x
      · rfl
      · dsimp only [q₀]
        by_cases hx : x = v₁
        · subst hx; simp
        · simp [hx]
  have hbad_nat : ((bipHomCopies k H U W).filter (fun q ↦ q.2 v₁ = q.2 v₂)).card * M ≤
      SubHom.card := by
    have hcW : (Finset.univ : Finset W).card = M := by
      rw [Finset.card_univ, Fintype.card_coe, hW]
    calc
      ((bipHomCopies k H U W).filter (fun q ↦ q.2 v₁ = q.2 v₂)).card * M
          ≤ SubEq.card * M := Nat.mul_le_mul_right M (Finset.card_le_card hBad_sub)
      _ = (SubEq ×ˢ (Finset.univ : Finset W)).card := by rw [Finset.card_product, hcW]
      _ = SubHom.card := hbij
  have hbad_real : (M : ℝ) *
      (((bipHomCopies k H U W).filter (fun q ↦ q.2 v₁ = q.2 v₂)).card : ℝ) ≤
      ((M : ℝ) ^ (2 ^ k)) * cubeHomDensitySub k F₁ hF₁ (bipAdjWeight H U W) := by
    have h1 : (((bipHomCopies k H U W).filter (fun q ↦ q.2 v₁ = q.2 v₂)).card : ℝ) * (M : ℝ) ≤
        (SubHom.card : ℝ) := by exact_mod_cast hbad_nat
    rw [mul_comm, ← card_bipSubHomCopies_eq hk F₁ hF₁ H hU hW hM]
    exact h1
  let p := bipEdgeDensity (bipAdjWeight H U W)
  let sub := cubeHomDensitySub k F₁ hF₁ (bipAdjWeight H U W)
  let hom := cubeHomDensity k (bipAdjWeight H U W)
  let E := (cubeEdges k).card
  have hE_pos : E ≠ 0 := by
    dsimp only [E]
    rw [card_cubeEdges hk]
    positivity
  have hsub_nn : 0 ≤ sub :=
    cubeHomDensitySub_nonneg F₁ hF₁ (fun a b ↦ (bipAdjWeight_bounds H U W a b).1)
  have hhom_nn : 0 ≤ hom :=
    cubeHomDensity_nonneg (fun a b ↦ (bipAdjWeight_bounds H U W a b).1)
  have hsub_pow : sub ^ E ≤ hom ^ F₁.card :=
    cubeHomDensity_subgraph_le hk F₁ hF₁ (bipAdjWeight_bounds H U W)
  have hp_pow : (p ^ k) ^ E ≤ hom ^ k := by
    have hsid : p ^ E ≤ hom := by
      dsimp only [E]
      rw [card_cubeEdges hk]
      exact cubeHomDensity_ge_pow hk (fun a b ↦ (bipAdjWeight_bounds H U W a b).1)
    have hsid_k : (p ^ E) ^ k ≤ hom ^ k :=
      pow_le_pow_left₀ (pow_nonneg hp.le E) hsid k
    rwa [← pow_mul, Nat.mul_comm, pow_mul] at hsid_k
  have hprod_pow : (p ^ k * sub) ^ E ≤ hom ^ E := by
    calc
      (p ^ k * sub) ^ E = (p ^ k) ^ E * sub ^ E := mul_pow (p ^ k) sub E
      _ ≤ hom ^ k * hom ^ F₁.card :=
            mul_le_mul hp_pow hsub_pow (pow_nonneg hsub_nn E) (pow_nonneg hhom_nn k)
      _ = hom ^ (k + F₁.card) := (pow_add hom k F₁.card).symm
      _ = hom ^ E := by rw [hF₁_card]
  have hpk_sub : p ^ k * sub ≤ hom :=
    (pow_le_pow_iff_left₀ (mul_nonneg (pow_nonneg hp.le k) hsub_nn) hhom_nn hE_pos).mp hprod_pow
  calc
    ((M : ℝ) * p ^ k) *
        (((bipHomCopies k H U W).filter (fun q ↦ q.2 v₁ = q.2 v₂)).card : ℝ)
        = p ^ k * ((M : ℝ) *
            (((bipHomCopies k H U W).filter (fun q ↦ q.2 v₁ = q.2 v₂)).card : ℝ)) := by ring
    _ ≤ p ^ k * (((M : ℝ) ^ (2 ^ k)) * sub) :=
          mul_le_mul_of_nonneg_left hbad_real (pow_nonneg hp.le k)
    _ = ((M : ℝ) ^ (2 ^ k)) * (p ^ k * sub) := by ring
    _ ≤ ((M : ℝ) ^ (2 ^ k)) * hom :=
          mul_le_mul_of_nonneg_left hpk_sub (by positivity)

private theorem two_mul_card_ordPairs_le (m : ℕ) :
    2 * ((Finset.univ : Finset (Fin m × Fin m)).filter (fun ij ↦ ij.1 < ij.2)).card ≤ m * m := by
  let S₁ : Finset (Fin m × Fin m) := Finset.univ.filter (fun ij ↦ ij.1 < ij.2)
  let S₂ : Finset (Fin m × Fin m) := Finset.univ.filter (fun ij ↦ ij.2 < ij.1)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]
    intro ij _ h1 h2
    exact lt_asymm h1 h2
  have hcard_eq : S₁.card = S₂.card := by
    refine Finset.card_bij (fun ij _ ↦ (ij.2, ij.1)) ?_ ?_ ?_
    · intro ij hij
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hij).2⟩
    · intro a _ b _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro b hb
      exact ⟨(b.2, b.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩,
        Prod.mk.eta⟩
  have hunion : (S₁ ∪ S₂).card ≤ (Finset.univ : Finset (Fin m × Fin m)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj, ← hcard_eq, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin] at hunion
  change 2 * S₁.card ≤ m * m
  omega

/-- Universal lower bound on injective bipartite copies of `hypercube k` between `U` and `W`
via subgraph norm monotonicity (`cubeHomDensity_subgraph_le`). -/
theorem card_injBipCopies_ge {k M : ℕ} (hk : 1 ≤ k)
    {γ : Type*} [DecidableEq γ] (H : SimpleGraph γ) [DecidableRel H.Adj]
    (U W : Finset γ) (hU : U.card = M) (hW : W.card = M) (hM : 0 < M)
    (hp : 0 < bipEdgeDensity (bipAdjWeight H U W)) :
    ((injBipCopies k H U W).card : ℝ) ≥
      (1 - ((2 ^ k : ℝ) ^ 2) /
          (4 * (M : ℝ) * bipEdgeDensity (bipAdjWeight H U W) ^ k)) *
        ((M : ℝ) ^ (2 ^ k)) *
        cubeHomDensity k (bipAdjWeight H U W) := by
  let m : ℕ := 2 ^ (k - 1)
  have hc0 : Fintype.card {u : Fin k → Bool // u ∈ W₀ k} = Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact (Fintype.card_congr (Equiv.refl _)).trans ((Fintype.card_coe (W₀ k)).trans (card_W₀ hk))
  have hc1 : Fintype.card {v : Fin k → Bool // v ∈ W₁ k} = Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    exact (Fintype.card_congr (Equiv.refl _)).trans ((Fintype.card_coe (W₁ k)).trans (card_W₁ hk))
  let eqU : {u : Fin k → Bool // u ∈ W₀ k} ≃ Fin m := Fintype.equivOfCardEq hc0
  let eqV : {v : Fin k → Bool // v ∈ W₁ k} ≃ Fin m := Fintype.equivOfCardEq hc1
  let ordPairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun ij ↦ ij.1 < ij.2)
  let BadU : Fin m × Fin m → Finset (BipAssignment k U W) := fun ij ↦
    (bipHomCopies k H U W).filter (fun q ↦ q.1 (eqU.symm ij.1) = q.1 (eqU.symm ij.2))
  let BadV : Fin m × Fin m → Finset (BipAssignment k U W) := fun ij ↦
    (bipHomCopies k H U W).filter (fun q ↦ q.2 (eqV.symm ij.1) = q.2 (eqV.symm ij.2))
  have hcov_sub : bipHomCopies k H U W ⊆
      injBipCopies k H U W ∪ ordPairs.biUnion BadU ∪ ordPairs.biUnion BadV := by
    intro q hq
    have hall := (Finset.mem_filter.mp hq).2
    by_cases hinj1 : Function.Injective q.1
    · by_cases hinj2 : Function.Injective q.2
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj1, hinj2, hall⟩))
      · rcases Classical.not_forall.mp hinj2 with ⟨v₁, hv₁⟩
        rcases Classical.not_forall.mp hv₁ with ⟨v₂, hv₂⟩
        rw [Classical.not_imp] at hv₂
        have h_ine : eqV v₁ ≠ eqV v₂ := fun h ↦ hv₂.2 (eqV.injective h)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        rcases lt_or_gt_of_ne h_ine with hlt | hgt
        · refine ⟨(eqV v₁, eqV v₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
          dsimp only [BadV]
          rw [eqV.symm_apply_apply, eqV.symm_apply_apply]
          exact Finset.mem_filter.mpr ⟨hq, hv₂.1⟩
        · refine ⟨(eqV v₂, eqV v₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
          dsimp only [BadV]
          rw [eqV.symm_apply_apply, eqV.symm_apply_apply]
          exact Finset.mem_filter.mpr ⟨hq, hv₂.1.symm⟩
    · rcases Classical.not_forall.mp hinj1 with ⟨u₁, hu₁⟩
      rcases Classical.not_forall.mp hu₁ with ⟨u₂, hu₂⟩
      rw [Classical.not_imp] at hu₂
      have h_ine : eqU u₁ ≠ eqU u₂ := fun h ↦ hu₂.2 (eqU.injective h)
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_))
      rcases lt_or_gt_of_ne h_ine with hlt | hgt
      · refine ⟨(eqU u₁, eqU u₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
        dsimp only [BadU]
        rw [eqU.symm_apply_apply, eqU.symm_apply_apply]
        exact Finset.mem_filter.mpr ⟨hq, hu₂.1⟩
      · refine ⟨(eqU u₂, eqU u₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
        dsimp only [BadU]
        rw [eqU.symm_apply_apply, eqU.symm_apply_apply]
        exact Finset.mem_filter.mpr ⟨hq, hu₂.1.symm⟩
  have hcov_nat : (bipHomCopies k H U W).card ≤
      (injBipCopies k H U W).card +
        (∑ ij ∈ ordPairs, (BadU ij).card) +
        (∑ ij ∈ ordPairs, (BadV ij).card) := by
    calc
      (bipHomCopies k H U W).card
          ≤ (injBipCopies k H U W ∪ ordPairs.biUnion BadU ∪ ordPairs.biUnion BadV).card :=
            Finset.card_le_card hcov_sub
      _ ≤ (injBipCopies k H U W ∪ ordPairs.biUnion BadU).card +
            (ordPairs.biUnion BadV).card := Finset.card_union_le _ _
      _ ≤ (injBipCopies k H U W).card + (ordPairs.biUnion BadU).card +
            (ordPairs.biUnion BadV).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (injBipCopies k H U W).card + (∑ ij ∈ ordPairs, (BadU ij).card) +
            (∑ ij ∈ ordPairs, (BadV ij).card) :=
            Nat.add_le_add (Nat.add_le_add_left (Finset.card_biUnion_le) _)
              (Finset.card_biUnion_le)
  let p := bipEdgeDensity (bipAdjWeight H U W)
  let hom := cubeHomDensity k (bipAdjWeight H U W)
  let N : ℝ := (M : ℝ) ^ (2 ^ k)
  have hcov_real : N * hom ≤
      ((injBipCopies k H U W).card : ℝ) +
        (∑ ij ∈ ordPairs, ((BadU ij).card : ℝ)) +
        (∑ ij ∈ ordPairs, ((BadV ij).card : ℝ)) := by
    have hcast : ((bipHomCopies k H U W).card : ℝ) ≤
        ((injBipCopies k H U W).card : ℝ) +
          (∑ ij ∈ ordPairs, ((BadU ij).card : ℝ)) +
          (∑ ij ∈ ordPairs, ((BadV ij).card : ℝ)) := by exact_mod_cast hcov_nat
    rwa [card_bipHomCopies_eq hk H hU hW hM] at hcast
  have hsumU : ((M : ℝ) * p ^ k) * (∑ ij ∈ ordPairs, ((BadU ij).card : ℝ)) ≤
      (ordPairs.card : ℝ) * (N * hom) := by
    rw [Finset.mul_sum]
    calc
      (∑ ij ∈ ordPairs, ((M : ℝ) * p ^ k) * ((BadU ij).card : ℝ))
          ≤ ∑ _ij ∈ ordPairs, N * hom := by
            refine Finset.sum_le_sum (fun ij hij ↦ ?_)
            have hne : eqU.symm ij.1 ≠ eqU.symm ij.2 :=
              fun h ↦ (ne_of_lt (Finset.mem_filter.mp hij).2) (eqU.symm.injective h)
            exact card_bad_fst_le hk H hU hW hM hp hne
      _ = (ordPairs.card : ℝ) * (N * hom) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsumV : ((M : ℝ) * p ^ k) * (∑ ij ∈ ordPairs, ((BadV ij).card : ℝ)) ≤
      (ordPairs.card : ℝ) * (N * hom) := by
    rw [Finset.mul_sum]
    calc
      (∑ ij ∈ ordPairs, ((M : ℝ) * p ^ k) * ((BadV ij).card : ℝ))
          ≤ ∑ _ij ∈ ordPairs, N * hom := by
            refine Finset.sum_le_sum (fun ij hij ↦ ?_)
            have hne : eqV.symm ij.1 ≠ eqV.symm ij.2 :=
              fun h ↦ (ne_of_lt (Finset.mem_filter.mp hij).2) (eqV.symm.injective h)
            exact card_bad_snd_le hk H hU hW hM hp hne
      _ = (ordPairs.card : ℝ) * (N * hom) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hord_le : 8 * (ordPairs.card : ℝ) ≤ (2 ^ k : ℝ) ^ 2 := by
    have hnat : 8 * ordPairs.card ≤ (2 ^ k) ^ 2 := by
      have h2 := two_mul_card_ordPairs_le m
      have hm_sq : 4 * (m * m) = (2 ^ k) ^ 2 := by
        have hk1 : k = (k - 1) + 1 := by omega
        rw [hk1, pow_succ]
        dsimp only [m]
        ring
      change 8 * ordPairs.card ≤ (2 ^ k) ^ 2
      have h8 : 8 * ordPairs.card ≤ 4 * (m * m) := by
        calc
          8 * ordPairs.card = 4 * (2 * ordPairs.card) := by ring
          _ ≤ 4 * (m * m) := Nat.mul_le_mul_left 4 h2
      omega
    exact_mod_cast hnat
  have hNhom_nn : 0 ≤ N * hom :=
    mul_nonneg (by positivity)
      (cubeHomDensity_nonneg (fun a b ↦ (bipAdjWeight_bounds H U W a b).1))
  let D : ℝ := 4 * (M : ℝ) * p ^ k
  have hD_pos : 0 < D := by
    dsimp only [D]
    positivity
  have hD_bad : D * ((∑ ij ∈ ordPairs, ((BadU ij).card : ℝ)) +
      (∑ ij ∈ ordPairs, ((BadV ij).card : ℝ))) ≤ (2 ^ k : ℝ) ^ 2 * (N * hom) := by
    have h1 : D * ((∑ ij ∈ ordPairs, ((BadU ij).card : ℝ)) +
        (∑ ij ∈ ordPairs, ((BadV ij).card : ℝ))) ≤ (8 * (ordPairs.card : ℝ)) * (N * hom) := by
      dsimp only [D]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hord_le hNhom_nn)
  have hbad_le : (∑ ij ∈ ordPairs, ((BadU ij).card : ℝ)) +
      (∑ ij ∈ ordPairs, ((BadV ij).card : ℝ)) ≤ (((2 ^ k : ℝ) ^ 2) / D) * N * hom := by
    have hmul := mul_le_mul_of_nonneg_left hD_bad (inv_nonneg.mpr hD_pos.le)
    rw [inv_mul_cancel_left₀ hD_pos.ne'] at hmul
    have hrhs : D⁻¹ * ((2 ^ k : ℝ) ^ 2 * (N * hom)) = (((2 ^ k : ℝ) ^ 2) / D) * N * hom := by
      ring
    rwa [hrhs] at hmul
  dsimp only [D, N, hom, p] at hbad_le hcov_real ⊢
  linarith

/-- Existence of a bipartite copy of `hypercube k` inside `U ∪ W` whenever
`(2 ^ k) ^ 2 < 4 * M * p ^ k`. -/
theorem exists_copy_hypercube_of_bipDensity {k M : ℕ} (hk : 1 ≤ k)
    {γ : Type*} [DecidableEq γ] (H : SimpleGraph γ) [DecidableRel H.Adj]
    (U W : Finset γ) (hdisj : Disjoint U W) (hU : U.card = M) (hW : W.card = M)
    (hp : 0 < bipEdgeDensity (bipAdjWeight H U W))
    (hdens : (2 ^ k : ℝ) ^ 2 < 4 * (M : ℝ) * bipEdgeDensity (bipAdjWeight H U W) ^ k) :
    ∃ c : Copy (hypercube k) H,
      (∀ x, c x ∈ U ∪ W) ∧
      (∀ x ∈ W₀ k, c x ∈ U) ∧
      (∀ x ∈ W₁ k, c x ∈ W) := by
  have hM : 0 < M := by
    by_contra hM0
    have hMz : M = 0 := by omega
    subst hMz
    have hpos : (0 : ℝ) < (2 ^ k : ℝ) ^ 2 := by positivity
    norm_num at hdens
    linarith
  rcases Finset.card_pos.mp (hU ▸ hM) with ⟨uU, huU⟩
  rcases Finset.card_pos.mp (hW ▸ hM) with ⟨vW, hvW⟩
  have : Nonempty U := ⟨⟨uU, huU⟩⟩
  have : Nonempty W := ⟨⟨vW, hvW⟩⟩
  have hge := card_injBipCopies_ge hk H U W hU hW hM hp
  let p := bipEdgeDensity (bipAdjWeight H U W)
  have hD_pos : 0 < 4 * (M : ℝ) * p ^ k := by positivity
  have hfac_pos : 0 < 1 - ((2 ^ k : ℝ) ^ 2) / (4 * (M : ℝ) * p ^ k) := by
    have hlt1 : ((2 ^ k : ℝ) ^ 2) / (4 * (M : ℝ) * p ^ k) < 1 :=
      (div_lt_one hD_pos).mpr hdens
    linarith
  have hhom_pos : 0 < cubeHomDensity k (bipAdjWeight H U W) := by
    have hsid := cubeHomDensity_ge_pow hk (fun a b ↦ (bipAdjWeight_bounds H U W a b).1)
    exact lt_of_lt_of_le (pow_pos hp _) hsid
  have hcard_pos_real : 0 < ((injBipCopies k H U W).card : ℝ) := by
    have hrhs_pos : 0 < (1 - ((2 ^ k : ℝ) ^ 2) / (4 * (M : ℝ) * p ^ k)) *
        ((M : ℝ) ^ (2 ^ k)) * cubeHomDensity k (bipAdjWeight H U W) :=
      mul_pos (mul_pos hfac_pos (by positivity)) hhom_pos
    exact lt_of_lt_of_le hrhs_pos hge
  have hcard_pos : 0 < (injBipCopies k H U W).card := Nat.cast_pos.mp hcard_pos_real
  rcases Finset.card_pos.mp hcard_pos with ⟨q, hq⟩
  exact ⟨copyOfInjBip hk hdisj q hq,
    copyOfInjBip_mem_union hk hdisj q hq,
    fun _ hx ↦ copyOfInjBip_mem_U hk hdisj q hq hx,
    fun _ hx ↦ copyOfInjBip_mem_W hk hdisj q hq hx⟩

/-- Greedy vertex-disjoint packing from hereditary subpair existence: if every remaining subpair
`(U', W')` of size `M - j * 2 ^ (k - 1)` (`j < t`) contains a bipartite copy of `hypercube k`,
then `U ∪ W` contains `t` pairwise vertex-disjoint bipartite copies of `hypercube k`. -/
theorem exists_disjoint_copies_of_subpair {k M t : ℕ} (hk : 1 ≤ k)
    {γ : Type*} [DecidableEq γ] (H : SimpleGraph γ)
    (U W : Finset γ) (hdisj : Disjoint U W) (hU : U.card = M) (hW : W.card = M)
    (hstep : ∀ j < t, ∀ U' ⊆ U, ∀ W' ⊆ W,
      U'.card = M - j * 2 ^ (k - 1) → W'.card = M - j * 2 ^ (k - 1) →
      ∃ c : Copy (hypercube k) H,
        (∀ x ∈ W₀ k, c x ∈ U') ∧ (∀ x ∈ W₁ k, c x ∈ W')) :
    ∃ cs : Fin t → Copy (hypercube k) H,
      (∀ i : Fin t, (∀ x, cs i x ∈ U ∪ W) ∧
        (∀ x ∈ W₀ k, cs i x ∈ U) ∧ (∀ x ∈ W₁ k, cs i x ∈ W)) ∧
      (∀ i j : Fin t, i ≠ j → ∀ x y : Fin k → Bool, cs i x ≠ cs j y) := by
  suffices h : ∀ s ≤ t, ∃ cs : Fin s → Copy (hypercube k) H,
      (∀ i : Fin s, (∀ x, cs i x ∈ U ∪ W) ∧
        (∀ x ∈ W₀ k, cs i x ∈ U) ∧ (∀ x ∈ W₁ k, cs i x ∈ W)) ∧
      (∀ i j : Fin s, i ≠ j → ∀ x y : Fin k → Bool, cs i x ≠ cs j y) from h t (le_refl t)
  intro s hs
  induction s with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ s ih =>
    rcases ih (Nat.le_of_succ_le hs) with ⟨cs, hmem, hdisj_cs⟩
    let usedU : Finset γ := Finset.univ.biUnion (fun i : Fin s ↦ (W₀ k).image (cs i))
    let usedW : Finset γ := Finset.univ.biUnion (fun i : Fin s ↦ (W₁ k).image (cs i))
    have husedU_sub : usedU ⊆ U := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨i, _, hz_img⟩
      rcases Finset.mem_image.mp hz_img with ⟨x, hx, rfl⟩
      exact (hmem i).2.1 x hx
    have husedW_sub : usedW ⊆ W := by
      intro z hz
      rcases Finset.mem_biUnion.mp hz with ⟨i, _, hz_img⟩
      rcases Finset.mem_image.mp hz_img with ⟨x, hx, rfl⟩
      exact (hmem i).2.2 x hx
    have husedU_card : usedU.card = s * 2 ^ (k - 1) := by
      have hpd : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
          (fun i : Fin s ↦ (W₀ k).image (cs i)) := by
        intro i _ j _ hij
        change Disjoint ((W₀ k).image (cs i)) ((W₀ k).image (cs j))
        rw [Finset.disjoint_left]
        intro z hzi hzj
        rcases Finset.mem_image.mp hzi with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hzj with ⟨y, _, hEq⟩
        exact hdisj_cs i j hij x y hEq.symm
      rw [Finset.card_biUnion hpd]
      have hterm : ∀ i : Fin s, ((W₀ k).image (cs i)).card = 2 ^ (k - 1) := fun i ↦ by
        have hinj : Function.Injective (cs i : (Fin k → Bool) → γ) := (cs i).injective
        rw [Finset.card_image_of_injective _ hinj, card_W₀ hk]
      simp [hterm]
    have husedW_card : usedW.card = s * 2 ^ (k - 1) := by
      have hpd : (↑(Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint
          (fun i : Fin s ↦ (W₁ k).image (cs i)) := by
        intro i _ j _ hij
        change Disjoint ((W₁ k).image (cs i)) ((W₁ k).image (cs j))
        rw [Finset.disjoint_left]
        intro z hzi hzj
        rcases Finset.mem_image.mp hzi with ⟨x, _, rfl⟩
        rcases Finset.mem_image.mp hzj with ⟨y, _, hEq⟩
        exact hdisj_cs i j hij x y hEq.symm
      rw [Finset.card_biUnion hpd]
      have hterm : ∀ i : Fin s, ((W₁ k).image (cs i)).card = 2 ^ (k - 1) := fun i ↦ by
        have hinj : Function.Injective (cs i : (Fin k → Bool) → γ) := (cs i).injective
        rw [Finset.card_image_of_injective _ hinj, card_W₁ hk]
      simp [hterm]
    have hU'_card : (U \ usedU).card = M - s * 2 ^ (k - 1) := by
      have hadd := Finset.card_sdiff_add_card_eq_card husedU_sub
      rw [hU, husedU_card] at hadd
      omega
    have hW'_card : (W \ usedW).card = M - s * 2 ^ (k - 1) := by
      have hadd := Finset.card_sdiff_add_card_eq_card husedW_sub
      rw [hW, husedW_card] at hadd
      omega
    rcases hstep s (Nat.lt_of_succ_le hs) (U \ usedU) Finset.sdiff_subset
        (W \ usedW) Finset.sdiff_subset hU'_card hW'_card with ⟨c_new, hcU', hcW'⟩
    have hc_mem : (∀ x, c_new x ∈ U ∪ W) ∧
        (∀ x ∈ W₀ k, c_new x ∈ U) ∧ (∀ x ∈ W₁ k, c_new x ∈ W) := by
      have hc0 : ∀ x ∈ W₀ k, c_new x ∈ U := fun x hx ↦ (Finset.mem_sdiff.mp (hcU' x hx)).1
      have hc1 : ∀ x ∈ W₁ k, c_new x ∈ W := fun x hx ↦ (Finset.mem_sdiff.mp (hcW' x hx)).1
      refine ⟨fun x ↦ ?_, hc0, hc1⟩
      by_cases hx : x ∈ W₀ k
      · exact Finset.mem_union_left W (hc0 x hx)
      · exact Finset.mem_union_right U (hc1 x (mem_W₁_iff_not_mem_W₀.mpr hx))
    have hc_fresh : ∀ (i : Fin s) (x y : Fin k → Bool), cs i x ≠ c_new y := by
      intro i x y hEq
      by_cases hx : x ∈ W₀ k <;> by_cases hy : y ∈ W₀ k
      · have h_in : cs i x ∈ usedU :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem (cs i) hx⟩
        have h_out : c_new y ∉ usedU := (Finset.mem_sdiff.mp (hcU' y hy)).2
        exact h_out (hEq ▸ h_in)
      · have hU_x : cs i x ∈ U := (hmem i).2.1 x hx
        have hW_y : cs i x ∈ W := hEq ▸ hc_mem.2.2 y (mem_W₁_iff_not_mem_W₀.mpr hy)
        exact Finset.disjoint_left.mp hdisj hU_x hW_y
      · have hW_x : cs i x ∈ W := (hmem i).2.2 x (mem_W₁_iff_not_mem_W₀.mpr hx)
        have hU_y : cs i x ∈ U := hEq ▸ hc_mem.2.1 y hy
        exact Finset.disjoint_left.mp hdisj hU_y hW_x
      · have hy₁ : y ∈ W₁ k := mem_W₁_iff_not_mem_W₀.mpr hy
        have hx₁ : x ∈ W₁ k := mem_W₁_iff_not_mem_W₀.mpr hx
        have h_in : cs i x ∈ usedW :=
          Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem (cs i) hx₁⟩
        have h_out : c_new y ∉ usedW := (Finset.mem_sdiff.mp (hcW' y hy₁)).2
        exact h_out (hEq ▸ h_in)
    refine ⟨Fin.snoc cs c_new, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · simpa only [Fin.snoc_last] using hc_mem
      · simpa only [Fin.snoc_castSucc] using hmem i₀
    · intro i j
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
      · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · intro hij
          exact False.elim (hij rfl)
        · intro _ x y
          rw [Fin.snoc_last, Fin.snoc_castSucc]
          exact fun hEq ↦ hc_fresh j₀ y x hEq.symm
      · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
        · intro _ x y
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact hc_fresh i₀ x y
        · intro hij' x y
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hdisj_cs i₀ j₀ (fun h ↦ hij' (congrArg Fin.castSucc h)) x y

/-- Greedy vertex-disjoint packing of `t` bipartite copies of `hypercube k` inside `U ∪ W`
directly from global bipartite edge density `p`: when `4 * t * 2 ^ (k - 1) ≤ p * M` and
`(2 ^ k) ^ 2 < 2 * M * (p / 2) ^ k`, at least `t` pairwise vertex-disjoint bipartite copies exist. -/
theorem exists_disjoint_copies_hypercube_of_bipDensity {k M t : ℕ} (hk : 1 ≤ k)
    {γ : Type*} [DecidableEq γ] (H : SimpleGraph γ) [DecidableRel H.Adj]
    (U W : Finset γ) (hdisj : Disjoint U W) (hU : U.card = M) (hW : W.card = M)
    (hp : 0 < bipEdgeDensity (bipAdjWeight H U W))
    (ht : 4 * ((t * 2 ^ (k - 1) : ℕ) : ℝ) ≤ bipEdgeDensity (bipAdjWeight H U W) * (M : ℝ))
    (hdens : (2 ^ k : ℝ) ^ 2 < 2 * (M : ℝ) * (bipEdgeDensity (bipAdjWeight H U W) / 2) ^ k) :
    ∃ cs : Fin t → Copy (hypercube k) H,
      (∀ i : Fin t, (∀ x, cs i x ∈ U ∪ W) ∧
        (∀ x ∈ W₀ k, cs i x ∈ U) ∧ (∀ x ∈ W₁ k, cs i x ∈ W)) ∧
      (∀ i j : Fin t, i ≠ j → ∀ x y : Fin k → Bool, cs i x ≠ cs j y) := by
  let p := bipEdgeDensity (bipAdjWeight H U W)
  have hp_le1 : p ≤ 1 := bipEdgeDensity_bipAdjWeight_le_one H U W
  have htM : t * 2 ^ (k - 1) ≤ M := by
    have h1 : 4 * ((t * 2 ^ (k - 1) : ℕ) : ℝ) ≤ 1 * (M : ℝ) :=
      ht.trans (mul_le_mul_of_nonneg_right hp_le1 (Nat.cast_nonneg M))
    have h2 : ((t * 2 ^ (k - 1) : ℕ) : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast h2
  refine exists_disjoint_copies_of_subpair hk H U W hdisj hU hW ?_
  intro j hj U' hU' W' hW' hU'_card hW'_card
  have hM : 0 < M := by
    by_contra hM0
    have hMz : M = 0 := by omega
    subst hMz
    have hpos : (0 : ℝ) < (2 ^ k : ℝ) ^ 2 := by positivity
    norm_num at hdens
    linarith
  let s : ℕ := j * 2 ^ (k - 1)
  let M' : ℕ := M - s
  have hs_le_t : s ≤ t * 2 ^ (k - 1) := Nat.mul_le_mul_right _ (Nat.le_of_lt hj)
  have h4s_le : 4 * (s : ℝ) ≤ p * (M : ℝ) := by
    have hs_cast : (s : ℝ) ≤ ((t * 2 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast hs_le_t
    linarith
  have hs_le_half : 2 * (s : ℝ) ≤ (M : ℝ) := by
    have hpm : p * (M : ℝ) ≤ 1 * (M : ℝ) :=
      mul_le_mul_of_nonneg_right hp_le1 (Nat.cast_nonneg M)
    linarith
  have hs_le_M : s ≤ M := hs_le_t.trans htM
  have hM'_real : (M' : ℝ) = (M : ℝ) - (s : ℝ) := Nat.cast_sub hs_le_M
  have h2M'_ge : (M : ℝ) ≤ 2 * (M' : ℝ) := by linarith
  have hM'_pos : 0 < M' := by
    have hpos : (0 : ℝ) < 2 * (M' : ℝ) := lt_of_lt_of_le (Nat.cast_pos.mpr hM) h2M'_ge
    have hpos' : (0 : ℝ) < (M' : ℝ) := by linarith
    exact Nat.cast_pos.mp hpos'
  have hsdiffU : (U \ U').card = s := by
    have hadd := Finset.card_sdiff_add_card_eq_card hU'
    rw [hU, hU'_card] at hadd
    omega
  have hsdiffW : (W \ W').card = s := by
    have hadd := Finset.card_sdiff_add_card_eq_card hW'
    rw [hW, hW'_card] at hadd
    omega
  let edgesUW := (U ×ˢ W).filter (fun uv ↦ H.Adj uv.1 uv.2)
  let edgesU'W' := (U' ×ˢ W').filter (fun uv ↦ H.Adj uv.1 uv.2)
  have hedges_cov : edgesUW ⊆ edgesU'W' ∪ ((U \ U') ×ˢ W) ∪ (U ×ˢ (W \ W')) := by
    intro uv huv
    rcases Finset.mem_filter.mp huv with ⟨hprod, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨hu, hv⟩
    by_cases hu' : uv.1 ∈ U'
    · by_cases hv' : uv.2 ∈ W'
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu', hv'⟩, hadj⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨hv, hv'⟩⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, hu'⟩, hv⟩))
  have hedges_nat : edgesUW.card ≤ edgesU'W'.card + s * M + M * s := by
    calc
      edgesUW.card ≤ (edgesU'W' ∪ ((U \ U') ×ˢ W) ∪ (U ×ˢ (W \ W'))).card :=
        Finset.card_le_card hedges_cov
      _ ≤ (edgesU'W' ∪ ((U \ U') ×ˢ W)).card + (U ×ˢ (W \ W')).card :=
        Finset.card_union_le _ _
      _ ≤ edgesU'W'.card + ((U \ U') ×ˢ W).card + (U ×ˢ (W \ W')).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = edgesU'W'.card + s * M + M * s := by
        rw [Finset.card_product, Finset.card_product, hsdiffU, hsdiffW, hU, hW]
  let p' := bipEdgeDensity (bipAdjWeight H U' W')
  have heUW_eq : (edgesUW.card : ℝ) = p * ((M : ℝ) * (M : ℝ)) := by
    dsimp only [p]
    unfold bipEdgeDensity
    rw [sum_bipAdjWeight_eq_card_edges H U W, Fintype.card_coe, Fintype.card_coe, hU, hW]
    have hMM_pos : 0 < (M : ℝ) * (M : ℝ) := by positivity
    exact (div_mul_cancel₀ _ hMM_pos.ne').symm
  have heU'W'_eq : (edgesU'W'.card : ℝ) = p' * ((M' : ℝ) * (M' : ℝ)) := by
    dsimp only [p']
    unfold bipEdgeDensity
    rw [sum_bipAdjWeight_eq_card_edges H U' W', Fintype.card_coe, Fintype.card_coe,
      hU'_card, hW'_card]
    change (edgesU'W'.card : ℝ) = _ / ((M' : ℝ) * (M' : ℝ)) * ((M' : ℝ) * (M' : ℝ))
    have hMM'_pos : 0 < (M' : ℝ) * (M' : ℝ) := by positivity
    exact (div_mul_cancel₀ _ hMM'_pos.ne').symm
  have hedges_real : p * ((M : ℝ) * (M : ℝ)) ≤
      p' * ((M' : ℝ) * (M' : ℝ)) + 2 * (s : ℝ) * (M : ℝ) := by
    have hcast : (edgesUW.card : ℝ) ≤
        (edgesU'W'.card : ℝ) + (s : ℝ) * (M : ℝ) + (M : ℝ) * (s : ℝ) := by
      exact_mod_cast hedges_nat
    rw [heUW_eq, heU'W'_eq] at hcast
    linarith
  have hp'_ge : p / 2 ≤ p' := by
    have h2sM : 2 * (s : ℝ) * (M : ℝ) ≤ (p / 2) * ((M : ℝ) * (M : ℝ)) := by
      have h1 : 2 * (s : ℝ) ≤ (p / 2) * (M : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg M)
      linarith
    have hMM'_le : (M' : ℝ) * (M' : ℝ) ≤ (M : ℝ) * (M : ℝ) :=
      mul_self_le_mul_self (Nat.cast_nonneg M') (by exact_mod_cast Nat.sub_le M s)
    have hhalf_le : (p / 2) * ((M' : ℝ) * (M' : ℝ)) ≤ p' * ((M' : ℝ) * (M' : ℝ)) := by
      have h3 : (p / 2) * ((M' : ℝ) * (M' : ℝ)) ≤ (p / 2) * ((M : ℝ) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hMM'_le (by positivity)
      linarith
    exact le_of_mul_le_mul_right hhalf_le (by positivity)
  have hp'_pos : 0 < p' := lt_of_lt_of_le (by positivity) hp'_ge
  have hdens' : (2 ^ k : ℝ) ^ 2 < 4 * (M' : ℝ) * p' ^ k := by
    have hpow_le : (p / 2) ^ k ≤ p' ^ k :=
      pow_le_pow_left₀ (by positivity) hp'_ge k
    have h4M' : 2 * (M : ℝ) * (p / 2) ^ k ≤ 4 * (M' : ℝ) * p' ^ k := by
      calc
        2 * (M : ℝ) * (p / 2) ^ k ≤ (2 * (2 * (M' : ℝ))) * (p / 2) ^ k := by
          have h := mul_le_mul_of_nonneg_right h2M'_ge (by positivity : 0 ≤ (p / 2) ^ k)
          linarith
        _ = 4 * (M' : ℝ) * (p / 2) ^ k := by ring
        _ ≤ 4 * (M' : ℝ) * p' ^ k :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
    exact lt_of_lt_of_le hdens h4M'
  have hdisj' : Disjoint U' W' := Disjoint.mono hU' hW' hdisj
  rcases exists_copy_hypercube_of_bipDensity hk H U' W' hdisj' hU'_card hW'_card hp'_pos hdens'
      with ⟨c, _, hc0, hc1⟩
  exact ⟨c, hc0, hc1⟩

end Erdos181
