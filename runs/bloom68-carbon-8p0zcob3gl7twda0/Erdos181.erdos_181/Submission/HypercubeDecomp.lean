import FormalConjecturesUtil

/-!
# Structural Decompositions of the Hypercube Graph `Qₙ`

This module establishes the foundational combinatorial decompositions of `SimpleGraph.hypercube n`:
1. Coordinate-flip characterization `flipBit`, exact degree `n`, and bipartition `W₀ n ⊔ W₁ n`
   into independent sets of cardinality `2 ^ (n - 1)` (for `n ≥ 1`).
2. Common-neighbor (codegree) bound: any two distinct vertices of `hypercube n` share at most `2`
   common neighbors.
3. Box-product isomorphism `hypercube (m + k) ≃g hypercube m □ hypercube k`.
4. The `Spread Parity-Twist` quotient homomorphism `spreadHom : hypercube n →g hypercube d`
   (`0 < d ≤ n`), whose fibers are independent sets of exact cardinality `2 ^ (n - d)` respecting
   the `W₀ / W₁` bipartition, with each vertex adjacent to at most `d` fibers.
-/

namespace Erdos181

open SimpleGraph
open scoped Finset

instance hypercube_decidableRel (n : ℕ) : DecidableRel (hypercube n).Adj :=
  fun _ _ ↦ decidable_of_iff _ hypercube_adj.symm

/-- Flip the `i`-th coordinate of a boolean vector `u : Fin n → Bool`. -/
def flipBit {n : ℕ} (i : Fin n) (u : Fin n → Bool) : Fin n → Bool :=
  Function.update u i (!u i)

@[simp]
theorem flipBit_same {n : ℕ} (i : Fin n) (u : Fin n → Bool) :
    flipBit i u i = !u i := by
  simp [flipBit]

theorem flipBit_ne {n : ℕ} {i j : Fin n} (u : Fin n → Bool) (h : j ≠ i) :
    flipBit i u j = u j := by
  simp [flipBit, h]

@[simp]
theorem flipBit_involutive {n : ℕ} (i : Fin n) (u : Fin n → Bool) :
    flipBit i (flipBit i u) = u := by
  ext j
  by_cases h : j = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

theorem flipBit_injective_index {n : ℕ} (u : Fin n → Bool) :
    Function.Injective (fun i : Fin n ↦ flipBit i u) := by
  intro i j hij
  by_contra hne
  have h1 : flipBit i u i = flipBit j u i := congrFun hij i
  rw [flipBit_same, flipBit_ne u hne] at h1
  cases u i <;> simp at h1

theorem diff_flipBit_eq_singleton {n : ℕ} (i : Fin n) (u : Fin n → Bool) :
    ({j : Fin n | u j ≠ flipBit i u j} : Finset (Fin n)) = {i} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hne
    by_contra hji
    exact hne (flipBit_ne u hji).symm
  · rintro rfl
    rw [flipBit_same]
    cases u j <;> decide

/-- Two vertices in `hypercube n` are adjacent iff one is obtained from the other by `flipBit i`. -/
theorem hypercube_adj_iff_exists_flipBit {n : ℕ} {u v : Fin n → Bool} :
    (hypercube n).Adj u v ↔ ∃ i : Fin n, v = flipBit i u := by
  rw [hypercube_adj, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    ext j
    have hmem : j ∈ ({k : Fin n | u k ≠ v k} : Finset (Fin n)) ↔ j = i := by
      rw [hi, Finset.mem_singleton]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    by_cases hji : j = i
    · subst hji
      rw [flipBit_same]
      have hne : u j ≠ v j := hmem.mpr rfl
      cases h1 : u j <;> cases h2 : v j <;> simp_all
    · rw [flipBit_ne u hji]
      by_contra hne
      exact hji (hmem.mp (Ne.symm hne))
  · rintro ⟨i, rfl⟩
    exact ⟨i, diff_flipBit_eq_singleton i u⟩

theorem hypercube_adj_flipBit {n : ℕ} (i : Fin n) (u : Fin n → Bool) :
    (hypercube n).Adj u (flipBit i u) :=
  hypercube_adj_iff_exists_flipBit.mpr ⟨i, rfl⟩

/-- Exact neighbor finset of `u` in `hypercube n`. -/
theorem hypercube_neighborFinset_eq {n : ℕ} (u : Fin n → Bool) :
    (hypercube n).neighborFinset u = Finset.univ.image (fun i : Fin n ↦ flipBit i u) := by
  ext v
  simp only [mem_neighborFinset, hypercube_adj_iff_exists_flipBit, Finset.mem_image,
    Finset.mem_univ, true_and, eq_comm]

/-- Every vertex in `hypercube n` has exact degree `n`. -/
@[simp]
theorem hypercube_degree {n : ℕ} (u : Fin n → Bool) :
    (hypercube n).degree u = n := by
  rw [← card_neighborFinset_eq_degree, hypercube_neighborFinset_eq,
    Finset.card_image_of_injective _ (flipBit_injective_index u), Finset.card_univ, Fintype.card_fin]

/-- Hamming weight (number of `true` coordinates) of a vertex `u : Fin n → Bool`. -/
def hammingWeight {n : ℕ} (u : Fin n → Bool) : ℕ :=
  #{i : Fin n | u i = true}

theorem hammingWeight_flipBit_mod_two {n : ℕ} (i : Fin n) (u : Fin n → Bool) :
    hammingWeight (flipBit i u) % 2 = (hammingWeight u + 1) % 2 := by
  unfold hammingWeight
  by_cases hui : u i = true
  · have hsub : ({j : Fin n | flipBit i u j = true} : Finset (Fin n)) =
        ({j : Fin n | u j = true} : Finset (Fin n)).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp [hui]
      · simp [flipBit_ne u hji, hji]
    have hmem : i ∈ ({j : Fin n | u j = true} : Finset (Fin n)) := by simp [hui]
    have hcard := Finset.card_erase_add_one hmem
    rw [hsub]
    omega
  · have huf : u i = false := Bool.eq_false_iff.mpr hui
    have hins : ({j : Fin n | flipBit i u j = true} : Finset (Fin n)) =
        insert i ({j : Fin n | u j = true} : Finset (Fin n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hji : j = i
      · subst hji; simp [huf]
      · simp [flipBit_ne u hji, hji]
    have hnmem : i ∉ ({j : Fin n | u j = true} : Finset (Fin n)) := by simp [huf]
    rw [hins, Finset.card_insert_of_notMem hnmem]

/-- Even-parity and odd-parity vertex classes of `hypercube n`. -/
def W₀ (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun u ↦ hammingWeight u % 2 = 0)

def W₁ (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun u ↦ hammingWeight u % 2 = 1)

theorem disjoint_W₀_W₁ (n : ℕ) : Disjoint (W₀ n) (W₁ n) := by
  unfold W₀ W₁
  rw [Finset.disjoint_filter]
  intro u _ h0 h1
  omega

theorem union_W₀_W₁ (n : ℕ) : W₀ n ∪ W₁ n = Finset.univ := by
  ext u
  simp only [W₀, W₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  omega

theorem hypercube_adj_parity_ne {n : ℕ} {u v : Fin n → Bool}
    (hadj : (hypercube n).Adj u v) :
    hammingWeight u % 2 ≠ hammingWeight v % 2 := by
  rcases hypercube_adj_iff_exists_flipBit.mp hadj with ⟨i, rfl⟩
  rw [hammingWeight_flipBit_mod_two]
  omega

theorem hypercube_not_adj_of_mem_W₀ {n : ℕ} {u v : Fin n → Bool}
    (hu : u ∈ W₀ n) (hv : v ∈ W₀ n) : ¬ (hypercube n).Adj u v := by
  intro hadj
  simp only [W₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact hypercube_adj_parity_ne hadj (hu.trans hv.symm)

theorem hypercube_not_adj_of_mem_W₁ {n : ℕ} {u v : Fin n → Bool}
    (hu : u ∈ W₁ n) (hv : v ∈ W₁ n) : ¬ (hypercube n).Adj u v := by
  intro hadj
  simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  exact hypercube_adj_parity_ne hadj (hu.trans hv.symm)

theorem card_W₀_eq_card_W₁ {n : ℕ} (hn : 1 ≤ n) :
    (W₀ n).card = (W₁ n).card := by
  let i0 : Fin n := ⟨0, hn⟩
  refine Finset.card_bij (fun u _ ↦ flipBit i0 u) ?_ ?_ ?_
  · intro u hu
    simp only [W₀, W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [hammingWeight_flipBit_mod_two]
    omega
  · intro u₁ _ u₂ _ hEq
    have := congrArg (flipBit i0) hEq
    simpa using this
  · intro v hv
    refine ⟨flipBit i0 v, ?_, flipBit_involutive i0 v⟩
    simp only [W₀, W₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [hammingWeight_flipBit_mod_two]
    omega

theorem card_W₀ {n : ℕ} (hn : 1 ≤ n) : (W₀ n).card = 2 ^ (n - 1) := by
  have huniv : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by simp
  have hunion : (W₀ n ∪ W₁ n).card = 2 ^ n := by
    rw [union_W₀_W₁, huniv]
  rw [Finset.card_union_of_disjoint (disjoint_W₀_W₁ n), ← card_W₀_eq_card_W₁ hn] at hunion
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [pow_succ']
  rw [hpow] at hunion
  omega

theorem card_W₁ {n : ℕ} (hn : 1 ≤ n) : (W₁ n).card = 2 ^ (n - 1) := by
  rw [← card_W₀_eq_card_W₁ hn, card_W₀ hn]

/-- Common-neighbor (codegree) bound: any two distinct vertices `u ≠ v` in `hypercube n`
have at most `2` common neighbors. -/
theorem hypercube_commonNeighbors_le_two {n : ℕ} {u v : Fin n → Bool} (huv : u ≠ v) :
    ((hypercube n).neighborFinset u ∩ (hypercube n).neighborFinset v).card ≤ 2 := by
  classical
  let D : Finset (Fin n) := {i : Fin n | u i ≠ v i}
  by_cases hD : D.card ≤ 2
  · have hsub : (hypercube n).neighborFinset u ∩ (hypercube n).neighborFinset v ⊆
        D.image (fun i ↦ flipBit i u) := by
      intro w hw
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      rcases hypercube_adj_iff_exists_flipBit.mp hw.1 with ⟨i, rfl⟩
      rcases hypercube_adj_iff_exists_flipBit.mp hw.2.symm with ⟨j, hj⟩
      refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hEq
      have hji : j ≠ i := by
        rintro rfl
        rw [flipBit_involutive] at hj
        exact huv hj.symm
      rw [hj, flipBit_ne (flipBit i u) hji.symm, flipBit_same] at hEq
      cases u i <;> simp at hEq
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hD)
  · have hemp : (hypercube n).neighborFinset u ∩ (hypercube n).neighborFinset v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      rcases hypercube_adj_iff_exists_flipBit.mp hw.1 with ⟨i, rfl⟩
      rcases hypercube_adj_iff_exists_flipBit.mp hw.2.symm with ⟨j, hj⟩
      have hsubD : D ⊆ ({i, j} : Finset (Fin n)) := by
        intro k hk
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnij
        push Not at hnij
        rw [hj, flipBit_ne (flipBit i u) hnij.2, flipBit_ne u hnij.1] at hk
        exact hk rfl
      have hle2 : D.card ≤ 2 := (Finset.card_le_card hsubD).trans Finset.card_le_two
      exact hD hle2
    rw [hemp]
    simp

/-- Box product isomorphism `hypercube (m + k) ≃g hypercube m □ hypercube k`. -/
def hypercubeAddIso (m k : ℕ) :
    hypercube (m + k) ≃g hypercube m □ hypercube k where
  toEquiv :=
    { toFun := fun u ↦
        (fun i ↦ u (finSumFinEquiv (Sum.inl i)), fun j ↦ u (finSumFinEquiv (Sum.inr j)))
      invFun := fun p x ↦ Sum.elim p.1 p.2 (finSumFinEquiv.symm x)
      left_inv := fun u ↦ by
        ext x
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
        cases s <;> simp
      right_inv := fun p ↦ by
        ext i <;> simp }
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, boxProd_adj, hypercube_adj]
    let uL : Fin m → Bool := fun i ↦ u (finSumFinEquiv (Sum.inl i))
    let vL : Fin m → Bool := fun i ↦ v (finSumFinEquiv (Sum.inl i))
    let uR : Fin k → Bool := fun j ↦ u (finSumFinEquiv (Sum.inr j))
    let vR : Fin k → Bool := fun j ↦ v (finSumFinEquiv (Sum.inr j))
    change (#{i : Fin m | uL i ≠ vL i} = 1 ∧ uR = vR) ∨
        (#{j : Fin k | uR j ≠ vR j} = 1 ∧ uL = vL) ↔
      #{x : Fin (m + k) | u x ≠ v x} = 1
    have hcard : #{x : Fin (m + k) | u x ≠ v x} =
        #{i : Fin m | uL i ≠ vL i} + #{j : Fin k | uR j ≠ vR j} := by
      have hbij : #{x : Fin (m + k) | u x ≠ v x} =
          #{s : Fin m ⊕ Fin k | u (finSumFinEquiv s) ≠ v (finSumFinEquiv s)} := by
        refine Finset.card_bij (fun x _ ↦ finSumFinEquiv.symm x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          simpa using hx
        · intro x₁ _ x₂ _ hEq
          exact finSumFinEquiv.symm.injective hEq
        · intro s hs
          refine ⟨finSumFinEquiv s, ?_, finSumFinEquiv.symm_apply_apply s⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact hs
      rw [hbij]
      have hsplit : ({s : Fin m ⊕ Fin k | u (finSumFinEquiv s) ≠ v (finSumFinEquiv s)} :
            Finset (Fin m ⊕ Fin k)) =
          ({i : Fin m | uL i ≠ vL i} : Finset (Fin m)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          ({j : Fin k | uR j ≠ vR j} : Finset (Fin k)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext s
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, uL, vL, uR, vR]
        cases s <;> simp
      have hdisj : Disjoint
          (({i : Fin m | uL i ≠ vL i} : Finset (Fin m)).map ⟨Sum.inl, Sum.inl_injective⟩)
          (({j : Fin k | uR j ≠ vR j} : Finset (Fin k)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        rcases Finset.mem_map.mp hs1 with ⟨i, _, rfl⟩
        rcases Finset.mem_map.mp hs2 with ⟨j, _, hEq⟩
        simp at hEq
      rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
    have hL0 : #{i : Fin m | uL i ≠ vL i} = 0 ↔ uL = vL := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp [funext_iff]
    have hR0 : #{j : Fin k | uR j ≠ vR j} = 0 ↔ uR = vR := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp [funext_iff]
    rw [hcard, ← hL0, ← hR0]
    omega

/-- Pull back a `Copy` of `hypercube m □ hypercube k` in `G` to a `Copy` of `hypercube (m + k)`. -/
def copyOfBoxProd {α : Type*} {m k : ℕ} {G : SimpleGraph α}
    (f : Copy (hypercube m □ hypercube k) G) :
    Copy (hypercube (m + k)) G :=
  f.comp (hypercubeAddIso m k).toCopy

/- `Spread Parity-Twist` Quotient Homomorphism (`spreadHom`) -/

/-- Projection of `u : Fin n → Bool` to `Fin d → Bool` (`0 < d`) by taking coordinatewise parity
across residue classes `i.val % d`. -/
def spreadFun {n d : ℕ} (_hd : 0 < d) (u : Fin n → Bool) : Fin d → Bool :=
  fun r ↦ decide ((#{i : Fin n | i.val % d = r.val ∧ u i = true}) % 2 = 1)

theorem spreadFun_flipBit {n d : ℕ} (hd : 0 < d) (i : Fin n) (u : Fin n → Bool) :
    spreadFun hd (flipBit i u) = flipBit ⟨i.val % d, Nat.mod_lt i.val hd⟩ (spreadFun hd u) := by
  ext r
  by_cases hr : r = ⟨i.val % d, Nat.mod_lt i.val hd⟩
  · subst hr
    rw [flipBit_same]
    simp only [spreadFun]
    by_cases hui : u i = true
    · have hsub : ({j : Fin n | j.val % d = i.val % d ∧ flipBit i u j = true} : Finset (Fin n)) =
          ({j : Fin n | j.val % d = i.val % d ∧ u j = true} : Finset (Fin n)).erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp [hui]
        · simp [flipBit_ne u hji, hji]
      have hmem : i ∈ ({j : Fin n | j.val % d = i.val % d ∧ u j = true} : Finset (Fin n)) := by
        simp [hui]
      have hcard := Finset.card_erase_add_one hmem
      rw [hsub]
      by_cases hmod : (#{j : Fin n | j.val % d = i.val % d ∧ u j = true}) % 2 = 1
      · have hmod0 : (#(Finset.erase {j : Fin n | j.val % d = i.val % d ∧ u j = true} i)) % 2 ≠ 1 := by
          omega
        simp [hmod, hmod0]
      · have hmod1 : (#(Finset.erase {j : Fin n | j.val % d = i.val % d ∧ u j = true} i)) % 2 = 1 := by
          omega
        simp [hmod, hmod1]
    · have huf : u i = false := Bool.eq_false_iff.mpr hui
      have hins : ({j : Fin n | j.val % d = i.val % d ∧ flipBit i u j = true} : Finset (Fin n)) =
          insert i ({j : Fin n | j.val % d = i.val % d ∧ u j = true} : Finset (Fin n)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hji : j = i
        · subst hji; simp [huf]
        · simp [flipBit_ne u hji, hji]
      have hnmem : i ∉ ({j : Fin n | j.val % d = i.val % d ∧ u j = true} : Finset (Fin n)) := by
        simp [huf]
      rw [hins, Finset.card_insert_of_notMem hnmem]
      by_cases hmod : (#{j : Fin n | j.val % d = i.val % d ∧ u j = true}) % 2 = 1
      · have hmod0 : (#{j : Fin n | j.val % d = i.val % d ∧ u j = true} + 1) % 2 ≠ 1 := by omega
        simp [hmod, hmod0]
      · have hmod1 : (#{j : Fin n | j.val % d = i.val % d ∧ u j = true} + 1) % 2 = 1 := by omega
        simp [hmod, hmod1]
  · rw [flipBit_ne _ hr]
    simp only [spreadFun]
    have hset : ({j : Fin n | j.val % d = r.val ∧ flipBit i u j = true} : Finset (Fin n)) =
        ({j : Fin n | j.val % d = r.val ∧ u j = true} : Finset (Fin n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hji : j = i
      · subst hji
        have hmodne : j.val % d ≠ r.val := by
          intro hEq
          apply hr
          ext
          exact hEq.symm
        simp [hmodne]
      · simp [flipBit_ne u hji]
    rw [hset]

/-- The `Spread Parity-Twist` graph homomorphism `hypercube n →g hypercube d` (`0 < d`). -/
def spreadHom {n d : ℕ} (hd : 0 < d) : hypercube n →g hypercube d where
  toFun := spreadFun hd
  map_rel' := by
    intro u v hadj
    rcases hypercube_adj_iff_exists_flipBit.mp hadj with ⟨i, rfl⟩
    rw [spreadFun_flipBit]
    exact hypercube_adj_flipBit ⟨i.val % d, Nat.mod_lt i.val hd⟩ (spreadFun hd u)

@[simp]
theorem spreadHom_apply {n d : ℕ} (hd : 0 < d) (u : Fin n → Bool) :
    spreadHom hd u = spreadFun hd u := rfl

/-- Every fiber of `spreadHom` is an independent set in `hypercube n`. -/
theorem spreadHom_fiber_independent {n d : ℕ} (hd : 0 < d) {u v : Fin n → Bool}
    (hEq : spreadHom hd u = spreadHom hd v) :
    ¬ (hypercube n).Adj u v := by
  intro hadj
  have hadj' : (hypercube d).Adj (spreadHom hd u) (spreadHom hd v) :=
    (spreadHom hd).map_rel hadj
  exact (hypercube d).ne_of_adj hadj' hEq

/-- `spreadHom` preserves Hamming parity (`W₀` and `W₁`). -/
theorem spreadHom_parity {n d : ℕ} (hd : 0 < d) (u : Fin n → Bool) :
    hammingWeight (spreadHom hd u) % 2 = hammingWeight u % 2 := by
  generalize hw : hammingWeight u = w
  induction w generalizing u with
  | zero =>
    have hu : u = (fun _ : Fin n ↦ false) := by
      ext i
      by_contra hne
      have htrue : u i = true := Bool.eq_true_of_not_eq_false hne
      have hpos : 0 < hammingWeight u := Finset.card_pos.mpr ⟨i, by simp [htrue]⟩
      omega
    subst hu
    have hs : spreadHom hd (fun _ : Fin n ↦ false) = (fun _ : Fin d ↦ false) := by
      ext r
      simp [spreadFun]
    rw [hs]
    simp [hammingWeight]
  | succ k ih =>
    have hpos : 0 < hammingWeight u := by omega
    rcases Finset.card_pos.mp hpos with ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    let u' := flipBit i u
    have hwu' : hammingWeight u' = k := by
      unfold u' hammingWeight
      have hsub : ({j : Fin n | flipBit i u j = true} : Finset (Fin n)) =
          ({j : Fin n | u j = true} : Finset (Fin n)).erase i := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hji : j = i
        · subst hji; simp [hi]
        · simp [flipBit_ne u hji, hji]
      have hmem : i ∈ ({j : Fin n | u j = true} : Finset (Fin n)) := by simp [hi]
      have hcard := Finset.card_erase_add_one hmem
      rw [hsub]
      unfold hammingWeight at hw
      omega
    have hu_eq : u = flipBit i u' := (flipBit_involutive i u).symm
    have hsp : spreadHom hd u = flipBit ⟨i.val % d, Nat.mod_lt i.val hd⟩ (spreadHom hd u') := by
      rw [spreadHom_apply, spreadHom_apply, hu_eq, spreadFun_flipBit]
    have hih := ih u' hwu'
    rw [hsp, hammingWeight_flipBit_mod_two]
    omega

/-- Explicit bijection between `Fin (n - d) → Bool` and any fiber `{u // spreadHom hd u = z}`
when `0 < d ≤ n`, proving every fiber of `spreadHom` has exact cardinality `2 ^ (n - d)`. -/
def spreadFiberEquiv {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (z : Fin d → Bool) :
    (Fin (n - d) → Bool) ≃ {u : Fin n → Bool // spreadHom hd u = z} where
  toFun tail :=
    let base : Fin n → Bool := fun i ↦
      if h : d ≤ i.val then tail ⟨i.val - d, by omega⟩ else false
    let corr : Fin n → Bool := fun i ↦
      if h : i.val < d then xor (z ⟨i.val, h⟩) (spreadFun hd base ⟨i.val, h⟩) else tail ⟨i.val - d, by omega⟩
    ⟨corr, by
      ext r
      rw [spreadHom_apply]
      let i_r : Fin n := ⟨r.val, lt_of_lt_of_le r.isLt hdn⟩
      have htail_eq : ∀ j : Fin n, j.val % d = r.val → j ≠ i_r → corr j = base j := by
        intro j hjmod hjne
        have hnotlt : ¬ j.val < d := by
          intro hjlt
          apply hjne
          ext
          have := Nat.mod_eq_of_lt hjlt
          change j.val = r.val
          omega
        have hge : d ≤ j.val := Nat.le_of_not_lt hnotlt
        simp [corr, base, hnotlt, hge]
      have hir_base : base i_r = false := by
        have hnotge : ¬ d ≤ i_r.val := Nat.not_le_of_lt r.isLt
        simp [base, i_r, hnotge]
      have hir_corr : corr i_r = xor (z r) (spreadFun hd base r) := by
        simp [corr, i_r, r.isLt]
      by_cases hc : corr i_r = false
      · have hset : ({j : Fin n | j.val % d = r.val ∧ corr j = true} : Finset (Fin n)) =
            ({j : Fin n | j.val % d = r.val ∧ base j = true} : Finset (Fin n)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hji : j = i_r
          · subst hji; simp [hc, hir_base]
          · constructor
            · intro h; exact ⟨h.1, (htail_eq j h.1 hji).symm.trans h.2⟩
            · intro h; exact ⟨h.1, (htail_eq j h.1 hji).trans h.2⟩
        have hsp_eq : spreadFun hd corr r = spreadFun hd base r := by
          simp only [spreadFun, hset]
        rw [hsp_eq]
        rw [hir_corr] at hc
        cases h1 : z r <;> cases h2 : spreadFun hd base r <;> simp_all
      · have hct : corr i_r = true := Bool.eq_true_of_not_eq_false hc
        have hins : ({j : Fin n | j.val % d = r.val ∧ corr j = true} : Finset (Fin n)) =
            insert i_r ({j : Fin n | j.val % d = r.val ∧ base j = true} : Finset (Fin n)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hji : j = i_r
          · subst hji
            have hir_mod : i_r.val % d = r.val := Nat.mod_eq_of_lt r.isLt
            simp [hct, hir_mod]
          · simp only [hji, false_or]
            constructor
            · intro h; exact ⟨h.1, (htail_eq j h.1 hji).symm.trans h.2⟩
            · intro h; exact ⟨h.1, (htail_eq j h.1 hji).trans h.2⟩
        have hnmem : i_r ∉ ({j : Fin n | j.val % d = r.val ∧ base j = true} : Finset (Fin n)) := by
          simp [hir_base]
        have hsp_neg : spreadFun hd corr r = !(spreadFun hd base r) := by
          simp only [spreadFun, hins, Finset.card_insert_of_notMem hnmem]
          by_cases hmod : (#{j : Fin n | j.val % d = r.val ∧ base j = true}) % 2 = 1
          · have hmod0 : (#{j : Fin n | j.val % d = r.val ∧ base j = true} + 1) % 2 ≠ 1 := by omega
            simp [hmod, hmod0]
          · have hmod1 : (#{j : Fin n | j.val % d = r.val ∧ base j = true} + 1) % 2 = 1 := by omega
            simp [hmod, hmod1]
        rw [hsp_neg]
        rw [hir_corr] at hct
        cases h1 : z r <;> cases h2 : spreadFun hd base r <;> simp_all⟩
  invFun u := fun k ↦ u.1 ⟨d + k.val, by omega⟩
  left_inv tail := by
    ext k
    have hnotlt : ¬ d + k.val < d := by omega
    simp [hnotlt]
  right_inv := by
    rintro ⟨u, hu⟩
    apply Subtype.ext
    funext i
    dsimp only
    by_cases hilt : i.val < d
    · simp only [hilt, dite_true]
      let r : Fin d := ⟨i.val, hilt⟩
      let tail : Fin (n - d) → Bool := fun k ↦ u ⟨d + k.val, by omega⟩
      let base : Fin n → Bool := fun j ↦
        if h : d ≤ j.val then tail ⟨j.val - d, by omega⟩ else false
      change xor (z r) (spreadFun hd base r) = u i
      have hzr : z r = spreadFun hd u r := by
        have := congrFun hu.symm r
        simpa using this
      rw [hzr]
      have htail_u : ∀ j : Fin n, j.val % d = r.val → j ≠ i → u j = base j := by
        intro j hjmod hjne
        have hnotlt : ¬ j.val < d := by
          intro hjlt
          apply hjne
          ext
          have h1 := Nat.mod_eq_of_lt hjlt
          have h2 : r.val = i.val := rfl
          omega
        have hge : d ≤ j.val := Nat.le_of_not_lt hnotlt
        have hidx : (⟨d + (j.val - d), by omega⟩ : Fin n) = j := by
          ext; dsimp; omega
        simp only [base, tail, hge, dite_true, hidx]
      have hibase : base i = false := by
        have hnotge : ¬ d ≤ i.val := Nat.not_le_of_lt hilt
        simp [base, hnotge]
      by_cases hui : u i = false
      · have hset : ({j : Fin n | j.val % d = r.val ∧ u j = true} : Finset (Fin n)) =
            ({j : Fin n | j.val % d = r.val ∧ base j = true} : Finset (Fin n)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hji : j = i
          · subst hji; simp [hui, hibase]
          · constructor
            · intro h; exact ⟨h.1, (htail_u j h.1 hji).symm.trans h.2⟩
            · intro h; exact ⟨h.1, (htail_u j h.1 hji).trans h.2⟩
        have hsp_eq : spreadFun hd u r = spreadFun hd base r := by
          simp only [spreadFun, hset]
        rw [hsp_eq, hui]
        simp
      · have hut : u i = true := Bool.eq_true_of_not_eq_false hui
        have hins : ({j : Fin n | j.val % d = r.val ∧ u j = true} : Finset (Fin n)) =
            insert i ({j : Fin n | j.val % d = r.val ∧ base j = true} : Finset (Fin n)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hji : j = i
          · subst hji
            have hjmod : j.val % d = r.val := Nat.mod_eq_of_lt hilt
            simp [hut, hjmod]
          · simp only [hji, false_or]
            constructor
            · intro h; exact ⟨h.1, (htail_u j h.1 hji).symm.trans h.2⟩
            · intro h; exact ⟨h.1, (htail_u j h.1 hji).trans h.2⟩
        have hnmem : i ∉ ({j : Fin n | j.val % d = r.val ∧ base j = true} : Finset (Fin n)) := by
          simp [hibase]
        have hsp_neg : spreadFun hd u r = !(spreadFun hd base r) := by
          simp only [spreadFun, hins, Finset.card_insert_of_notMem hnmem]
          by_cases hmod : (#{j : Fin n | j.val % d = r.val ∧ base j = true}) % 2 = 1
          · have hmod0 : (#{j : Fin n | j.val % d = r.val ∧ base j = true} + 1) % 2 ≠ 1 := by omega
            simp [hmod, hmod0]
          · have hmod1 : (#{j : Fin n | j.val % d = r.val ∧ base j = true} + 1) % 2 = 1 := by omega
            simp [hmod, hmod1]
        rw [hsp_neg, hut]
        cases spreadFun hd base r <;> simp
    · have hidx : (⟨d + (i.val - d), by omega⟩ : Fin n) = i := by
        ext; dsimp; omega
      simp [hilt, hidx]

theorem card_spreadFiber {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) (z : Fin d → Bool) :
    (#{u : Fin n → Bool | spreadHom hd u = z}) = 2 ^ (n - d) := by
  have hcard : Fintype.card {u : Fin n → Bool // spreadHom hd u = z} = 2 ^ (n - d) := by
    rw [← Fintype.card_congr (spreadFiberEquiv hd hdn z)]
    simp
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun x ↦ Finset.mem_filter_univ x))).trans
    hcard

end Erdos181
