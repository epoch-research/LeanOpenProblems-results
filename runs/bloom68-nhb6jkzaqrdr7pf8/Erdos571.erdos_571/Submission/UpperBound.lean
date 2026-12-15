import Submission.UpperBoundReductions

/-!
# Upper Bound for 1-Subdivisions of Base Caterpillars

This file proves:
1. The Heavy Biclique Embedding Lemma (`hasColorCopy_of_heavy_biclique`): in any 2-colored
   bipartite graph `(G, c)` on `Fin m`, two disjoint `C_*`-sets in `c⁻¹(false)` whose pairs all
   have at least `M_*` common neighbors yield a color-preserving copy of
   `((baseTree a₀ k ha₀ hk).subdivide).blowup t`.
2. Pure `ℕ` Turán (`sq_card_le_mul_non_clique_pairs`) and Kővári–Sós–Turán bounds showing that
   both Type A (`c = false` endpoints) and Type B (`c = true` endpoints) heavy 2-paths have count
   `o(m * δ²)`.
-/

open SimpleGraph Finset

namespace Erdos571

namespace BaseTreeUpperBound

open EdgeIndexedBase

/-- Explicit embedding of `Fin (k + 1) ⊕ (Fin t × Fin a₀)` into `Fin ((k + 1) + t * a₀)`. -/
def origIdx (a₀ k t : ℕ) :
    Fin (k + 1) ⊕ (Fin t × Fin a₀) ↪ Fin ((k + 1) + t * a₀) where
  toFun
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr lq => ⟨(k + 1) + (finProdFinEquiv lq).val, by
        have := (finProdFinEquiv lq).isLt
        omega⟩
  inj' := by
    intro x y h
    rcases x with i | lq₁ <;> rcases y with j | lq₂
    · have hval : i.val = j.val := by simpa using congrArg Fin.val h
      exact congrArg Sum.inl (Fin.ext hval)
    · have hval : i.val = (k + 1) + (finProdFinEquiv lq₂).val := congrArg Fin.val h
      have := i.isLt
      omega
    · have hval : (k + 1) + (finProdFinEquiv lq₁).val = j.val := congrArg Fin.val h
      have := j.isLt
      omega
    · have hval : (k + 1) + (finProdFinEquiv lq₁).val =
          (k + 1) + (finProdFinEquiv lq₂).val := congrArg Fin.val h
      have heq : (finProdFinEquiv lq₁).val = (finProdFinEquiv lq₂).val := by omega
      exact congrArg Sum.inr (finProdFinEquiv.injective (Fin.ext heq))

/-- Parity of a spine vertex `q : Fin a₀`. -/
def spineParity {a₀ : ℕ} (q : Fin a₀) : Bool :=
  decide (q.val % 2 = 1)

/-- Spine attachment vertex of root `i : Fin (k + 1)` in `baseTree a₀ k`. -/
def rootAttach {a₀ k : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k) (i : Fin (k + 1)) : Fin a₀ :=
  if h : i.val < k then leafEnd ha₀ hk ⟨i.val, h⟩ else ⟨a₀ - 1, by omega⟩

/-- Parity of a root or spine copy in `(baseTree a₀ k).blowup t`. -/
def baseParity {a₀ k t : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k) :
    Fin (k + 1) ⊕ (Fin t × Fin a₀) → Bool
  | Sum.inl i => !(spineParity (rootAttach ha₀ hk i))
  | Sum.inr lq => spineParity lq.2

/-- First original endpoint of base edge `e` in copy `l : Fin t`. -/
def baseEnd₁ {a₀ k t : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k) (l : Fin t) (e : Fin (a₀ + k)) :
    Fin (k + 1) ⊕ (Fin t × Fin a₀) :=
  match (baseTree a₀ k ha₀ hk).ep₁ e with
  | Sum.inl i => Sum.inl i
  | Sum.inr q => Sum.inr (l, q)

/-- Second original endpoint of base edge `e` in copy `l : Fin t`. -/
def baseEnd₂ {a₀ k t : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k) (l : Fin t) (e : Fin (a₀ + k)) :
    Fin (k + 1) ⊕ (Fin t × Fin a₀) :=
  Sum.inr (l, (baseTree a₀ k ha₀ hk).ep₂ e)

lemma baseParity_baseEnd₁ {a₀ k t : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k)
    (l : Fin t) (e : Fin (a₀ + k)) :
    baseParity ha₀ hk (baseEnd₁ ha₀ hk l e) =
      !(baseParity ha₀ hk (baseEnd₂ ha₀ hk l e)) := by
  dsimp [baseEnd₁, baseEnd₂, baseTree]
  by_cases h : e.val < a₀
  · by_cases h1 : e.val + 1 < a₀
    · simp only [dif_pos h, dif_pos h1, baseParity, spineParity]
      rcases Nat.mod_two_eq_zero_or_one e.val with hmod | hmod
      · have hmod1 : (e.val + 1) % 2 = 1 := by omega
        simp [hmod, hmod1]
      · have hmod1 : (e.val + 1) % 2 = 0 := by omega
        simp [hmod, hmod1]
    · have he_eq : e.val = a₀ - 1 := by omega
      simp only [dif_pos h, dif_neg h1, baseParity, rootAttach, lt_irrefl, dite_false]
      congr 2
      exact Fin.ext he_eq.symm
  · simp only [dif_neg h, baseParity, rootAttach]
    have hlt : e.val - a₀ < k := by omega
    rw [dif_pos hlt]

/-- Greedy selection of distinct common neighbors for `n` pairs `(u_idx, v_idx)` when each pair
has at least `M` common neighbors (`n ≤ M`). -/
lemma exists_disjoint_common_neighbors {m M : ℕ}
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (uPair vPair : Fin M → Fin m)
    (hheavy : ∀ idx : Fin M, M ≤ #(G.neighborFinset (uPair idx) ∩ G.neighborFinset (vPair idx))) :
    ∀ n : ℕ, (hn : n ≤ M) →
      ∃ f : Fin n ↪ Fin m,
        ∀ idx : Fin n,
          G.Adj (uPair ⟨idx.val, lt_of_lt_of_le idx.isLt hn⟩) (f idx) ∧
          G.Adj (vPair ⟨idx.val, lt_of_lt_of_le idx.isLt hn⟩) (f idx) := by
  intro n hn
  induction n with
  | zero =>
    refine ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  | succ n ih =>
    rcases ih (by omega) with ⟨f, hf⟩
    let idx_n : Fin M := ⟨n, hn⟩
    let CN := G.neighborFinset (uPair idx_n) ∩ G.neighborFinset (vPair idx_n)
    let used : Finset (Fin m) := univ.map f
    have hcard_used : #used = n := by simp [used]
    have hcard_CN : n < #CN := by
      have hM : M ≤ #CN := hheavy idx_n
      omega
    have hnot_sub : ¬ CN ⊆ used := by
      intro hsub
      have := card_le_card hsub
      omega
    rcases not_subset.mp hnot_sub with ⟨w, hw_CN, hw_not_used⟩
    have hw_u : G.Adj (uPair idx_n) w :=
      (G.mem_neighborFinset _ _).mp (mem_inter.mp hw_CN).1
    have hw_v : G.Adj (vPair idx_n) w :=
      (G.mem_neighborFinset _ _).mp (mem_inter.mp hw_CN).2
    have hw_ne : ∀ i : Fin n, f i ≠ w := by
      intro i heq
      apply hw_not_used
      rw [ ← heq ]
      exact mem_map.mpr ⟨i, mem_univ i, rfl⟩
    let f' : Fin (n + 1) → Fin m := fun i =>
      if h : i.val < n then f ⟨i.val, h⟩ else w
    have hf'_inj : Function.Injective f' := by
      intro i j hij
      dsimp [f'] at hij
      by_cases hi : i.val < n <;> by_cases hj : j.val < n
      · rw [dif_pos hi, dif_pos hj] at hij
        have heq := f.injective hij
        have hval : i.val = j.val := by simpa using congrArg Fin.val heq
        exact Fin.ext hval
      · rw [dif_pos hi, dif_neg hj] at hij
        exact False.elim (hw_ne ⟨i.val, hi⟩ hij)
      · rw [dif_neg hi, dif_pos hj] at hij
        exact False.elim (hw_ne ⟨j.val, hj⟩ hij.symm)
      · have := i.isLt
        have := j.isLt
        exact Fin.ext (by omega)
    refine ⟨⟨f', hf'_inj⟩, fun i => ?_⟩
    dsimp [f']
    by_cases hi : i.val < n
    · rw [dif_pos hi]
      exact hf ⟨i.val, hi⟩
    · rw [dif_neg hi]
      have := i.isLt
      have hi_eq : (⟨i.val, lt_of_lt_of_le i.isLt hn⟩ : Fin M) = idx_n :=
        Fin.ext (by dsimp [idx_n]; omega)
      rw [hi_eq]
      exact ⟨hw_u, hw_v⟩

/-- Heavy Biclique Embedding Lemma: if `(G, c)` contains two disjoint sets of size
`Cstar = (k + 1) + t * a₀` in `c⁻¹(false)` between which every pair has at least
`Mstar = t * (a₀ + k)` common neighbors, then `(G, c)` contains a color-preserving copy of
`((baseTree a₀ k ha₀ hk).subdivide).blowup t`. -/
theorem hasColorCopy_of_heavy_biclique {a₀ k t m : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k)
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {c : Fin m → Bool}
    (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    (α β : Fin ((k + 1) + t * a₀) ↪ Fin m)
    (hdisj : ∀ i j, α i ≠ β j)
    (hα_col : ∀ i, c (α i) = false)
    (hβ_col : ∀ j, c (β j) = false)
    (hheavy : ∀ i j, t * (a₀ + k) ≤ #(G.neighborFinset (α i) ∩ G.neighborFinset (β j))) :
    ((baseTree a₀ k ha₀ hk).subdivide).HasColorCopy t G c := by
  let B := baseTree a₀ k ha₀ hk
  let b₀ := a₀ + k
  let Cstar := (k + 1) + t * a₀
  let Mstar := t * b₀
  -- Map original vertices (roots and spine copies) to `α` (parity false) or `β` (parity true)
  let φ₀ : Fin (k + 1) ⊕ (Fin t × Fin a₀) → Fin m := fun z =>
    if baseParity ha₀ hk z then β (origIdx a₀ k t z) else α (origIdx a₀ k t z)
  have hφ₀_inj : Function.Injective φ₀ := by
    intro z₁ z₂ hz
    dsimp [φ₀] at hz
    by_cases h₁ : baseParity ha₀ hk z₁ = true <;> by_cases h₂ : baseParity ha₀ hk z₂ = true
    · rw [if_pos h₁, if_pos h₂] at hz
      exact (origIdx a₀ k t).injective (β.injective hz)
    · rw [if_pos h₁, if_neg h₂] at hz
      exact False.elim (hdisj _ _ hz.symm)
    · rw [if_neg h₁, if_pos h₂] at hz
      exact False.elim (hdisj _ _ hz)
    · rw [if_neg h₁, if_neg h₂] at hz
      exact (origIdx a₀ k t).injective (α.injective hz)
  have hφ₀_col : ∀ z, c (φ₀ z) = false := by
    intro z
    dsimp [φ₀]
    split_ifs
    · exact hβ_col _
    · exact hα_col _
  -- Endpoints of each base edge `(l, e)` in `Fin m`
  let uPair : Fin Mstar → Fin m := fun idx =>
    let le := finProdFinEquiv.symm idx
    φ₀ (baseEnd₁ ha₀ hk le.1 le.2)
  let vPair : Fin Mstar → Fin m := fun idx =>
    let le := finProdFinEquiv.symm idx
    φ₀ (baseEnd₂ ha₀ hk le.1 le.2)
  have hpair_heavy : ∀ idx : Fin Mstar,
      Mstar ≤ #(G.neighborFinset (uPair idx) ∩ G.neighborFinset (vPair idx)) := by
    intro idx
    let le := finProdFinEquiv.symm idx
    change Mstar ≤ #(G.neighborFinset (φ₀ (baseEnd₁ ha₀ hk le.1 le.2)) ∩
      G.neighborFinset (φ₀ (baseEnd₂ ha₀ hk le.1 le.2)))
    have hpar := baseParity_baseEnd₁ ha₀ hk le.1 le.2
    by_cases h₂ : baseParity ha₀ hk (baseEnd₂ ha₀ hk le.1 le.2) = true
    · have h₁ : baseParity ha₀ hk (baseEnd₁ ha₀ hk le.1 le.2) = false := by simp [hpar, h₂]
      have hφ₁_eq : φ₀ (baseEnd₁ ha₀ hk le.1 le.2) =
          α (origIdx a₀ k t (baseEnd₁ ha₀ hk le.1 le.2)) := by
        dsimp [φ₀]; rw [if_neg (by simp [h₁])]
      have hφ₂_eq : φ₀ (baseEnd₂ ha₀ hk le.1 le.2) =
          β (origIdx a₀ k t (baseEnd₂ ha₀ hk le.1 le.2)) := by
        dsimp [φ₀]; rw [if_pos h₂]
      rw [hφ₁_eq, hφ₂_eq]
      exact hheavy _ _
    · have h₁ : baseParity ha₀ hk (baseEnd₁ ha₀ hk le.1 le.2) = true := by
        cases h₂_val : baseParity ha₀ hk (baseEnd₂ ha₀ hk le.1 le.2)
        · simp [hpar, h₂_val]
        · exact False.elim (h₂ h₂_val)
      have hφ₁_eq : φ₀ (baseEnd₁ ha₀ hk le.1 le.2) =
          β (origIdx a₀ k t (baseEnd₁ ha₀ hk le.1 le.2)) := by
        dsimp [φ₀]; rw [if_pos h₁]
      have hφ₂_eq : φ₀ (baseEnd₂ ha₀ hk le.1 le.2) =
          α (origIdx a₀ k t (baseEnd₂ ha₀ hk le.1 le.2)) := by
        dsimp [φ₀]; rw [if_neg h₂]
      rw [hφ₁_eq, hφ₂_eq, inter_comm]
      exact hheavy _ _
  rcases exists_disjoint_common_neighbors G uPair vPair hpair_heavy Mstar (le_refl Mstar) with
    ⟨φ₁, hφ₁⟩
  have hφ₁_col : ∀ idx : Fin Mstar, c (φ₁ idx) = true := by
    intro idx
    have hadj := (hφ₁ idx).1
    have hu_col : c (uPair idx) = false := hφ₀_col _
    have hne := hvalid (uPair idx) (φ₁ idx) hadj
    cases h : c (φ₁ idx) <;> simp_all
  -- Combine `φ₀` and `φ₁` into an embedding of `(B.subdivide).blowup t`
  let φFun : Fin (k + 1) ⊕ (Fin t × Fin (a₀ + b₀)) → Fin m := fun x =>
    match x with
    | Sum.inl i => φ₀ (Sum.inl i)
    | Sum.inr (l, w) =>
      if h : w.val < a₀ then
        φ₀ (Sum.inr (l, ⟨w.val, h⟩))
      else
        φ₁ (finProdFinEquiv (l, ⟨w.val - a₀, by omega⟩))
  have hφFun_col : ∀ x, c (φFun x) =
      (match x with
      | Sum.inl _ => false
      | Sum.inr (_, w) => decide (a₀ ≤ w.val)) := by
    intro x
    rcases x with i | ⟨l, w⟩
    · exact hφ₀_col (Sum.inl i)
    · dsimp [φFun]
      by_cases h : w.val < a₀
      · rw [dif_pos h, hφ₀_col]
        simp [Nat.not_le_of_lt h]
      · rw [dif_neg h, hφ₁_col]
        simp [Nat.le_of_not_lt h]
  have hφFun_inj : Function.Injective φFun := by
    intro x₁ x₂ hx
    have hcol : c (φFun x₁) = c (φFun x₂) := congrArg c hx
    rw [hφFun_col x₁, hφFun_col x₂] at hcol
    rcases x₁ with i₁ | ⟨l₁, w₁⟩ <;> rcases x₂ with i₂ | ⟨l₂, w₂⟩
    · exact congrArg Sum.inl (Sum.inl.inj (hφ₀_inj hx))
    · dsimp at hcol
      by_cases h₂ : w₂.val < a₀
      · dsimp [φFun] at hx
        rw [dif_pos h₂] at hx
        exact False.elim (Sum.inl_ne_inr (hφ₀_inj hx))
      · simp [Nat.le_of_not_lt h₂] at hcol
    · dsimp at hcol
      by_cases h₁ : w₁.val < a₀
      · dsimp [φFun] at hx
        rw [dif_pos h₁] at hx
        exact False.elim (Sum.inr_ne_inl (hφ₀_inj hx))
      · simp [Nat.le_of_not_lt h₁] at hcol
    · dsimp at hcol
      by_cases h₁ : w₁.val < a₀ <;> by_cases h₂ : w₂.val < a₀
      · dsimp [φFun] at hx
        rw [dif_pos h₁, dif_pos h₂] at hx
        have heq := Prod.mk.inj (Sum.inr.inj (hφ₀_inj hx))
        rcases heq with ⟨rfl, hq⟩
        have hval : w₁.val = w₂.val := by simpa using congrArg Fin.val hq
        have hw : w₁ = w₂ := Fin.ext hval
        rw [hw]
      · simp [Nat.not_le_of_lt h₁, Nat.le_of_not_lt h₂] at hcol
      · simp [Nat.le_of_not_lt h₁, Nat.not_le_of_lt h₂] at hcol
      · dsimp [φFun] at hx
        rw [dif_neg h₁, dif_neg h₂] at hx
        have heq := Prod.mk.inj (finProdFinEquiv.injective (φ₁.injective hx))
        rcases heq with ⟨rfl, he⟩
        have hsub : w₁.val - a₀ = w₂.val - a₀ := congrArg Fin.val he
        have hw : w₁ = w₂ := Fin.ext (by omega)
        rw [hw]
  let φ : Fin (k + 1) ⊕ (Fin t × Fin (a₀ + b₀)) ↪ Fin m := ⟨φFun, hφFun_inj⟩
  -- Helper: evaluate `φ` on roots, `origVert`, and `subVert`
  have hφ_root : ∀ i : Fin (k + 1), φ (Sum.inl i) = φ₀ (Sum.inl i) := fun _ => rfl
  have hφ_orig : ∀ (l : Fin t) (q : Fin a₀),
      φ (Sum.inr (l, origVert a₀ b₀ q)) = φ₀ (Sum.inr (l, q)) := by
    intro l q
    change φFun (Sum.inr (l, origVert a₀ b₀ q)) = φ₀ (Sum.inr (l, q))
    dsimp [φFun, origVert]
    rw [dif_pos q.isLt]
  have hφ_sub : ∀ (l : Fin t) (e : Fin b₀),
      φ (Sum.inr (l, subVert a₀ b₀ e)) = φ₁ (finProdFinEquiv (l, e)) := by
    intro l e
    change φFun (Sum.inr (l, subVert a₀ b₀ e)) = φ₁ (finProdFinEquiv (l, e))
    dsimp [φFun, subVert]
    have hnot : ¬ (a₀ + e.val < a₀) := by omega
    rw [dif_neg hnot]
    congr 2
    ext <;> simp
  -- Helper: adjacency for a single directed subdivision edge in copy `l`
  have hadj_subEdge : ∀ (l : Fin t) (e : Fin b₀) (bit : Bool),
      let x : Fin (k + 1) ⊕ (Fin t × Fin (a₀ + b₀)) :=
        match B.subEdgeEnd e bit with
        | Sum.inl i => Sum.inl i
        | Sum.inr w => Sum.inr (l, w)
      G.Adj (φ x) (φ (Sum.inr (l, subVert a₀ b₀ e))) := by
    intro l e bit x
    rw [hφ_sub l e]
    let idx := finProdFinEquiv (l, e)
    have hidx : (⟨idx.val, idx.isLt⟩ : Fin Mstar) = idx := rfl
    have hle : finProdFinEquiv.symm idx = (l, e) := Equiv.symm_apply_apply _ _
    cases bit
    · -- `bit = false`: `B.subEdgeEnd e false = embedOrig (B.ep₁ e)`
      have hx : φ x = uPair idx := by
        dsimp [x, EdgeIndexedBase.subEdgeEnd, EdgeIndexedBase.embedOrig, uPair, baseEnd₁]
        rw [hle]
        cases hep : B.ep₁ e with
        | inl i =>
          dsimp
          exact hφ_root i
        | inr q =>
          dsimp
          exact hφ_orig l q
      rw [hx]
      exact (hφ₁ idx).1
    · -- `bit = true`: `B.subEdgeEnd e true = Sum.inr (origVert (B.ep₂ e))`
      have hx : φ x = vPair idx := by
        dsimp [x, EdgeIndexedBase.subEdgeEnd, vPair, baseEnd₂]
        rw [hle]
        exact hφ_orig l (B.ep₂ e)
      rw [hx]
      exact (hφ₁ idx).2
  refine ⟨φ, ?_, ?_⟩
  · -- Preserve adjacency
    intro x y hxy
    rcases x with i | ⟨l₁, w₁⟩ <;> rcases y with j | ⟨l₂, w₂⟩
    · exact False.elim hxy
    · -- `x = Sum.inl i`, `y = Sum.inr (l₂, w₂)`
      change B.subdivideGraph.Adj (Sum.inl i) (Sum.inr w₂) at hxy
      rcases hxy with ⟨e, he_y, hbit⟩ | ⟨e, he, _⟩
      · have hw₂ : w₂ = subVert a₀ b₀ e := Sum.inr.inj he_y
        rw [hw₂]
        rcases hbit with hfalse | htrue
        · have := hadj_subEdge l₂ e false
          dsimp at this
          rw [← hfalse] at this
          exact this
        · have := hadj_subEdge l₂ e true
          dsimp at this
          rw [← htrue] at this
          exact this
      · exact nomatch he
    · -- `x = Sum.inr (l₁, w₁)`, `y = Sum.inl j`
      change B.subdivideGraph.Adj (Sum.inr w₁) (Sum.inl j) at hxy
      rcases hxy with ⟨e, he, _⟩ | ⟨e, he_x, hbit⟩
      · exact nomatch he
      · have hw₁ : w₁ = subVert a₀ b₀ e := Sum.inr.inj he_x
        rw [hw₁]
        rcases hbit with hfalse | htrue
        · have := hadj_subEdge l₁ e false
          dsimp at this
          rw [← hfalse] at this
          exact G.symm.symm _ _ this
        · have := hadj_subEdge l₁ e true
          dsimp at this
          rw [← htrue] at this
          exact G.symm.symm _ _ this
    · -- `x = Sum.inr (l₁, w₁)`, `y = Sum.inr (l₂, w₂)`
      rcases hxy with ⟨rfl, hsub⟩
      change B.subdivideGraph.Adj (Sum.inr w₁) (Sum.inr w₂) at hsub
      rcases hsub with ⟨e, he_y, hbit⟩ | ⟨e, he_x, hbit⟩
      · have hw₂ : w₂ = subVert a₀ b₀ e := Sum.inr.inj he_y
        rw [hw₂]
        rcases hbit with hfalse | htrue
        · have := hadj_subEdge l₁ e false
          dsimp at this
          rw [← hfalse] at this
          exact this
        · have := hadj_subEdge l₁ e true
          dsimp at this
          rw [← htrue] at this
          exact this
      · have hw₁ : w₁ = subVert a₀ b₀ e := Sum.inr.inj he_x
        rw [hw₁]
        rcases hbit with hfalse | htrue
        · have := hadj_subEdge l₁ e false
          dsimp at this
          rw [← hfalse] at this
          exact G.symm.symm _ _ this
        · have := hadj_subEdge l₁ e true
          dsimp at this
          rw [← htrue] at this
          exact G.symm.symm _ _ this
  · -- Preserve color
    intro x
    rcases x with i | ⟨l, w⟩
    · rw [hφ_root i, hφ₀_col]
      rfl
    · by_cases h : w.val < a₀
      · have hw : w = origVert a₀ b₀ ⟨w.val, h⟩ := rfl
        rw [hw, hφ_orig l ⟨w.val, h⟩, hφ₀_col]
        dsimp [RootedBipartiteGraph.blowupColor, EdgeIndexedBase.subdivide,
          EdgeIndexedBase.subColor, origVert]
        simp [Nat.not_le_of_lt h]
      · have hw : w = subVert a₀ b₀ ⟨w.val - a₀, by omega⟩ := by
          ext; dsimp [subVert]; omega
        rw [hw, hφ_sub l ⟨w.val - a₀, by omega⟩, hφ₁_col]
        dsimp [RootedBipartiteGraph.blowupColor, EdgeIndexedBase.subdivide,
          EdgeIndexedBase.subColor, subVert]
        simp

/-
## Section 2: Pure `ℕ` Turán and Kővári–Sós–Turán Bounds for Heavy 2-Paths
-/

/-- Convert a `Finset` of cardinality `n` into an embedding `Fin n ↪ V`. -/
lemma exists_embedding_of_card_eq {V : Type*} [Fintype V] {S : Finset V} {n : ℕ} (h : #S = n) :
    ∃ α : Fin n ↪ V, ∀ i, α i ∈ S := by
  have hcard : Fintype.card S = n := by simp [h]
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _), fun i => (e i).2⟩

/-- Two distinct vertices `u, v` form an `M`-heavy pair in `G` if they have at least `M`
common neighbors. -/
def IsHeavyPair {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (M : ℕ)
    (u v : Fin m) : Prop :=
  u ≠ v ∧ M ≤ #(G.neighborFinset u ∩ G.neighborFinset v)

instance {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (M : ℕ) :
    DecidableRel (IsHeavyPair G M) := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ M ≤ #(G.neighborFinset u ∩ G.neighborFinset v)))

lemma isHeavyPair_irrefl {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (M : ℕ)
    (u : Fin m) : ¬ IsHeavyPair G M u u :=
  fun h => h.1 rfl

lemma isHeavyPair_symm {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (M : ℕ)
    {u v : Fin m} (h : IsHeavyPair G M u v) : IsHeavyPair G M v u := by
  refine ⟨h.1.symm, ?_⟩
  rw [inter_comm]
  exact h.2

/-- If `(G, c)` has no color-preserving copy of `((baseTree a₀ k ha₀ hk).subdivide).blowup t`,
then no two disjoint `Cstar`-subsets of `c⁻¹(false)` have all pairs between them `Mstar`-heavy. -/
lemma not_heavy_biclique_finset {a₀ k t m : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k)
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {c : Fin m → Bool}
    (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    (hfree : ¬ ((baseTree a₀ k ha₀ hk).subdivide).HasColorCopy t G c)
    {S₁ S₂ : Finset (Fin m)}
    (hcard₁ : #S₁ = (k + 1) + t * a₀) (hcard₂ : #S₂ = (k + 1) + t * a₀)
    (hcol₁ : ∀ u ∈ S₁, c u = false) (hcol₂ : ∀ v ∈ S₂, c v = false)
    (hheavy : ∀ u ∈ S₁, ∀ v ∈ S₂, IsHeavyPair G (t * (a₀ + k)) u v) :
    False := by
  rcases exists_embedding_of_card_eq hcard₁ with ⟨α, hα⟩
  rcases exists_embedding_of_card_eq hcard₂ with ⟨β, hβ⟩
  apply hfree
  refine hasColorCopy_of_heavy_biclique ha₀ hk hvalid α β ?_ ?_ ?_ ?_
  · intro i j
    exact (hheavy (α i) (hα i) (β j) (hβ j)).1
  · intro i
    exact hcol₁ (α i) (hα i)
  · intro j
    exact hcol₂ (β j) (hβ j)
  · intro i j
    exact (hheavy (α i) (hα i) (β j) (hβ j)).2

/-- If `(G, c)` has no color-preserving copy of `((baseTree a₀ k ha₀ hk).subdivide).blowup t`,
then no subset `S ⊆ c⁻¹(false)` of size `2 * Cstar` is a clique under `IsHeavyPair`. -/
lemma not_heavy_clique_finset {a₀ k t m : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k)
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {c : Fin m → Bool}
    (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    (hfree : ¬ ((baseTree a₀ k ha₀ hk).subdivide).HasColorCopy t G c)
    {S : Finset (Fin m)}
    (hcard : #S = 2 * ((k + 1) + t * a₀))
    (hcol : ∀ u ∈ S, c u = false)
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → IsHeavyPair G (t * (a₀ + k)) u v) :
    False := by
  rcases exists_embedding_of_card_eq hcard with ⟨γ, hγ⟩
  let Cstar := (k + 1) + t * a₀
  let α : Fin Cstar ↪ Fin m :=
    ⟨fun i => γ ⟨i.val, by omega⟩, fun i j h => by
      have heq := γ.injective h
      have hval : i.val = j.val := by simpa using congrArg Fin.val heq
      exact Fin.ext hval⟩
  let β : Fin Cstar ↪ Fin m :=
    ⟨fun j => γ ⟨Cstar + j.val, by omega⟩, fun i j h => by
      have heq := γ.injective h
      have hval : Cstar + i.val = Cstar + j.val := by simpa using congrArg Fin.val heq
      exact Fin.ext (by omega)⟩
  have hdisj : ∀ i j, α i ≠ β j := by
    intro i j h
    have heq := γ.injective h
    have hval : i.val = Cstar + j.val := by simpa using congrArg Fin.val heq
    have := i.isLt
    omega
  apply hfree
  refine hasColorCopy_of_heavy_biclique ha₀ hk hvalid α β hdisj ?_ ?_ ?_
  · intro i
    exact hcol (α i) (hγ _)
  · intro j
    exact hcol (β j) (hγ _)
  · intro i j
    exact (hclique (α i) (hγ _) (β j) (hγ _) (hdisj i j)).2

/-- Pure `ℕ` Turán Non-Clique Pairs Lemma: for any irreflexive symmetric relation `H` on `V`
and any `T : Finset V` containing no `(k + 1)`-clique under `H`, the number of ordered non-`H`
pairs in `T ×ˢ T` satisfies `(#T)^2 ≤ k * #((T ×ˢ T).filter (fun p => ¬ H p.1 p.2))`. -/
lemma sq_card_le_mul_nonCliquePairs {V : Type*} [DecidableEq V]
    (H : V → V → Prop) [DecidableRel H]
    (hirrefl : ∀ u, ¬ H u u)
    (hsymm : ∀ {u v}, H u v → H v u) :
    ∀ (k : ℕ) (T : Finset V),
      (∀ S ⊆ T, #S = k + 1 → ¬ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H u v) →
      (#T) ^ 2 ≤ k * #((T ×ˢ T).filter (fun p => ¬ H p.1 p.2)) := by
  intro k
  induction k with
  | zero =>
    intro T hno
    by_cases hT : T.Nonempty
    · rcases hT with ⟨u₀, hu₀⟩
      exfalso
      refine hno {u₀} (singleton_subset_iff.mpr hu₀) (card_singleton u₀) ?_
      intro u hu v hv huv
      rw [mem_singleton.mp hu, mem_singleton.mp hv] at huv
      exact False.elim (huv rfl)
    · rw [not_nonempty_iff_eq_empty.mp hT]
      simp
  | succ k ih =>
    intro T hno
    by_cases hT : T.Nonempty
    · let B_of : V → Finset V := fun u => T.filter (fun v => ¬ H u v)
      rcases exists_min_image T (fun u => #(B_of u)) hT with ⟨u₀, hu₀, hmin⟩
      let A : Finset V := T.filter (fun v => H u₀ v)
      let B : Finset V := B_of u₀
      have hAB_union : A ∪ B = T := by
        ext v
        simp only [A, B, B_of, mem_union, mem_filter]
        tauto
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro v hvA hvB
        exact (mem_filter.mp hvB).2 (mem_filter.mp hvA).2
      have hcard_T : #T = #A + #B := by
        rw [← hAB_union, card_union_of_disjoint hAB_disj]
      have hno_A : ∀ S ⊆ A, #S = k + 1 → ¬ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H u v := by
        intro S hSA hcardS hcl
        have hu₀_not_A : u₀ ∉ A := by
          intro hmem
          exact hirrefl u₀ (mem_filter.mp hmem).2
        have hu₀_not_S : u₀ ∉ S := fun h => hu₀_not_A (hSA h)
        have hST : insert u₀ S ⊆ T :=
          insert_subset hu₀ (hSA.trans (filter_subset _ T))
        have hcard_ins : #(insert u₀ S) = k + 2 := by
          rw [card_insert_of_notMem hu₀_not_S, hcardS]
        refine hno (insert u₀ S) hST hcard_ins ?_
        intro u hu v hv huv
        rcases mem_insert.mp hu with rfl | huS <;> rcases mem_insert.mp hv with rfl | hvS
        · exact False.elim (huv rfl)
        · exact (mem_filter.mp (hSA hvS)).2
        · exact hsymm (mem_filter.mp (hSA huS)).2
        · exact hcl u huS v hvS huv
      have ih_A := ih A hno_A
      let P_T := (T ×ˢ T).filter (fun p => ¬ H p.1 p.2)
      let P_A := (A ×ˢ A).filter (fun p => ¬ H p.1 p.2)
      let P_B := (B ×ˢ T).filter (fun p => ¬ H p.1 p.2)
      have hPA_sub : P_A ⊆ P_T :=
        filter_subset_filter _ (product_subset_product (filter_subset _ T) (filter_subset _ T))
      have hPB_sub : P_B ⊆ P_T :=
        filter_subset_filter _ (product_subset_product (filter_subset _ T) (Subset.refl T))
      have hPAB_disj : Disjoint P_A P_B := by
        rw [Finset.disjoint_left]
        intro p hpA hpB
        have h1A : p.1 ∈ A := (mem_product.mp (mem_filter.mp hpA).1).1
        have h1B : p.1 ∈ B := (mem_product.mp (mem_filter.mp hpB).1).1
        exact Finset.disjoint_left.mp hAB_disj h1A h1B
      have hP_union : #P_A + #P_B ≤ #P_T := by
        rw [← card_union_of_disjoint hPAB_disj]
        exact card_le_card (union_subset hPA_sub hPB_sub)
      have hPB_card : (#B) ^ 2 ≤ #P_B := by
        have hPB_sum : #P_B = ∑ u ∈ B, #(B_of u) := by
          dsimp [P_B, B_of]
          rw [card_filter, sum_product]
          refine sum_congr rfl fun u _ => ?_
          rw [card_filter]
        rw [hPB_sum]
        calc
          (#B) ^ 2 = ∑ _u ∈ B, #B := by simp [sq]
          _ ≤ ∑ u ∈ B, #(B_of u) :=
            sum_le_sum fun u huB => hmin u (filter_subset _ T huB)
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [zero_mul] at ih_A
        have hA_zero : (#A) ^ 2 = 0 := Nat.eq_zero_of_le_zero ih_A
        have hA0 : #A = 0 := sq_eq_zero_iff.mp hA_zero
        rw [hcard_T, hA0, zero_add, zero_add, one_mul]
        exact le_trans hPB_card (le_trans (Nat.le_add_left _ _) hP_union)
      · refine Nat.le_of_mul_le_mul_left ?_ hk_pos
        have h2ab : 2 * #A * (k * #B) ≤ (#A) ^ 2 + (k * #B) ^ 2 :=
          two_mul_le_add_sq (#A) (k * #B)
        calc
          k * (#T) ^ 2 = k * (#A + #B) ^ 2 := by rw [hcard_T]
          _ = k * (#A) ^ 2 + 2 * #A * (k * #B) + k * (#B) ^ 2 := by ring
          _ ≤ k * (#A) ^ 2 + ((#A) ^ 2 + (k * #B) ^ 2) + k * (#B) ^ 2 := by omega
          _ = (k + 1) * (#A) ^ 2 + k * (k + 1) * (#B) ^ 2 := by ring
          _ ≤ (k + 1) * (k * #P_A) + k * (k + 1) * #P_B := by
            refine Nat.add_le_add (Nat.mul_le_mul_left (k + 1) ih_A)
              (Nat.mul_le_mul_left (k * (k + 1)) hPB_card)
          _ = k * (k + 1) * (#P_A + #P_B) := by ring
          _ ≤ k * ((k + 1) * #P_T) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul_left k (Nat.mul_le_mul_left (k + 1) hP_union)
    · rw [not_nonempty_iff_eq_empty.mp hT]
      simp

/-- Type B Pointwise Bound: for any vertex `w₁` with `c w₁ = true` and any threshold `D : ℕ`,
the number of `D`-heavy 2-paths starting at `w₁` satisfies
`(D - 2 * Cstar) * ∑ w₂ ∈ H_D(w₁), #(N(w₁) ∩ N(w₂)) ≤ 2 * Cstar * Mstar * (#N(w₁))^2`. -/
lemma typeB_vertex_bound {a₀ k t m : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k)
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {c : Fin m → Bool}
    (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    (hfree : ¬ ((baseTree a₀ k ha₀ hk).subdivide).HasColorCopy t G c)
    (D : ℕ) (w₁ : Fin m) (hw₁ : c w₁ = true) :
    let Cstar := (k + 1) + t * a₀
    let Mstar := t * (a₀ + k)
    let H_D := univ.filter (fun w₂ => IsHeavyPair G D w₁ w₂)
    (D - 2 * Cstar) * ∑ w₂ ∈ H_D, #(G.neighborFinset w₁ ∩ G.neighborFinset w₂) ≤
      2 * Cstar * Mstar * (#(G.neighborFinset w₁)) ^ 2 := by
  intro Cstar Mstar H_D
  let N₁ := G.neighborFinset w₁
  have hN₁_col : ∀ u ∈ N₁, c u = false := by
    intro u hu
    have hadj := (G.mem_neighborFinset w₁ u).mp hu
    have hne := hvalid w₁ u hadj
    cases hcu : c u <;> simp_all
  let Q := (N₁ ×ˢ N₁).filter (fun p => p.1 ≠ p.2 ∧ ¬ IsHeavyPair G Mstar p.1 p.2)
  have hQ_card : #Q ≤ (#N₁) ^ 2 := by
    calc
      #Q ≤ #(N₁ ×ˢ N₁) := card_filter_le _ _
      _ = (#N₁) ^ 2 := by rw [card_product, sq]
  have hw₂_bound : ∀ w₂ ∈ H_D,
      (D - 2 * Cstar) * #(N₁ ∩ G.neighborFinset w₂) ≤
        2 * Cstar * ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
    intro w₂ hw₂
    let T := N₁ ∩ G.neighborFinset w₂
    have hD_le : D ≤ #T := (mem_filter.mp hw₂).2.2
    have hT_no_clique :
        ∀ S ⊆ T, #S = (2 * Cstar - 1) + 1 →
          ¬ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → IsHeavyPair G Mstar u v := by
      intro S hST hcardS hcl
      have hCstar_pos : 0 < Cstar := by dsimp [Cstar]; omega
      have hcardS' : #S = 2 * Cstar := by omega
      have hS_col : ∀ u ∈ S, c u = false :=
        fun u hu => hN₁_col u (mem_of_subset (inter_subset_left.trans Subset.rfl) (hST hu))
      exact not_heavy_clique_finset ha₀ hk hvalid hfree hcardS' hS_col hcl
    have hsq := sq_card_le_mul_nonCliquePairs (IsHeavyPair G Mstar)
      (isHeavyPair_irrefl G Mstar) (fun h => isHeavyPair_symm G Mstar h)
      (2 * Cstar - 1) T hT_no_clique
    have hDT : D * #T ≤ 2 * Cstar * #((T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2)) := by
      calc
        D * #T ≤ #T * #T := Nat.mul_le_mul_right (#T) hD_le
        _ = (#T) ^ 2 := (sq (#T)).symm
        _ ≤ (2 * Cstar - 1) * #((T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2)) := hsq
        _ ≤ (2 * Cstar) * #((T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2)) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hP_split : #((T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2)) ≤
        #T + ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
      let P_diag := (T ×ˢ T).filter (fun p => p.1 = p.2)
      let P_off := (T ×ˢ T).filter (fun p => p.1 ≠ p.2 ∧ ¬ IsHeavyPair G Mstar p.1 p.2)
      have hsub : (T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2) ⊆ P_diag ∪ P_off := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hpT, hnot⟩
        by_cases heq : p.1 = p.2
        · exact mem_union_left _ (mem_filter.mpr ⟨hpT, heq⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hpT, heq, hnot⟩)
      have hcard_diag : #P_diag = #T := by
        dsimp [P_diag]
        rw [card_filter, sum_product]
        simp
      have hcard_off : #P_off =
          ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
        rw [← card_filter]
        congr 1
        ext ⟨u₁, u₂⟩
        simp only [P_off, Q, T, mem_filter, mem_product, mem_inter,
          G.mem_neighborFinset w₂ u₁, G.mem_neighborFinset w₂ u₂,
          G.mem_neighborFinset u₁ w₂, G.mem_neighborFinset u₂ w₂]
        constructor
        · rintro ⟨⟨⟨hu₁N, hu₁w⟩, ⟨hu₂N, hu₂w⟩⟩, hne, hnot⟩
          exact ⟨⟨⟨hu₁N, hu₂N⟩, hne, hnot⟩, G.symm.symm _ _ hu₁w, G.symm.symm _ _ hu₂w⟩
        · rintro ⟨⟨⟨hu₁N, hu₂N⟩, hne, hnot⟩, hu₁w, hu₂w⟩
          exact ⟨⟨⟨hu₁N, G.symm.symm _ _ hu₁w⟩, ⟨hu₂N, G.symm.symm _ _ hu₂w⟩⟩, hne, hnot⟩
      calc
        #((T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2))
          ≤ #(P_diag ∪ P_off) := card_le_card hsub
        _ ≤ #P_diag + #P_off := card_union_le _ _
        _ = #T + ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
          rw [hcard_diag, hcard_off]
    have hmul := le_trans hDT (Nat.mul_le_mul_left (2 * Cstar) hP_split)
    rw [mul_add] at hmul
    change (D - 2 * Cstar) * #T ≤ _
    rw [Nat.sub_mul]
    omega
  calc
    (D - 2 * Cstar) * ∑ w₂ ∈ H_D, #(N₁ ∩ G.neighborFinset w₂)
      = ∑ w₂ ∈ H_D, (D - 2 * Cstar) * #(N₁ ∩ G.neighborFinset w₂) := mul_sum _ _ _
    _ ≤ ∑ w₂ ∈ H_D, 2 * Cstar *
          ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 :=
        sum_le_sum hw₂_bound
    _ = 2 * Cstar * ∑ w₂ ∈ H_D,
          ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
        rw [← mul_sum]
    _ = 2 * Cstar * ∑ p ∈ Q,
          ∑ w₂ ∈ H_D, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
        rw [sum_comm]
    _ ≤ 2 * Cstar * ∑ _p ∈ Q, Mstar := by
        refine Nat.mul_le_mul_left (2 * Cstar) (sum_le_sum fun p hpQ => ?_)
        rw [← card_filter]
        have hsub : H_D.filter (fun w₂ => w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2) ⊆
            G.neighborFinset p.1 ∩ G.neighborFinset p.2 := by
          intro w₂ hw₂
          exact (mem_filter.mp hw₂).2
        have hlt : #(G.neighborFinset p.1 ∩ G.neighborFinset p.2) < Mstar := by
          rcases (mem_filter.mp hpQ).2 with ⟨hne, hnot⟩
          by_contra hge
          exact hnot ⟨hne, Nat.le_of_not_lt hge⟩
        exact le_trans (card_le_card hsub) (Nat.le_of_lt hlt)
    _ = 2 * Cstar * (#Q * Mstar) := by simp
    _ = 2 * Cstar * Mstar * #Q := by ring
    _ ≤ 2 * Cstar * Mstar * (#N₁) ^ 2 := Nat.mul_le_mul_left _ hQ_card

/-- Elementary lower bound `(d - s)^s ≤ d.descFactorial s`. -/
lemma sub_pow_le_descFactorial (d : ℕ) : ∀ s : ℕ, (d - s) ^ s ≤ d.descFactorial s
  | 0 => by simp
  | s + 1 => by
    rw [pow_succ', Nat.descFactorial_succ]
    refine Nat.mul_le_mul (by omega) ?_
    exact le_trans (Nat.pow_le_pow_left (by omega) s) (sub_pow_le_descFactorial d s)

/-- Pure `ℕ` KST inequality: for `1 ≤ s ≤ D₀` and any `d : ℕ`,
`D₀ ^ (s - 1) * d ≤ 2 * D₀ ^ s + 2 * d.descFactorial s`. -/
lemma pow_pred_mul_le_two_mul_pow_add_descFactorial {s D₀ : ℕ} (hs : 1 ≤ s) (hD₀ : s ≤ D₀)
    (d : ℕ) :
    D₀ ^ (s - 1) * d ≤ 2 * D₀ ^ s + 2 * d.descFactorial s := by
  by_cases hd : d ≤ D₀ + s
  · have hd2 : d ≤ 2 * D₀ := by omega
    have hpow : D₀ ^ (s - 1) * D₀ = D₀ ^ s := by
      rw [← pow_succ, Nat.sub_add_cancel hs]
    calc
      D₀ ^ (s - 1) * d ≤ D₀ ^ (s - 1) * (2 * D₀) := Nat.mul_le_mul_left _ hd2
      _ = 2 * (D₀ ^ (s - 1) * D₀) := by ring
      _ = 2 * D₀ ^ s := by rw [hpow]
      _ ≤ 2 * D₀ ^ s + 2 * d.descFactorial s := Nat.le_add_right _ _
  · have hD₀_le : D₀ ≤ d - s := by omega
    have hd2 : d ≤ 2 * (d - s) := by omega
    have hpow : (d - s) ^ (s - 1) * (d - s) = (d - s) ^ s := by
      rw [← pow_succ, Nat.sub_add_cancel hs]
    calc
      D₀ ^ (s - 1) * d ≤ (d - s) ^ (s - 1) * (2 * (d - s)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hD₀_le (s - 1)) hd2
      _ = 2 * ((d - s) ^ (s - 1) * (d - s)) := by ring
      _ = 2 * (d - s) ^ s := by rw [hpow]
      _ ≤ 2 * d.descFactorial s := Nat.mul_le_mul_left 2 (sub_pow_le_descFactorial d s)
      _ ≤ 2 * D₀ ^ s + 2 * d.descFactorial s := Nat.le_add_left _ _

/-- Type A Pointwise Bound: for any vertex `v` with `c v = true` and any `D₀ ≥ Cstar`,
the number of `Mstar`-heavy pairs inside `N_G(v)` satisfies
`D₀ ^ (Cstar - 1) * ∑ z ∈ N_G(v), #(N_H(z, v)) ≤ 2 * D₀ ^ Cstar * #N_G(v) + 2 * Cstar * (#N_G(v)) ^ Cstar`. -/
lemma typeA_vertex_bound {a₀ k t m : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k)
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {c : Fin m → Bool}
    (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    (hfree : ¬ ((baseTree a₀ k ha₀ hk).subdivide).HasColorCopy t G c)
    (D₀ : ℕ) (hD₀ : (k + 1) + t * a₀ ≤ D₀) (v : Fin m) (hv : c v = true) :
    let Cstar := (k + 1) + t * a₀
    let Mstar := t * (a₀ + k)
    let U := G.neighborFinset v
    D₀ ^ (Cstar - 1) * ∑ z ∈ U, #(U.filter (fun z' => IsHeavyPair G Mstar z z')) ≤
      2 * D₀ ^ Cstar * #U + 2 * Cstar * (#U) ^ Cstar := by
  intro Cstar Mstar U
  have hCstar_pos : 1 ≤ Cstar := by dsimp [Cstar]; omega
  have hU_col : ∀ u ∈ U, c u = false := by
    intro u hu
    have hadj := (G.mem_neighborFinset v u).mp hu
    have hne := hvalid v u hadj
    cases hcu : c u <;> simp_all
  let N_H : Fin m → Finset (Fin m) := fun z => U.filter (fun z' => IsHeavyPair G Mstar z z')
  -- Double count `(z, S)` with `z ∈ U` and `S ∈ (N_H z).powersetCard Cstar`
  have hchoose_sum :
      ∑ z ∈ U, (#(N_H z)).choose Cstar ≤ Cstar * (#U).choose Cstar := by
    have hterm : ∀ z ∈ U, (#(N_H z)).choose Cstar =
        ∑ S ∈ U.powersetCard Cstar, if S ⊆ N_H z then 1 else 0 := by
      intro z _
      rw [← card_powersetCard, ← card_filter]
      congr 1
      ext S
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun ⟨hsub, hcard⟩ => ⟨⟨hsub.trans (filter_subset _ U), hcard⟩, hsub⟩,
        fun ⟨⟨_, hcard⟩, hsub⟩ => ⟨hsub, hcard⟩⟩
    calc
      ∑ z ∈ U, (#(N_H z)).choose Cstar
        = ∑ z ∈ U, ∑ S ∈ U.powersetCard Cstar, if S ⊆ N_H z then 1 else 0 :=
          sum_congr rfl hterm
      _ = ∑ S ∈ U.powersetCard Cstar, ∑ z ∈ U, if S ⊆ N_H z then 1 else 0 := sum_comm
      _ ≤ ∑ _S ∈ U.powersetCard Cstar, Cstar := by
          refine sum_le_sum fun S hS => ?_
          rw [← card_filter]
          by_contra hgt
          have hle : Cstar ≤ #(U.filter (fun z => S ⊆ N_H z)) := by omega
          rcases exists_subset_card_eq hle with ⟨S', hS'_sub, hS'_card⟩
          have hS_sub : S ⊆ U := (mem_powersetCard.mp hS).1
          have hS_card : #S = Cstar := (mem_powersetCard.mp hS).2
          refine not_heavy_biclique_finset ha₀ hk hvalid hfree hS_card hS'_card
            (fun u hu => hU_col u (hS_sub hu))
            (fun z hz => hU_col z (filter_subset _ U (hS'_sub hz))) ?_
          intro u hu z hz
          have hz_mem : S ⊆ N_H z := (mem_filter.mp (hS'_sub hz)).2
          have hu_mem : u ∈ N_H z := hz_mem hu
          exact isHeavyPair_symm G Mstar (mem_filter.mp hu_mem).2
      _ = #(U.powersetCard Cstar) * Cstar := by simp
      _ = Cstar * (#U).choose Cstar := by rw [card_powersetCard, mul_comm]
  have hdesc_sum :
      ∑ z ∈ U, (#(N_H z)).descFactorial Cstar ≤ Cstar * (#U) ^ Cstar := by
    calc
      ∑ z ∈ U, (#(N_H z)).descFactorial Cstar
        = ∑ z ∈ U, Cstar.factorial * (#(N_H z)).choose Cstar := by
          refine sum_congr rfl fun z _ => Nat.descFactorial_eq_factorial_mul_choose _ _
      _ = Cstar.factorial * ∑ z ∈ U, (#(N_H z)).choose Cstar := by rw [← mul_sum]
      _ ≤ Cstar.factorial * (Cstar * (#U).choose Cstar) :=
          Nat.mul_le_mul_left _ hchoose_sum
      _ = Cstar * (Cstar.factorial * (#U).choose Cstar) := by ring
      _ = Cstar * (#U).descFactorial Cstar := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ Cstar * (#U) ^ Cstar :=
          Nat.mul_le_mul_left Cstar (Nat.descFactorial_le_pow (#U) Cstar)
  calc
    D₀ ^ (Cstar - 1) * ∑ z ∈ U, #(N_H z)
      = ∑ z ∈ U, D₀ ^ (Cstar - 1) * #(N_H z) := mul_sum _ _ _
    _ ≤ ∑ z ∈ U, (2 * D₀ ^ Cstar + 2 * (#(N_H z)).descFactorial Cstar) :=
        sum_le_sum fun z _ => pow_pred_mul_le_two_mul_pow_add_descFactorial hCstar_pos hD₀ (#(N_H z))
    _ = (∑ _z ∈ U, 2 * D₀ ^ Cstar) + ∑ z ∈ U, 2 * (#(N_H z)).descFactorial Cstar := by
        rw [sum_add_distrib]
    _ = 2 * D₀ ^ Cstar * #U + 2 * ∑ z ∈ U, (#(N_H z)).descFactorial Cstar := by
        simp [mul_sum]
        ring
    _ ≤ 2 * D₀ ^ Cstar * #U + 2 * (Cstar * (#U) ^ Cstar) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hdesc_sum) _
    _ = 2 * D₀ ^ Cstar * #U + 2 * Cstar * (#U) ^ Cstar := by ring

/-- Generalized Type B Bound: for any subset `X : Finset (Fin m)` with `∀ u ∈ X, c u = false`
and any threshold `D : ℕ`, the number of `D`-heavy incidences from `X` satisfies
`(D - 2 * Cstar) * ∑ w₂ ∈ H_D(X), #(X ∩ N(w₂)) ≤ 2 * Cstar * Mstar * (#X)^2`. -/
lemma typeB_subset_bound {a₀ k t m : ℕ} (ha₀ : 0 < a₀) (hk : 0 < k)
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {c : Fin m → Bool}
    (hvalid : ∀ u v, G.Adj u v → c u ≠ c v)
    (hfree : ¬ ((baseTree a₀ k ha₀ hk).subdivide).HasColorCopy t G c)
    (D : ℕ) (X : Finset (Fin m)) (hX_col : ∀ u ∈ X, c u = false) :
    let Cstar := (k + 1) + t * a₀
    let Mstar := t * (a₀ + k)
    let H_D := univ.filter (fun w₂ => D ≤ #(X ∩ G.neighborFinset w₂))
    (D - 2 * Cstar) * ∑ w₂ ∈ H_D, #(X ∩ G.neighborFinset w₂) ≤
      2 * Cstar * Mstar * (#X) ^ 2 := by
  intro Cstar Mstar H_D
  let Q := (X ×ˢ X).filter (fun p => p.1 ≠ p.2 ∧ ¬ IsHeavyPair G Mstar p.1 p.2)
  have hQ_card : #Q ≤ (#X) ^ 2 := by
    calc
      #Q ≤ #(X ×ˢ X) := card_filter_le _ _
      _ = (#X) ^ 2 := by rw [card_product, sq]
  have hw₂_bound : ∀ w₂ ∈ H_D,
      (D - 2 * Cstar) * #(X ∩ G.neighborFinset w₂) ≤
        2 * Cstar * ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
    intro w₂ hw₂
    let T := X ∩ G.neighborFinset w₂
    have hD_le : D ≤ #T := (mem_filter.mp hw₂).2
    have hT_no_clique :
        ∀ S ⊆ T, #S = (2 * Cstar - 1) + 1 →
          ¬ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → IsHeavyPair G Mstar u v := by
      intro S hST hcardS hcl
      have hCstar_pos : 0 < Cstar := by dsimp [Cstar]; omega
      have hcardS' : #S = 2 * Cstar := by omega
      have hS_col : ∀ u ∈ S, c u = false :=
        fun u hu => hX_col u (mem_of_subset (inter_subset_left.trans Subset.rfl) (hST hu))
      exact not_heavy_clique_finset ha₀ hk hvalid hfree hcardS' hS_col hcl
    have hsq := sq_card_le_mul_nonCliquePairs (IsHeavyPair G Mstar)
      (isHeavyPair_irrefl G Mstar) (fun h => isHeavyPair_symm G Mstar h)
      (2 * Cstar - 1) T hT_no_clique
    have hDT : D * #T ≤ 2 * Cstar * #((T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2)) := by
      calc
        D * #T ≤ #T * #T := Nat.mul_le_mul_right (#T) hD_le
        _ = (#T) ^ 2 := (sq (#T)).symm
        _ ≤ (2 * Cstar - 1) * #((T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2)) := hsq
        _ ≤ (2 * Cstar) * #((T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2)) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hP_split : #((T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2)) ≤
        #T + ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
      let P_diag := (T ×ˢ T).filter (fun p => p.1 = p.2)
      let P_off := (T ×ˢ T).filter (fun p => p.1 ≠ p.2 ∧ ¬ IsHeavyPair G Mstar p.1 p.2)
      have hsub : (T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2) ⊆ P_diag ∪ P_off := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hpT, hnot⟩
        by_cases heq : p.1 = p.2
        · exact mem_union_left _ (mem_filter.mpr ⟨hpT, heq⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hpT, heq, hnot⟩)
      have hcard_diag : #P_diag = #T := by
        dsimp [P_diag]
        rw [card_filter, sum_product]
        simp
      have hcard_off : #P_off =
          ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
        rw [← card_filter]
        congr 1
        ext ⟨u₁, u₂⟩
        simp only [P_off, Q, T, mem_filter, mem_product, mem_inter,
          G.mem_neighborFinset w₂ u₁, G.mem_neighborFinset w₂ u₂,
          G.mem_neighborFinset u₁ w₂, G.mem_neighborFinset u₂ w₂]
        constructor
        · rintro ⟨⟨⟨hu₁N, hu₁w⟩, ⟨hu₂N, hu₂w⟩⟩, hne, hnot⟩
          exact ⟨⟨⟨hu₁N, hu₂N⟩, hne, hnot⟩, G.symm.symm _ _ hu₁w, G.symm.symm _ _ hu₂w⟩
        · rintro ⟨⟨⟨hu₁N, hu₂N⟩, hne, hnot⟩, hu₁w, hu₂w⟩
          exact ⟨⟨⟨hu₁N, G.symm.symm _ _ hu₁w⟩, ⟨hu₂N, G.symm.symm _ _ hu₂w⟩⟩, hne, hnot⟩
      calc
        #((T ×ˢ T).filter (fun p => ¬ IsHeavyPair G Mstar p.1 p.2))
          ≤ #(P_diag ∪ P_off) := card_le_card hsub
        _ ≤ #P_diag + #P_off := card_union_le _ _
        _ = #T + ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
          rw [hcard_diag, hcard_off]
    have hmul := le_trans hDT (Nat.mul_le_mul_left (2 * Cstar) hP_split)
    rw [mul_add] at hmul
    change (D - 2 * Cstar) * #T ≤ _
    rw [Nat.sub_mul]
    omega
  calc
    (D - 2 * Cstar) * ∑ w₂ ∈ H_D, #(X ∩ G.neighborFinset w₂)
      = ∑ w₂ ∈ H_D, (D - 2 * Cstar) * #(X ∩ G.neighborFinset w₂) := mul_sum _ _ _
    _ ≤ ∑ w₂ ∈ H_D, 2 * Cstar *
          ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 :=
        sum_le_sum hw₂_bound
    _ = 2 * Cstar * ∑ w₂ ∈ H_D,
          ∑ p ∈ Q, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
        rw [← mul_sum]
    _ = 2 * Cstar * ∑ p ∈ Q,
          ∑ w₂ ∈ H_D, if w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
        rw [sum_comm]
    _ ≤ 2 * Cstar * ∑ _p ∈ Q, Mstar := by
        refine Nat.mul_le_mul_left (2 * Cstar) (sum_le_sum fun p hpQ => ?_)
        rw [← card_filter]
        have hsub : H_D.filter (fun w₂ => w₂ ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2) ⊆
            G.neighborFinset p.1 ∩ G.neighborFinset p.2 := by
          intro w₂ hw₂
          exact (mem_filter.mp hw₂).2
        have hlt : #(G.neighborFinset p.1 ∩ G.neighborFinset p.2) < Mstar := by
          rcases (mem_filter.mp hpQ).2 with ⟨hne, hnot⟩
          by_contra hge
          exact hnot ⟨hne, Nat.le_of_not_lt hge⟩
        exact le_trans (card_le_card hsub) (Nat.le_of_lt hlt)
    _ = 2 * Cstar * (#Q * Mstar) := by simp
    _ = 2 * Cstar * Mstar * #Q := by ring
    _ ≤ 2 * Cstar * Mstar * (#X) ^ 2 := Nat.mul_le_mul_left _ hQ_card

end BaseTreeUpperBound

open BaseTreeUpperBound

/-- Upper bound for the 1-subdivision of `baseTree a₀ k`. -/
theorem hasExponentUpperBound_baseTree_subdivide {a₀ k t : ℕ}
    (ha₀ : 0 < a₀) (hk : 0 < k) (hcop : Nat.Coprime a₀ (a₀ + k)) (ht : 0 < t) :
    ((baseTree a₀ k ha₀ hk).subdivide).HasExponentUpperBound t
      ((2 : ℝ) - ((a₀ + (a₀ + k) : ℕ) : ℝ) / ((2 * (a₀ + k) : ℕ) : ℝ)) := by
  let ε : ℝ := (k : ℝ) / ((2 * (a₀ + k) : ℕ) : ℝ)
  have h2b_pos : (0 : ℝ) < ((2 * (a₀ + k) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * (a₀ + k) by omega)
  have hε_pos : 0 < ε := div_pos (Nat.cast_pos.mpr hk) h2b_pos
  have hexp : (2 : ℝ) - ((a₀ + (a₀ + k) : ℕ) : ℝ) / ((2 * (a₀ + k) : ℕ) : ℝ) = 1 + ε := by
    dsimp [ε]
    have h2b_ne : ((2 * (a₀ + k) : ℕ) : ℝ) ≠ 0 := ne_of_gt h2b_pos
    field_simp [h2b_ne]
    push_cast
    ring
  rw [hexp]
  refine ((baseTree a₀ k ha₀ hk).subdivide).hasExponentUpperBound_of_almostRegular hε_pos ?_
  intro K hK
  sorry

/-- Upper bound for the `d`-fold densification of the 1-subdivision of `baseTree a₀ k`. -/
theorem hasExponentUpperBound_baseTree_subdivide_densifyIter {a₀ k t : ℕ}
    (ha₀ : 0 < a₀) (hk : 0 < k) (hcop : Nat.Coprime a₀ (a₀ + k)) (ht : 0 < t) (d : ℕ) :
    (((baseTree a₀ k ha₀ hk).subdivide).densifyIter d).HasExponentUpperBound t
      ((2 : ℝ) - ((a₀ + (a₀ + k) : ℕ) : ℝ) /
        (((2 * (a₀ + k) : ℕ) : ℝ) + (d : ℝ) * ((a₀ + (a₀ + k) : ℕ) : ℝ))) :=
  ((baseTree a₀ k ha₀ hk).subdivide).hasExponentUpperBound_densifyIter
    (by omega) (by omega)
    (hasExponentUpperBound_baseTree_subdivide ha₀ hk hcop ht) d

end Erdos571
