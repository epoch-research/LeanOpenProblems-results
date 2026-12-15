import Submission.Flag7Target

set_option Elab.async false

/-!
# Untrusted witnesses for exhaustive triangle-free graph catalogs

An inductive catalog step deletes the last labeled vertex, classifies the
remaining graph up to permutation, and adds back an arbitrary independent
neighborhood.  The only finite checks needed are the (far fewer) one-vertex
extensions of the smaller representatives. This module proves the soundness
of that method without trusting the source of the representatives or of the
permutation witnesses.
-/

namespace FiniteFlagAlgebra.Flag7Catalog

open Finset
open scoped BigOperators

/-- A labeled Boolean adjacency table. -/
abbrev Graph (n : ℕ) := Fin n → Fin n → Bool

/-- Simple undirected adjacency. -/
def Simple {n : ℕ} (G : Graph n) : Prop :=
  (∀ i, G i i = false) ∧ (∀ i j, G i j = G j i)

/-- No three positions form a triangle (the positions need not be distinct). -/
def TriangleFree {n : ℕ} (G : Graph n) : Prop :=
  ∀ i j k, G i j = true → G i k = true → G j k = false

/-- Labeled isomorphism with an explicit permutation. -/
def Iso {n : ℕ} (G H : Graph n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j, G i j = H (σ i) (σ j)

/-- Catalog coverage does not presume that the entries are distinct or that
an external graph generator is complete. -/
def Covers {n m : ℕ} (catalog : Fin m → Graph n) : Prop :=
  ∀ G : Graph n, Simple G → TriangleFree G → ∃ i, Iso G (catalog i)

/-- Delete the last position. -/
def initial {n : ℕ} (G : Graph (n + 1)) : Graph n :=
  fun i j => G i.castSucc j.castSucc

/-- Add a last position with a prescribed neighborhood. -/
def extend {n : ℕ} (G : Graph n) (adj : Fin n → Bool) : Graph (n + 1) :=
  fun i j => Fin.lastCases
    (Fin.lastCases false (fun j => adj j) j)
    (fun i => Fin.lastCases (adj i) (fun j => G i j) j) i

@[simp] theorem extend_initial_initial {n : ℕ} (G : Graph n) (adj : Fin n → Bool)
    (i j : Fin n) : extend G adj i.castSucc j.castSucc = G i j := by
  simp [extend]

@[simp] theorem extend_initial_last {n : ℕ} (G : Graph n) (adj : Fin n → Bool)
    (i : Fin n) : extend G adj i.castSucc (Fin.last n) = adj i := by
  simp [extend]

@[simp] theorem extend_last_initial {n : ℕ} (G : Graph n) (adj : Fin n → Bool)
    (i : Fin n) : extend G adj (Fin.last n) i.castSucc = adj i := by
  simp [extend]

@[simp] theorem extend_last_last {n : ℕ} (G : Graph n) (adj : Fin n → Bool) :
    extend G adj (Fin.last n) (Fin.last n) = false := by
  simp [extend]

/-- An independent root subset is a legitimate neighborhood of a new vertex. -/
def Independent {n : ℕ} (G : Graph n) (adj : Fin n → Bool) : Prop :=
  ∀ i j, adj i = true → adj j = true → G i j = false

/-- Lift a root permutation while fixing the last position. -/
def liftPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin 1))).trans finSumFinEquiv)

@[simp] theorem liftPerm_initial {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPerm σ i.castSucc = (σ i).castSucc := by
  change finSumFinEquiv ((Equiv.sumCongr σ (Equiv.refl (Fin 1)))
      (finSumFinEquiv.symm (Fin.castAdd 1 i))) = Fin.castAdd 1 (σ i)
  simp only [finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
    finSumFinEquiv_apply_left]

@[simp] theorem liftPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPerm σ (Fin.last n) = Fin.last n := by
  change finSumFinEquiv ((Equiv.sumCongr σ (Equiv.refl (Fin 1)))
      (finSumFinEquiv.symm (Fin.natAdd n (0 : Fin 1)))) = Fin.natAdd n (0 : Fin 1)
  simp only [finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    Equiv.refl_apply, finSumFinEquiv_apply_right]

/-- Restriction preserves simplicity. -/
theorem initial_simple {n : ℕ} {G : Graph (n + 1)} (hs : Simple G) : Simple (initial G) :=
  ⟨fun i => hs.1 _, fun i j => hs.2 _ _⟩

/-- Restriction preserves triangle-freeness. -/
theorem initial_triangleFree {n : ℕ} {G : Graph (n + 1)} (ht : TriangleFree G) :
    TriangleFree (initial G) := fun i j k => ht _ _ _

/-- The image of the deleted vertex's neighborhood in a root representative. -/
def transportedNeighborhood {n : ℕ} (G : Graph (n + 1)) (σ : Equiv.Perm (Fin n)) : Fin n → Bool :=
  fun i => G (σ.symm i).castSucc (Fin.last n)

/-- A triangle-free graph gives an independent transported neighborhood. -/
theorem transported_independent {n : ℕ} (G : Graph (n + 1)) (H : Graph n)
    (hs : Simple G) (ht : TriangleFree G) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j, initial G i j = H (σ i) (σ j)) :
    Independent H (transportedNeighborhood G σ) := by
  intro i j hi hj
  have hi' : G (Fin.last n) (σ.symm i).castSucc = true := by
    rw [hs.2]
    exact hi
  have hj' : G (Fin.last n) (σ.symm j).castSucc = true := by
    rw [hs.2]
    exact hj
  have h := ht (Fin.last n) (σ.symm i).castSucc (σ.symm j).castSucc hi' hj'
  have he := hσ (σ.symm i) (σ.symm j)
  simp only [Equiv.apply_symm_apply] at he
  exact he.symm ▸ h

/-- Relabeling the old vertices of the extension reconstructs the entire
original labeled graph, including both orientations and the diagonal. -/
theorem iso_transported_extension {n : ℕ} (G : Graph (n + 1)) (H : Graph n)
    (hs : Simple G) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j, initial G i j = H (σ i) (σ j)) :
    Iso G (extend H (transportedNeighborhood G σ)) := by
  refine ⟨liftPerm σ, ?_⟩
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [liftPerm_last, extend_last_last] using hs.1 (Fin.last n)
    · rw [liftPerm_last, liftPerm_initial, extend_last_initial, hs.2]
      simp [transportedNeighborhood]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [liftPerm_initial, liftPerm_last, extend_initial_last]
      simp [transportedNeighborhood]
    · simpa only [liftPerm_initial, extend_initial_initial, initial] using hσ i j

/-- Isomorphisms compose. -/
theorem iso_trans {n : ℕ} {G H K : Graph n} (a : Iso G H) (b : Iso H K) : Iso G K := by
  obtain ⟨σ, hσ⟩ := a
  obtain ⟨τ, hτ⟩ := b
  refine ⟨σ.trans τ, ?_⟩
  intro i j
  rw [hσ, hτ]
  rfl

/-- Generic catalog induction step. The finite extension checks are the only
certificate-specific input. -/
theorem covers_step {n m k : ℕ} {small : Fin m → Graph n} {large : Fin k → Graph (n + 1)}
    (hc : Covers small)
    (hext : ∀ i adj, Independent (small i) adj → ∃ j, Iso (extend (small i) adj) (large j)) :
    Covers large := by
  intro G hs ht
  obtain ⟨i, σ, hσ⟩ := hc (initial G) (initial_simple hs) (initial_triangleFree ht)
  let adj := transportedNeighborhood G σ
  have ha : Independent (small i) adj := transported_independent G (small i) hs ht σ hσ
  obtain ⟨j, hj⟩ := hext i adj ha
  exact ⟨j, iso_trans (iso_transported_extension G (small i) hs σ hσ) hj⟩

/-- Lexicographic index of `(i,j)` among unordered pairs, for `i < j`. -/
def edgeIndex (n i j : ℕ) : ℕ := i * (2*n - i - 1) / 2 + (j - i - 1)

/-- A code using precisely the lexicographic unordered-pair convention. -/
def graphOfCode (n code : ℕ) : Graph n := fun i j =>
  if i < j then code.testBit (edgeIndex n i.val j.val)
  else if j < i then code.testBit (edgeIndex n j.val i.val) else false

/-- Codes always decode to simple graphs; no catalog assumption is needed. -/
theorem graphOfCode_simple (n code : ℕ) : Simple (graphOfCode n code) := by
  constructor
  · intro i
    simp [graphOfCode]
  · intro i j
    unfold graphOfCode
    by_cases hij : i < j
    · have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
      simp [hij, hji]
    · by_cases hji : j < i
      · simp [hij, hji]
      · have h : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
        subst j
        simp

/-- Boolean graph equality after relabeling; a finite check of all edge and
nonedge positions, including diagonals. -/
def isoCheck {n : ℕ} (G H : Graph n) (σ : Equiv.Perm (Fin n)) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => (G i j == H (σ i) (σ j))

/-- The Boolean checker really supplies a graph isomorphism. -/
theorem isoCheck_sound {n : ℕ} (G H : Graph n) (σ : Equiv.Perm (Fin n))
    (h : isoCheck G H σ = true) : Iso G H := by
  refine ⟨σ, ?_⟩
  intro i j
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  have hj := (List.all_eq_true.mp hi) j (List.mem_finRange j)
  exact of_decide_eq_true hj

/-- Boolean independence test for a proposed neighborhood. -/
def independentCheck {n : ℕ} (G : Graph n) (adj : Fin n → Bool) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => !(adj i) || !(adj j) || !(G i j)

/-- Every genuinely independent neighborhood passes the Boolean checker. -/
theorem independentCheck_complete {n : ℕ} (G : Graph n) (adj : Fin n → Bool)
    (h : Independent G adj) : independentCheck G adj = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro j hj
  by_cases ha : adj i = true <;> by_cases hb : adj j = true
  · have he := h i j ha hb
    simp [ha, hb, he]
  · simp [ha, hb, Bool.eq_false_iff.mpr hb]
  · simp [ha, hb, Bool.eq_false_iff.mpr ha]
  · simp [Bool.eq_false_iff.mpr ha, Bool.eq_false_iff.mpr hb]

/-- A finite table may store a permutation as a product of transpositions.
This always constructs a true permutation; no bijectivity claim is trusted. -/
def swapPerm (n : ℕ) (swaps : List (ℕ × ℕ)) : Equiv.Perm (Fin (n+1)) :=
  swaps.foldl (fun σ p =>
    (Equiv.swap ⟨p.1 % (n+1), Nat.mod_lt _ (by omega)⟩
      ⟨p.2 % (n+1), Nat.mod_lt _ (by omega)⟩).trans σ) (Equiv.refl _)

/-- Neighbor sets are encoded in root-index bit order. -/
def neighborhoodCode {n : ℕ} (adj : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if adj i then 2^i.val else 0

/-- The untrusted data in one extension-table cell. -/
abbrev Witness := ℕ × List (ℕ × ℕ)

/-- Check a proposed extension witness, but only when the neighborhood is
independent. The index is reduced modulo the catalog size, so it always
constructs a genuine index even if the untrusted data are malformed. -/
def extensionCheck {n k : ℕ} (hk : 0 < k) (large : Fin k → Graph (n+1))
    (G : Graph n) (adj : Fin n → Bool) (w : Witness) : Bool :=
  if independentCheck G adj then
    isoCheck (extend G adj) (large ⟨w.1 % k, Nat.mod_lt _ hk⟩) (swapPerm n w.2)
  else true

/-- A successful Boolean check supplies the existential extension witness. -/
theorem extensionCheck_sound {n k : ℕ} (hk : 0 < k) (large : Fin k → Graph (n+1))
    (G : Graph n) (adj : Fin n → Bool) (w : Witness)
    (hind : Independent G adj) (h : extensionCheck hk large G adj w = true) :
    ∃ j, Iso (extend G adj) (large j) := by
  have hi := independentCheck_complete G adj hind
  simp only [extensionCheck, hi, Bool.true_eq, ↓reduceIte] at h
  exact ⟨⟨w.1 % k, Nat.mod_lt _ hk⟩, isoCheck_sound _ _ _ h⟩

end FiniteFlagAlgebra.Flag7Catalog
