import Submission.E66Cycle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# Counting labelings by ordered determination

`nextValues S read t x` counts *distinct observations*, not completions, after fixing the
observations before `t` to those of `x`. If the full observations distinguish elements of `S`,
`ncard_le_prod_of_ordered` multiplies the per-step bounds. There is no independence assumption.

* `ncard_solutions_le_list_prod` and `ncard_solutions_le_block_prod` handle pinned dependent
  assignments. The matrix and cycle block lemmas use the field bounds from `E66Cycle`.
* `ncard_solutions_le_link_prod` propagates from a pinned or earlier vertex at each step.
  `ncard_pathLabels_le_prod` and `ncard_linkPath_le_pow` specialize to paths.
* `ncard_cutPathLabels_eq_mul` splits a doubly anchored path at a deleted edge;
  `ncard_cutPathLabels_le_pow` charges one factor for every *remaining* edge.
* `inter_eq_of_cycle_matchings` rules out promoted x-vertices on alternating cycles.
-/

namespace E66LinkCount

open scoped BigOperators

variable {α β : Type*}

/-- Partition `S` by `f`. Only the nonempty fibers require a bound. -/
theorem ncard_le_image_mul_fiber (S : Set α) (f : α → β) (N : ℕ)
    (h : ∀ b ∈ f '' S, {x ∈ S | f x = b}.ncard ≤ N) (hS : S.Finite := by toFinite_tac) :
    S.ncard ≤ (f '' S).ncard * N := by
  classical
  rw [Set.ncard_eq_toFinset_card S hS, Set.ncard_eq_toFinset_card _ (hS.image f),
    Set.Finite.toFinset_image f hS, Nat.mul_comm]
  apply Finset.card_le_mul_card_image
  intro b hb
  have he : hS.toFinset.filter (fun x ↦ f x = b) = (hS.sep (fun x ↦ f x = b)).toFinset := by
    ext; simp
  rw [he, ← Set.ncard_eq_toFinset_card _ (hS.sep _)]
  exact h b (by simpa using hb)

section Ordered

variable {n : ℕ} {D : Fin n → Type*}

/-- The possible observations at `t` among solutions having the same earlier readings as `x`. -/
def nextValues (S : Set α) (read : (i : Fin n) → α → D i) (t : Fin n) (x : α) : Set (D t) :=
  read t '' {y ∈ S | ∀ j < t, read j y = read j x}

/-- To bound the actual next values, one may use any finite candidate superset `C`.
Soundness is required for *all* completions of the same history. -/
theorem nextValues_ncard_le {S : Set α} {read : (i : Fin n) → α → D i} {t : Fin n} {x : α}
    {C : Set (D t)} {b : ℕ} (hC : C.ncard ≤ b)
    (h : ∀ y ∈ S, (∀ j < t, read j y = read j x) → read t y ∈ C)
    (hfin : C.Finite := by toFinite_tac) : (nextValues S read t x).ncard ≤ b := by
  apply (Set.ncard_le_ncard (t := C) _ hfin).trans hC
  rintro _ ⟨y, ⟨hy, hp⟩, rfl⟩
  exact h y hy hp

/-- Ordered determination with heterogeneous observations and nonuniform branching.
The separation hypothesis is only on `S`; coordinates omitted from the schedule may already
be determined. No positive bounds, inhabitants of the value types, or realizability assumption
are needed. -/
theorem ncard_le_prod_of_ordered (S : Set α) (read : (i : Fin n) → α → D i) (B : Fin n → ℕ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, (∀ i, read i x = read i y) → x = y)
    (hstep : ∀ t, ∀ x ∈ S, (nextValues S read t x).ncard ≤ B t)
    (hS : S.Finite := by toFinite_tac) : S.ncard ≤ ∏ i, B i := by
  induction n generalizing S with
  | zero =>
    apply (Set.ncard_le_one hS).2
    exact fun x hx y hy ↦ hsep x hx y hy (fun i ↦ i.elim0)
  | succ n ih =>
    obtain hEmpty | ⟨x₀, hx₀⟩ := S.eq_empty_or_nonempty
    · simp [hEmpty]
    have h₀ : (read 0 '' S).ncard ≤ B 0 := by simpa [nextValues] using hstep 0 x₀ hx₀
    rw [Fin.prod_univ_succ]
    apply (ncard_le_image_mul_fiber S (read 0) (∏ j : Fin n, B j.succ) ?_ hS).trans
      (Nat.mul_le_mul_right _ h₀)
    intro a _
    apply ih (S := {y ∈ S | read 0 y = a}) (read := fun j ↦ read j.succ)
      (hS := hS.sep _)
    · intro x hx y hy hp
      exact hsep x hx.1 y hy.1 (Fin.cases (hx.2.trans hy.2.symm) hp)
    · intro t x hx
      apply (Set.ncard_le_ncard (t := nextValues S read t.succ x) ?_
        ((hS.sep _).image _)).trans (hstep t.succ x hx.1)
      rintro _ ⟨y, ⟨hy, hp⟩, rfl⟩
      refine ⟨y, ⟨hy.1, ?_⟩, rfl⟩
      exact Fin.cases (fun _ ↦ hy.2.trans hx.2.symm)
        (fun j hj ↦ hp j (Fin.succ_lt_succ_iff.mp hj))

/-- Uniform version, including the empty schedule (`0 ^ 0 = 1`). -/
theorem ncard_le_pow_of_ordered (S : Set α) (read : (i : Fin n) → α → D i) (B : ℕ)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, (∀ i, read i x = read i y) → x = y)
    (hstep : ∀ t, ∀ x ∈ S, (nextValues S read t x).ncard ≤ B)
    (hS : S.Finite := by toFinite_tac) : S.ncard ≤ B ^ n := by
  simpa using ncard_le_prod_of_ordered S read (fun _ ↦ B) hsep hstep hS

end Ordered

/-- Count via component solution sets. An injection of global solutions into the product
suffices, even with additional cross-component constraints; independence would only be needed
for equality. The component index need not be ordered. -/
theorem ncard_le_component_prod {J : Type*} [Fintype J] {D : J → Type*} [∀ j, Finite (D j)]
    (S : Set α) (part : (j : J) → α → D j) (allowed : (j : J) → Set (D j))
    (hpart : ∀ j, Set.MapsTo (part j) S (allowed j))
    (hsep : ∀ x ∈ S, ∀ y ∈ S, (∀ j, part j x = part j y) → x = y) :
    S.ncard ≤ ∏ j, (allowed j).ncard := by
  let f (x : S) (j : J) : allowed j := ⟨part j x.val, hpart j x.property⟩
  have hf : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (hsep _ x.property _ y.property fun j ↦ congrArg Subtype.val (congrFun hxy j))
  simpa only [Nat.card_pi, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective f hf

section Assignments

variable {V : Type*} {A : V → Type*}

/-- Solutions of arbitrary global constraints in the fiber of the given partial labeling.
`pin` is defined only on `fixed`, so need not extend to any full assignment. -/
def solutions (Req : ((v : V) → A v) → Prop) (fixed : Set V) (pin : (v : fixed) → A v.val) :
    Set ((v : V) → A v) := {x | Req x ∧ ∀ v : fixed, x v.val = pin v}

/-- Reindexing is injective on a fiber as soon as every unpinned vertex is visited. -/
theorem reindex_injOn_solutions {J : Type*} (Req : ((v : V) → A v) → Prop)
    (fixed : Set V) (pin : (v : fixed) → A v.val) (v : J → V)
    (hcover : ∀ u, u ∈ fixed ∨ u ∈ Set.range v) :
    Set.InjOn (fun (x : (u : V) → A u) j ↦ x (v j)) (solutions Req fixed pin) := by
  intro x hx y hy hxy
  funext u
  obtain hu | ⟨i, rfl⟩ := hcover u
  · exact (hx.2 ⟨u, hu⟩).trans (hy.2 ⟨u, hu⟩).symm
  · exact congrFun hxy i

/-- Read one block (a cycle, component, or singleton) as one dependent tuple. -/
def blockRead (g : Set V) (x : (v : V) → A v) : (v : g) → A v.val := fun v ↦ x v.val

variable [Finite V] [∀ v, Finite (A v)]

/-- List order on actual variables. The list need only cover the non-fixed variables;
repetitions are harmless. Each bound is conditioned on the earlier entries of this very list. -/
theorem ncard_solutions_le_list_prod (Req : ((v : V) → A v) → Prop)
    (fixed : Set V) (pin : (v : fixed) → A v.val) (order : List V) (B : V → ℕ)
    (hcover : ∀ v, v ∈ fixed ∨ v ∈ order)
    (hstep : ∀ t : Fin order.length, ∀ x ∈ solutions Req fixed pin,
      (nextValues (solutions Req fixed pin) (fun j y ↦ y order[j.val]) t x).ncard ≤ B order[t.val]) :
    (solutions Req fixed pin).ncard ≤ (order.map B).prod := by
  rw [← Fin.prod_univ_fun_getElem]
  refine ncard_le_prod_of_ordered _ (fun j y ↦ y order[j.val]) _ ?_ hstep
  intro x hx y hy hp
  funext v
  rcases hcover v with hv | hv
  · exact (hx.2 ⟨v, hv⟩).trans (hy.2 ⟨v, hv⟩).symm
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hp ⟨j, hj⟩

/-- Grouped schedule: each `block t` costs its number of possible *whole tuples*, not a
product of bounds for its individual fields. Blocks may overlap or depend through `Req`.
This permits mixing whole solved cycles with single steps of path propagation. -/
theorem ncard_solutions_le_block_prod {n : ℕ} (Req : ((v : V) → A v) → Prop)
    (fixed : Set V) (pin : (v : fixed) → A v.val) (block : Fin n → Set V) (B : Fin n → ℕ)
    (hcover : ∀ v, v ∈ fixed ∨ ∃ t, v ∈ block t)
    (hstep : ∀ t, ∀ x ∈ solutions Req fixed pin,
      (nextValues (solutions Req fixed pin) (fun j ↦ blockRead (block j)) t x).ncard ≤ B t) :
    (solutions Req fixed pin).ncard ≤ ∏ t, B t := by
  apply ncard_le_prod_of_ordered _ (fun j ↦ blockRead (block j)) _ _ hstep
  intro x hx y hy hp
  funext v
  rcases hcover v with hv | ⟨t, hv⟩
  · exact (hx.2 ⟨v, hv⟩).trans (hy.2 ⟨v, hv⟩).symm
  · exact congrFun (hp t) ⟨v, hv⟩

end Assignments

section FieldBlock

variable {I K : Type*} [Fintype I] [Field K] [Fintype K]

/-- Reveal a vector of field inputs as a single step. A nonsingular leading matrix costs at
most `2 ^ card I`; `N` counts the remaining possibilities *per fixed vector*. -/
theorem ncard_le_matrix_block_mul [DecidableEq I] (S : Set α) (u : α → I → K)
    (M L : Matrix I I K) (c : I → K) (hM : M.det ≠ 0)
    (heq : ∀ x ∈ S, M.mulVec (fun i ↦ u x i ^ 2) = c + L.mulVec (u x))
    (N : ℕ) (hrest : ∀ z ∈ u '' S, {x ∈ S | u x = z}.ncard ≤ N) (hS : S.Finite := by toFinite_tac) :
    S.ncard ≤ 2 ^ Fintype.card I * N := by
  refine (ncard_le_image_mul_fiber S u N hrest hS).trans (Nat.mul_le_mul_right _ ?_)
  apply E66Cycle.ncard_le_of_matrix _ M L c hM
  rintro _ ⟨x, hx, rfl⟩
  exact heq x hx

/-- Cyclic parabola specialization of grouped revelation. The product nondegeneracy is charged
once per cycle, and the cardinal bound does not depend on the field size. -/
theorem ncard_le_cycle_block_mul (S : Set α) (u : α → I → K) (σ : Equiv.Perm I)
    (a b X Y : I → K) (hσ : σ.IsCycleOn Set.univ)
    (hdet : (∏ i, b i) ≠ (-1 : K) ^ Fintype.card I * ∏ i, a i)
    (heq : ∀ x ∈ S, ∀ i, u x i ^ 2 / a i + (X (σ i) - u x (σ i)) ^ 2 / b (σ i) = Y i)
    (N : ℕ) (hrest : ∀ z ∈ u '' S, {x ∈ S | u x = z}.ncard ≤ N) (hS : S.Finite := by toFinite_tac) :
    S.ncard ≤ 2 ^ Fintype.card I * N := by
  refine (ncard_le_image_mul_fiber S u N hrest hS).trans (Nat.mul_le_mul_right _ ?_)
  apply E66Cycle.ncard_le_of_cycle _ σ a b X Y hσ hdet
  rintro _ ⟨x, hx, rfl⟩
  exact heq x hx

end FieldBlock

section Path

/-- Degree in the direction in which an edge is used. For an inverse step with native
relation `Q : W → U → Prop`, this is `OutDegreeLE (fun u w ↦ Q w u) b`, a *column* bound. -/
def OutDegreeLE {U W : Type*} (R : U → W → Prop) (b : ℕ) : Prop :=
  ∀ u, {w | R u w}.ncard ≤ b

/-- Combine two native links into one compound-slot relation. This applies also to their
inverses by using the transposed relations for `R` and `S`. -/
theorem OutDegreeLE.prod {U U' W W' : Type*} {R : U → W → Prop} {S : U' → W' → Prop}
    {b c : ℕ} (hR : OutDegreeLE R b) (hS : OutDegreeLE S c) :
    OutDegreeLE (fun (u : U × U') (w : W × W') ↦ R u.1 w.1 ∧ S u.2 w.2) (b * c) := by
  intro u
  change ({w | R u.1 w} ×ˢ {w | S u.2 w}).ncard ≤ b * c
  rw [Set.ncard_prod]
  exact Nat.mul_le_mul (hR _) (hS _)

/-- A native relation oriented either way relative to the scan of a path. -/
inductive Link (U W : Type*) where
  | forward (R : U → W → Prop)
  | inverse (R : W → U → Prop)

/-- Both orientations have the same interface to the next step of the scan. -/
def Link.holds {U W : Type*} : Link U W → U → W → Prop
  | .forward R => R
  | .inverse R => fun u w ↦ R w u

@[simp] theorem outDegreeLE_forward {U W : Type*} (R : U → W → Prop) (b : ℕ) :
    OutDegreeLE (Link.forward R).holds b ↔ ∀ u, {w | R u w}.ncard ≤ b := Iff.rfl

@[simp] theorem outDegreeLE_inverse {U W : Type*} (R : W → U → Prop) (b : ℕ) :
    OutDegreeLE (Link.inverse R).holds b ↔ ∀ u, {w | R w u}.ncard ≤ b := Iff.rfl

/-- Graph propagation rule for a scheduled layout. To reveal `v t`, it suffices to exhibit
one link from `src t`, where `src t` is pinned or was visited earlier. Other constraints in
`Req` may couple the links arbitrarily. An inverse link charges its native *inverse* degree. -/
theorem ncard_solutions_le_link_prod {V : Type*} {A : V → Type*} [Finite V] [∀ u, Finite (A u)]
    {n : ℕ} (Req : ((u : V) → A u) → Prop) (fixed : Set V) (pin : (u : fixed) → A u.val)
    (v src : Fin n → V) (e : (t : Fin n) → Link (A (src t)) (A (v t))) (B : Fin n → ℕ)
    (hcover : ∀ u, u ∈ fixed ∨ u ∈ Set.range v)
    (hsrc : ∀ t, src t ∈ fixed ∨ ∃ j < t, v j = src t)
    (hlink : ∀ x ∈ solutions Req fixed pin, ∀ t, (e t).holds (x (src t)) (x (v t)))
    (hdeg : ∀ t, OutDegreeLE (e t).holds (B t)) : (solutions Req fixed pin).ncard ≤ ∏ t, B t := by
  refine ncard_le_prod_of_ordered _ (fun t x ↦ x (v t)) _ ?_ ?_
  · exact fun x hx y hy hp ↦ reindex_injOn_solutions _ _ _ _ hcover hx hy (funext hp)
  · intro t x hx
    apply nextValues_ncard_le (read := fun j (y : (u : V) → A u) ↦ y (v j))
      (t := t) (hdeg t (x (src t)))
    intro y hy hp
    have hs : y (src t) = x (src t) := by
      obtain hs | ⟨j, hj, he⟩ := hsrc t
      · exact (hy.2 ⟨_, hs⟩).trans (hx.2 ⟨_, hs⟩).symm
      · rw [← he]; exact hp j hj
    exact hs ▸ hlink y hy t

variable {k : ℕ} {D : Fin (k + 1) → Type*}

/-- Edge `i` connects positions `i` and `i+1`. The two label types can differ. -/
abbrev PathRel (D : Fin (k + 1) → Type*) := (i : Fin k) → D i.castSucc → D i.succ → Prop

/-- Path labelings in propagation order, with the initial label fixed. -/
def pathLabels (R : PathRel D) (a : D 0) : Set ((v : Fin (k + 1)) → D v) :=
  {x | x 0 = a ∧ ∀ i, R i (x i.castSucc) (x i.succ)}

variable [∀ i, Finite (D i)]

/-- The initial vertex costs nothing, then each step costs one *directed* degree bound. -/
theorem ncard_pathLabels_le_prod (R : PathRel D) (a : D 0) (B : Fin k → ℕ)
    (hdeg : ∀ i, OutDegreeLE (R i) (B i)) : (pathLabels R a).ncard ≤ ∏ i, B i := by
  refine ncard_le_prod_of_ordered _ (fun i x ↦ x i.succ) B ?_ ?_
  · intro x hx y hy h
    exact funext (Fin.cases (hx.1.trans hy.1.symm) h)
  · intro i x hx
    apply nextValues_ncard_le (read := fun j (y : (v : Fin (k + 1)) → D v) ↦ y j.succ)
      (t := i) (hdeg i (x i.castSucc))
    intro y hy hp
    have hbefore : ∀ v : Fin (k + 1), v < i.succ → y v = x v :=
      Fin.cases (fun _ ↦ hy.1.trans hx.1.symm) (fun j hj ↦ hp j (Fin.succ_lt_succ_iff.mp hj))
    change R i (x i.castSucc) (y i.succ)
    rw [← hbefore i.castSucc i.castSucc_lt_succ]
    exact hy.2 i

/-- Uniform bound `B^k` for `k` links, including `k = 0`. -/
theorem ncard_pathLabels_le_pow (R : PathRel D) (a : D 0) (B : ℕ)
    (hdeg : ∀ i, OutDegreeLE (R i) B) : (pathLabels R a).ncard ≤ B ^ k := by
  simpa using ncard_pathLabels_le_prod R a (fun _ ↦ B) hdeg

/-- In particular, old forward and new inverse relations may alternate in *any* pattern.
The two simp lemmas above reduce the hypotheses to native row and column bounds. -/
theorem ncard_linkPath_le_pow (edges : (i : Fin k) → Link (D i.castSucc) (D i.succ))
    (a : D 0) (B : ℕ) (hdeg : ∀ i, OutDegreeLE (edges i).holds B) :
    (pathLabels (fun i ↦ (edges i).holds) a).ncard ≤ B ^ k :=
  ncard_pathLabels_le_pow _ a B hdeg

/-- Reindex an actual vertex path `v 0, ..., v (Fin.last k)`. Vertices outside it may be
fixed, and repeated vertices impose extra constraints, not extra choices. -/
theorem ncard_solutions_le_path_prod {V : Type*} {A : V → Type*} [∀ v, Finite (A v)]
    (Req : ((u : V) → A u) → Prop) (fixed : Set V) (pin : (u : fixed) → A u.val)
    (v : Fin (k + 1) → V) (R : PathRel (fun i ↦ A (v i))) (a : A (v 0)) (B : Fin k → ℕ)
    (hcover : ∀ u, u ∈ fixed ∨ u ∈ Set.range v)
    (hpath : ∀ x ∈ solutions Req fixed pin, (fun i ↦ x (v i)) ∈ pathLabels R a)
    (hdeg : ∀ i, OutDegreeLE (R i) (B i)) : (solutions Req fixed pin).ncard ≤ ∏ i, B i := by
  exact (Set.ncard_le_ncard_of_injOn _ hpath (reindex_injOn_solutions _ _ _ _ hcover)).trans
    (ncard_pathLabels_le_prod R a B hdeg)

end Path

section CutPath

variable {k : ℕ} {D : Fin (k + 1) → Type*}

/-- The same edges in their physical order, but now the *last* vertex is fixed. -/
def pathLabelsTo (R : PathRel D) (z : D (Fin.last k)) : Set ((v : Fin (k + 1)) → D v) :=
  {x | x (Fin.last k) = z ∧ ∀ i, R i (x i.castSucc) (x i.succ)}

/-- Scan from right to left, using only the column bounds. `Fin.rev` reverses the order of
revelation, not the native relation or its label types. -/
theorem ncard_pathLabelsTo_le_prod [∀ i, Finite (D i)] (R : PathRel D) (z : D (Fin.last k))
    (B : Fin k → ℕ) (hdeg : ∀ i, OutDegreeLE (fun y x ↦ R i x y) (B i)) :
    (pathLabelsTo R z).ncard ≤ ∏ i, B i := by
  rw [← Fin.rev_bijective.prod_comp B]
  refine ncard_le_prod_of_ordered _ (fun j x ↦ x j.rev.castSucc) _ ?_ ?_
  · intro x hx y hy h
    refine funext (Fin.lastCases (hx.1.trans hy.1.symm) fun j ↦ ?_)
    obtain ⟨t, rfl⟩ := Fin.rev_surjective j
    exact h t
  · intro i x hx
    apply nextValues_ncard_le (read := fun j (y : (v : Fin (k + 1)) → D v) ↦ y j.rev.castSucc)
      (t := i) (hdeg i.rev (x i.rev.succ))
    intro y hy hp
    have hafter : ∀ v : Fin (k + 1), i.rev.castSucc < v → y v = x v := by
      refine Fin.lastCases (fun _ ↦ hy.1.trans hx.1.symm) (fun j hj ↦ ?_)
      obtain ⟨t, rfl⟩ := Fin.rev_surjective j
      exact hp t (Fin.rev_lt_rev.mp (show i.rev < t.rev from hj))
    change R i.rev (y i.rev.castSucc) (x i.rev.succ)
    rw [← hafter i.rev.succ i.rev.castSucc_lt_succ]
    exact hy.2 _

/-- Delete edge `cut` entirely, retaining the fixed labels at the two outer endpoints. -/
def cutPathLabels (R : PathRel D) (cut : Fin k) (a : D 0) (z : D (Fin.last k)) :
    Set ((v : Fin (k + 1)) → D v) :=
  {x | x 0 = a ∧ x (Fin.last k) = z ∧ ∀ i, i ≠ cut → R i (x i.castSucc) (x i.succ)}

private def splitLabels {m n : ℕ} (A : Fin (m + n) → Type*) :
    ((v : Fin (m + n)) → A v) ≃
      ((i : Fin m) → A (Fin.castAdd n i)) × ((j : Fin n) → A (Fin.natAdd m j)) :=
  (Equiv.piCongrLeft A finSumFinEquiv).symm.trans (Equiv.sumPiEquivProdPi _)

/-- Exact split at the monitor: `p` edges remain on the left and `q` on the right.
Restriction to the first `p+1` and last `q+1` vertices is a bijection onto the product
of the two anchored path solution sets. Either segment may have length zero. -/
theorem ncard_cutPathLabels_eq_mul {p q : ℕ} {A : Fin (p + 1 + q + 1) → Type*}
    (R : PathRel A) (a : A 0) (z : A (Fin.last (p + 1 + q))) :
    (cutPathLabels R (Fin.castAdd q (Fin.last p)) a z).ncard =
      (pathLabels (D := fun j ↦ A (Fin.castAdd (q + 1) j))
        (fun i ↦ R (Fin.castAdd q i.castSucc)) a).ncard *
      (pathLabelsTo (D := fun j ↦ A (Fin.natAdd (p + 1) j))
        (fun i ↦ R (Fin.natAdd (p + 1) i)) z).ncard := by
  rw [← Set.ncard_prod]
  apply Set.ncard_congr' ((splitLabels (m := p + 1) (n := q + 1) A).subtypeEquiv ?_)
  intro x
  constructor
  · rintro ⟨ha, hz, h⟩
    refine ⟨⟨ha, fun i ↦ h _ (fun he ↦ i.castSucc_ne_last (Fin.castAdd_inj.mp he))⟩,
      ⟨hz, fun i ↦ h _ ?_⟩⟩
    intro he
    have hv := congrArg Fin.val he
    change p + 1 + i.val = p at hv
    omega
  · rintro ⟨⟨ha, hl⟩, ⟨hz, hr⟩⟩
    refine ⟨ha, hz, Fin.addCases (fun i ↦ ?_) (fun i _ ↦ hr i)⟩
    exact Fin.lastCases (fun h ↦ (h rfl).elim) (fun j _ ↦ hl j) i

/-- Nonuniform cut bound: all factors except the removed edge occur, in the appropriate
propagation direction on each side. -/
theorem ncard_cutPathLabels_le_prod [∀ i, Finite (D i)] (R : PathRel D) (cut : Fin k)
    (a : D 0) (z : D (Fin.last k)) (B : Fin k → ℕ)
    (hl : ∀ i < cut, OutDegreeLE (R i) (B i))
    (hr : ∀ i > cut, OutDegreeLE (fun y x ↦ R i x y) (B i)) :
    (cutPathLabels R cut a z).ncard ≤ ∏ i ∈ Finset.univ.erase cut, B i := by
  obtain ⟨p, hp⟩ := cut
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  let c := Fin.castAdd q (Fin.last p)
  have hL (i : Fin p) : Fin.castAdd q i.castSucc < c := i.isLt
  have hR (i : Fin q) : c < Fin.natAdd (p + 1) i := show p < p + 1 + i.val by omega
  change (cutPathLabels R c a z).ncard ≤ ∏ i ∈ Finset.univ.erase c, B i
  rw [ncard_cutPathLabels_eq_mul]
  refine (Nat.mul_le_mul
    (ncard_pathLabels_le_prod (k := p) (D := fun j ↦ D (Fin.castAdd (q + 1) j)) _ a _
      (fun i ↦ hl _ (hL i)))
    (ncard_pathLabelsTo_le_prod (k := q) (D := fun j ↦ D (Fin.natAdd (p + 1) j)) _ z _
      (fun i ↦ hr _ (hR i)))).trans_eq ?_
  have h := Finset.prod_update_of_mem (Finset.mem_univ c) B 1
  rw [one_mul, Finset.sdiff_singleton_eq_erase] at h
  rw [← h, Fin.prod_univ_add,
    Fin.prod_univ_castSucc (fun i ↦ Function.update B c 1 (Fin.castAdd q i))]
  simp only [Function.update_of_ne (hL _).ne _ _, Function.update_of_ne (hR _).ne' _ _,
    show Fin.castAdd q (Fin.last p) = c from rfl, Function.update_self, mul_one]

/-- With an arbitrary monitor removed, the count is at most `B ^ (k-1)`. The left part
uses row bounds, the right part uses column bounds, and there is **no** degree or constraint
hypothesis at the removed edge. -/
theorem ncard_cutPathLabels_le_pow [∀ i, Finite (D i)] (R : PathRel D) (cut : Fin k)
    (a : D 0) (z : D (Fin.last k)) (B : ℕ)
    (hl : ∀ i < cut, OutDegreeLE (R i) B)
    (hr : ∀ i > cut, OutDegreeLE (fun y x ↦ R i x y) B) :
    (cutPathLabels R cut a z).ncard ≤ B ^ (k - 1) := by
  simpa using ncard_cutPathLabels_le_prod R cut a z (fun _ ↦ B) hl hr

end CutPath

section Matching

variable {V : Type*} {Xo Xn C : Set V}

/-- On a closed component of a perfect matching, exactly half the vertices are x-vertices. -/
theorem twice_ncard_inter_of_bijOn {X : Set V} {f : V → V}
    (hm : Set.BijOn f (X ∩ C) (C \ X)) (hC : C.Finite := by toFinite_tac) :
    2 * (X ∩ C).ncard = C.ncard := by
  have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard C X hC
  rwa [Set.inter_comm C X, ← hm.ncard_eq, ← two_mul] at h

/-- Old and new matchings restricted to an alternating cycle have equal halves. Since the
x-side can only grow, not even one vertex on the cycle can change sides. `C` need only be
finite and matched internally by each matching; connectedness is unnecessary. -/
theorem inter_eq_of_cycle_bijOn {fo fn : V → V} (hsub : Xo ⊆ Xn)
    (ho : Set.BijOn fo (Xo ∩ C) (C \ Xo)) (hn : Set.BijOn fn (Xn ∩ C) (C \ Xn))
    (hC : C.Finite := by toFinite_tac) : Xo ∩ C = Xn ∩ C := by
  apply Set.eq_of_subset_of_ncard_le (s := Xo ∩ C) (t := Xn ∩ C)
    (fun _ h ↦ ⟨hsub h.1, h.2⟩) _ (hC.inter_of_right _)
  have h₁ := twice_ncard_inter_of_bijOn ho hC
  have h₂ := twice_ncard_inter_of_bijOn hn hC
  omega

/-- On `C`, the partial matching pairs exactly its x-vertices (source) with its other vertices.
`IsImage C C` expresses closure in both directions, but only on the matching's domain/range. -/
def PerfectOn (m : PartialEquiv V V) (C : Set V) : Prop :=
  m.IsImage C C ∧ m.target ∩ C = C \ m.source

theorem PerfectOn.bijOn {m : PartialEquiv V V} (h : PerfectOn m C) :
    Set.BijOn m (m.source ∩ C) (C \ m.source) := by
  rw [← h.2]
  exact h.1.restr.bijOn

/-- Applied to two abstract partial matchings on the slot layout. -/
theorem inter_eq_of_cycle_matchings (old new : PartialEquiv V V) (hsub : old.source ⊆ new.source)
    (ho : PerfectOn old C) (hn : PerfectOn new C) (hC : C.Finite := by toFinite_tac) :
    old.source ∩ C = new.source ∩ C := inter_eq_of_cycle_bijOn hsub ho.bijOn hn.bijOn hC

/-- A promoted vertex (for example a monitor's old y-endpoint) cannot lie on such a cycle. -/
theorem promoted_notMem_cycle (old new : PartialEquiv V V) (hsub : old.source ⊆ new.source)
    (ho : PerfectOn old C) (hn : PerfectOn new C) {v : V} (hv : v ∈ new.source \ old.source)
    (hC : C.Finite := by toFinite_tac) : v ∉ C := by
  intro hvC
  have h : v ∈ new.source ∩ C := ⟨hv.1, hvC⟩
  rw [← inter_eq_of_cycle_matchings old new hsub ho hn hC] at h
  exact hv.2 h.1

end Matching

end E66LinkCount
