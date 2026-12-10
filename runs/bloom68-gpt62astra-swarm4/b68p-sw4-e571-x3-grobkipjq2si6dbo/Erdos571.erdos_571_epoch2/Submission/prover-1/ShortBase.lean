import Submission.ShortTemplate
import Submission.TreeCount
import Submission.NCDigits

/-!
# The base pair `(2, 2)` for short templates

There is one root, at the end of a path of length two. In the `t`-th rooted
power the `t` paths meet only at that root. Numbering the root first and then
the two vertices on each leg gives a greedy embedding order for the whole
power (not just for one petal).
-/

namespace Erdos571.ShortBase

open Filter SimpleGraph

/-- `inl 0` (root) — `inr 0` (middle) — `inr 1` (tip). -/
def T : SimpleGraph (Fin 1 ⊕ Fin 2) := starGraph (.inr 0)

/-- Only the middle vertex is on the `true` side. -/
def side (v : Fin 1 ⊕ Fin 2) : Bool := decide (v = .inr 0)

theorem adj_iff {u v : Fin 1 ⊕ Fin 2} : T.Adj u v ↔
    (u = .inl 0 ∧ v = .inr 0) ∨ (u = .inr 0 ∧ v = .inl 0) ∨
    (u = .inr 0 ∧ v = .inr 1) ∨ (u = .inr 1 ∧ v = .inr 0) := by
  unfold T
  decide +revert

theorem side_proper ⦃u v⦄ (huv : T.Adj u v) : side u ≠ side v := by
  rcases adj_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem side_private_surjective : Function.Surjective (fun v : Fin 2 => side (.inr v)) := by
  rintro (_ | _)
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

theorem noIsolates (u : Fin 1 ⊕ Fin 2) : ∃ v, T.Adj u v := by
  unfold T
  decide +revert

theorem noRootEdges (x y : Fin 1) : ¬ T.Adj (.inl x) (.inl y) := by simp [T]

theorem edgeCard : Nat.card T.edgeSet = 2 := by
  have h := (isTree_iff_connected_and_card.mp (isTree_starGraph (.inr 0 : Fin 1 ⊕ Fin 2))).2
  change Nat.card T.edgeSet + 1 = Nat.card (Fin 1 ⊕ Fin 2) at h
  simp only [Nat.card_sum, Nat.card_fin] at h
  omega

/-- The common root reaches the middle and tip of every leg. There are `2t`
edges and `2t + 1` vertices, so the entire power is a tree, even for `t = 0`. -/
theorem power_isTree (t : ℕ) : (rootedPower T t).IsTree := by
  apply isTree_iff_connected_and_card.mpr
  constructor
  · apply (connected_iff_exists_forall_reachable _).2
    refine ⟨.inl 0, ?_⟩
    rintro (x | ⟨i, j⟩)
    · rw [Subsingleton.elim x (0 : Fin 1)]
    · have hm : (rootedPower T t).Adj (.inl 0) (.inr (i, 0)) :=
        (rootedPower_adj T).2 ⟨i, .inl 0, .inr 0, adj_iff.mpr (Or.inl ⟨rfl, rfl⟩), rfl, rfl⟩
      have ht : (rootedPower T t).Adj (.inr (i, 0)) (.inr (i, 1)) :=
        (rootedPower_adj T).2 ⟨i, .inr 0, .inr 1, adj_iff.mpr (by simp), rfl, rfl⟩
      fin_cases j
      · exact hm.reachable
      · exact hm.reachable.trans ht.reachable
  · rw [rootedPower_edgeCard T t noRootEdges, edgeCard]
    simp only [PetalV, Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.add_comm]

/-- Labels: `0` for the root, `2i+1` for middle `i`, `2i+2` for tip `i`. -/
private def numbering (t : ℕ) : PetalV 1 2 t ≃ Fin (t * 2 + 1) :=
  ((Equiv.sumCongr (Equiv.refl (Fin 1)) finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (Nat.add_comm 1 (t * 2)))

private def parent {t : ℕ} : PetalV 1 2 t → PetalV 1 2 t
  | .inl r => .inl r
  | .inr (i, j) => if j = 0 then .inl 0 else .inr (i, 0)

private theorem earlier_eq_parent {t : ℕ} {x y : PetalV 1 2 t}
    (hadj : (rootedPower T t).Adj x y) (hlt : numbering t y < numbering t x) :
    y = parent x := by
  obtain ⟨i, u, v, huv, rfl, rfl⟩ := (rootedPower_adj T).mp hadj
  rcases adj_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change 1 + (0 + 2 * i.val) < 0 at hlt
    omega
  · rfl
  · change 1 + (1 + 2 * i.val) < 1 + (0 + 2 * i.val) at hlt
    omega
  · rfl

private noncomputable def numbered (t : ℕ) : SimpleGraph (Fin (t * 2 + 1)) :=
  (rootedPower T t).comap (numbering t).symm

private theorem numbered_prior (t : ℕ) : TreeCount.PriorForest (numbered t) := by
  intro x y z hy hz hxy hxz
  apply (numbering t).symm.injective
  exact (earlier_eq_parent hxy (by simpa using hy)).trans
    (earlier_eq_parent hxz (by simpa using hz)).symm

/-- A host with more than `(1 + 2t)n` edges contains the entire `t`-legged
tree. The greedy count is applied to this full tree with one root and one
requested embedding; it does not assume that separate copies have disjoint
private vertices. -/
theorem power_extremal_le (t n : ℕ) :
    extremalNumber n (rootedPower T t) ≤ (1 + t * 2) * n := by
  classical
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hfree
  by_contra! he
  obtain ⟨fs, _⟩ := TreeCount.manyAtRoots_of_edges (m := 1) (r := 0) (p := 1)
    (numbered t) (numbered_prior t) (fun _ => 0) G he (by simp)
  exact hfree ⟨(fs 0).comp (Iso.comap (numbering t).symm (rootedPower T t)).symm.toCopy⟩

/-- Each fixed power has extremal number `O(n)`. -/
theorem power_upper_linear (t : ℕ) :
    Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n (rootedPower T t) : ℝ))
      (fun n : ℕ => (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨((1 + t * 2 : ℕ) : ℝ),
    Filter.Eventually.of_forall fun n => ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  exact_mod_cast power_extremal_le t n

/-- The exact-count upper witness used in the short-template digit induction. -/
def UpperWitness (a b : ℕ) : Prop :=
  ∃ r : ℕ, ∃ H : SimpleGraph (Fin r ⊕ Fin a), ∃ c : Fin r ⊕ Fin a → Bool,
    (∀ ⦃u v⦄, H.Adj u v → c u ≠ c v) ∧
    Function.Surjective (fun v : Fin a => c (.inr v)) ∧
    (∀ u, ∃ v, H.Adj u v) ∧ (∀ x y : Fin r, ¬ H.Adj (.inl x) (.inl y)) ∧
    Nat.card H.edgeSet = b ∧ ∀ t : ℕ, 0 < t →
      Asymptotics.IsBigO atTop (fun n : ℕ => (extremalNumber n (rootedPower H t) : ℝ))
        (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b))

/-- Base case for `Erdos571.Reduction.of_nc_digits_two`. -/
theorem base : UpperWitness 2 2 := by
  refine ⟨1, T, side, side_proper, side_private_surjective, noIsolates, noRootEdges, edgeCard, ?_⟩
  intro t _
  simpa only [show 2 - ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    using power_upper_linear t

end Erdos571.ShortBase
