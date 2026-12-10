import Submission.Algebraic.BCPlacements
import Submission.Algebraic.BCScale
import Submission.Algebraic.BCCounting

/-! # The lower bound for powers of balanced rooted trees

`Vertex r a = Fin r ⊕ Fin a`; `power T t` shares the first summand among `t`
copies and has disjoint remaining vertices. `=O` with the power of `n` on the
left is the usual extremal-number lower bound. No matching upper bound or
unconditional single-graph rational-exponent classification is asserted.
-/
namespace BC
open Filter Asymptotics SimpleGraph Finset Fintype
noncomputable section
open Classical

/-- A tagged point has at most two possible tags. If each scalar coordinate
of a set of tagged points has ≤ `D` values, the set has size ≤ `2*D^b`. -/
theorem tagged_count {b D : ℕ} {K I : Type} [DecidableEq K] [Fintype I] (y : I → Host b K)
    (hi : Function.Injective y) (hc : ∀ k, (univ.image (fun i ↦ coord (y i) k)).card ≤ D) :
    Fintype.card I ≤ 2*D^b := by
  let B k := univ.image (fun i ↦ coord (y i) k)
  let P := piFinset B
  have hP : P.card ≤ D^b := by
    calc P.card = ∏ k, (B k).card := card_piFinset _
         _ ≤ ∏ _ : Fin b, D := Finset.prod_le_prod' fun k _ ↦ hc k
         _ = _ := by simp
  have hm (i : I) : coord (y i) ∈ P := mem_piFinset.mpr fun k ↦ mem_image_of_mem _ (mem_univ i)
  have hsub : univ.image y ⊆ P.disjSum P := by
    rintro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    cases e : y i with
    | inl x => exact inl_mem_disjSum.mpr (by simpa [e,coord] using hm i)
    | inr x => exact inr_mem_disjSum.mpr (by simpa [e,coord] using hm i)
  have h := card_le_card hsub
  rw [card_image_of_injective _ hi, card_univ, card_disjSum] at h
  omega

/-- A bound on the marks of all anchored copies excludes a disjoint rooted
power. Only here do we select the forbidden multiplicity. -/
theorem power_free_of_mark_bound {a b r s D t : ℕ} {K : Type} [Field K] [DecidableEq K] (ha : 0 < a)
    (ht : 2*D^b < t) (T : SimpleGraph (Vertex r a)) (c : Fin a × Mons b s → K) (w : Fin a → K)
    (markBound : ∀ (root : Fin r → Host b K) (f : Fin t → Vertex r a ↪ Host b K),
      (∀ i k, f i (.inl k) = root k) → (∀ i x y, T.Adj x y → (levelGraph c w).Adj (f i x) (f i y)) →
      ∀ x k, (univ.image (fun i ↦ coord (f i x) k)).card ≤ D) :
    (power T t).Free (levelGraph c w) := by
  rintro ⟨F⟩
  let x₀ : Fin a := ⟨0,ha⟩
  let f (i : Fin t) := (slot (r := r) (a := a) i).trans F.toEmbedding
  have hh := markBound (fun k ↦ F (.inl k)) f (fun _ _ ↦ rfl)
    (fun i x y hxy ↦ F.toHom.map_adj (show (power T t).Adj _ _ from ⟨i,x,y,hxy,rfl,rfl⟩)) (.inr x₀)
  have hi : Function.Injective (fun i ↦ f i (.inr x₀)) := by
    intro i j hij
    have he := F.injective hij
    change Sum.inr (α := Fin r) (finProdFinEquiv (i,x₀)) = .inr (finProdFinEquiv (j,x₀)) at he
    exact congrArg Prod.fst (finProdFinEquiv.injective (Sum.inr.inj he))
  have h := tagged_count _ hi hh
  simp only [Fintype.card_fin] at h
  omega

/-- Strong form: the *same* integer polynomials, for every sufficiently large
prime, make all edge levels free of every sufficiently large rooted power.
The bound applies to balanced rooted graphs, not only trees. -/
theorem all_levels_free {r a b : ℕ} (ha : 0 < a) (T : SimpleGraph (Vertex r a))
    (he : T.edgeFinset.card = b) (hbal : Balanced T b) :
    let s := b*r+a+2
    ∃ c : Fin a × Mons b s → ℤ, ∃ t₀ N : ℕ, ∀ t > t₀, ∀ p > N, [Fact p.Prime] →
      ∀ w, (power T t).Free (levelGraph (fun j ↦ (c j : ZMod p)) w) := by
  dsimp only
  obtain ⟨c,D,N,hm⟩ := rooted_mark_bound r a b T he hbal
  refine ⟨c,2*D^b,N,?_⟩
  intro t ht p hp _ w
  apply power_free_of_mark_bound ha ht
  exact fun root ↦ hm p hp w root (Fin t)

/-- The general lower bound when `a≤2b`, with no isolated vertices in the
forbidden template. *All* sufficiently large `t` and *all* sufficiently large
`n` are covered; the prime-scale gaps are absorbed by Bertrand and padding. -/
theorem balanced_power_lower {r a b : ℕ} (ha : 0 < a) (hb : b ≠ 0) (hab : a ≤ b+b)
    (T : SimpleGraph (Vertex r a)) (he : T.edgeFinset.card = b) (hbal : Balanced T b)
    (hT : ∀ x, ∃ y, T.Adj x y) :
    ∃ t₀ : ℕ, ∀ t > t₀,
      (fun n : ℕ ↦ (n:ℝ)^(2 - (a:ℝ)/b)) =O[atTop] (fun n ↦ (extremalNumber n (power T t) : ℝ)) := by
  obtain ⟨c,t₀,N,hfree⟩ := all_levels_free ha T he hbal
  refine ⟨t₀,?_⟩
  intro t ht
  apply lower_of_prime_levels (N := N) hb hab
  intro p hp hpN n hn
  let : Fact p.Prime := ⟨hp⟩
  let C := fun j ↦ (c j : ZMod p)
  obtain ⟨w,hw⟩ := exists_dense_level hab (fun e ↦ edgeValue C e.1 e.2)
  let G := levelGraph C w
  have hedges : p^(b+b-a) ≤ G.edgeFinset.card := by
    rw [ZMod.card] at hw
    apply hw.trans
    apply le_trans ?_ (relationGraph_edges (fun x y ↦ edgeValue C x y = w))
    apply Finset.card_le_card
    intro e he
    simpa only [Finset.mem_filter] using he
  apply hedges.trans (edges_le_extremal_padded (power_no_isolates T (by omega) hT) (hfree t ht p hpN w) ?_)
  simpa [Host, Point, two_mul] using hn

/-- **Balanced rooted tree lower bound**, including one-root trees. No Lang–Weil,
random graph deletion, compactness, or geometric Bézout theorem is assumed. -/
theorem balanced_tree_lower {r a b : ℕ} (ha : 0 < a) (hb : b ≠ 0)
    (T : SimpleGraph (Vertex r a)) (tree : T.IsTree)
    (he : T.edgeFinset.card = b) (hbal : Balanced T b) :
    ∃ t₀ : ℕ, ∀ t > t₀,
      (fun n : ℕ ↦ (n:ℝ)^(2 - (a:ℝ)/b)) =O[atTop] (fun n ↦ (extremalNumber n (power T t) : ℝ)) := by
  have hc := tree.card_edgeFinset
  rw [he] at hc
  have h : b+1 = r+a := by simpa [Vertex] using hc
  have : Nontrivial (Vertex r a) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact balanced_power_lower ha hb (by omega) T he hbal tree.connected.preconnected.exists_adj_of_nontrivial

end
end BC
