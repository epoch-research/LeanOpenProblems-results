import Submission.E571.Trees
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Upper bound for the family of overlapping powers of a labelled rooted tree

Copies here are injective graph homomorphisms, not induced embeddings. Different
copies have to agree on each root label, but need not have disjoint private images.

`rooted_tree_upper` forces such a fan from `(e+t+1) n^(2-u/e)` edges. The proof
peels the host at slope `e + t n^(1-u/e)`, greedily extends copies of the tree
in the core, and pigeonholes on root tuples **in the core**. Its size `m ≤ n`
is sufficient; no lower bound on the fraction of surviving vertices is needed.

`fanFamily` is the finite set of all exact overlap images of the power, up to a
bounded choice of labels. `hasRootFan_iff_contains_member` and `fanFamily_edge_bound`
express the result in terms of ordinary graph containment and freeness.
-/

set_option autoImplicit false

namespace Erdos571.FamilyUpper

open SimpleGraph Function Finset Trees
open scoped Classical

/-- Peel vertices of degree below `d`, preserving the strict excess of edges over
`d` times the number of vertices. The result is nonempty and *induced* in `X`. -/
theorem exists_minDegree_core {V : Type*} [Fintype V] (X : SimpleGraph V) [DecidableRel X.Adj]
    (d : ℝ) (hd : (Fintype.card V : ℝ) * d < X.edgeFinset.card) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), 0 < m ∧ H.IsIndContained X ∧ d ≤ (H.minDegree : ℝ) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    have he := SimpleGraph.card_edgeFinset_le_card_choose_two (G := X)
    simp at he
    simp [he] at hd
  | inr h =>
    by_cases hmin : d ≤ (X.minDegree : ℝ)
    · refine ⟨_, X.overFin rfl, Fintype.card_pos, (X.overFinIso rfl).symm.isIndContained, ?_⟩
      rwa [← (X.overFinIso rfl).minDegree_eq]
    · obtain ⟨v, hv⟩ := X.exists_minimal_degree_vertex
      have hdeg : (X.degree v : ℝ) < d := hv ▸ lt_of_not_ge hmin
      let S : Set V := {v}ᶜ
      have hc : Fintype.card S = Fintype.card V - 1 := by
        simp only [S, Fintype.card_compl_set, Set.card_singleton]
      have hS : (Fintype.card S : ℝ) * d < (X.induce S).edgeFinset.card := by
        rw [hc, Nat.cast_sub (Nat.succ_le_of_lt (Fintype.card_pos (α := V))), Nat.cast_one,
          X.card_edgeFinset_induce_compl_singleton, X.card_edgeFinset_deleteIncidenceSet,
          Nat.cast_sub (X.degree_le_card_edgeFinset v)]
        linarith
      obtain ⟨m, H, hm, hH, hδ⟩ := exists_minDegree_core (X.induce S) d hS
      exact ⟨m, H, hm, hH.trans (SimpleGraph.Embedding.induce S).isIndContained, hδ⟩
termination_by Fintype.card V
decreasing_by
  rw [hc]
  exact Nat.sub_lt Fintype.card_pos Nat.zero_lt_one

/-- The exponent `1-u/e` is nonnegative when there is at least one root. A little
slack in the edge constant pays for the vertices forbidden by injectivity. -/
private theorem slope_lt_threshold {n e u t : ℕ} (hn : 0 < n) (he : 0 < e) (hu : u ≤ e) :
    (n : ℝ) * (e + t * (n : ℝ) ^ (1 - (u : ℝ) / e)) <
      ((e : ℝ) + t + 1) * (n : ℝ) ^ (2 - (u : ℝ) / e) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  have hβ : 0 ≤ 1 - (u : ℝ) / e := sub_nonneg.mpr ((div_le_one he').mpr (by exact_mod_cast hu))
  have hp := Real.one_le_rpow hn' hβ
  rw [show 2 - (u : ℝ) / e = (1 - (u : ℝ) / e) + 1 by ring,
    Real.rpow_add_one (by positivity)]
  calc
    _ < (n : ℝ) * ((e + t + 1 : ℝ) * (n : ℝ) ^ (1 - (u : ℝ) / e)) := by
      apply mul_lt_mul_of_pos_left _ (by positivity : 0 < (n : ℝ))
      nlinarith only [hp, mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) e)]
    _ = _ := by ring

/-- With `k` fresh choices per edge, the `e` successive choices pay for the
`e-u` free root coordinates left after cancelling the starting host vertex. -/
private theorem root_choices_le_pow {n t e u k : ℕ} (he : 0 < e) (hu : u ≤ e)
    (hk : (t : ℝ) * (n : ℝ) ^ (1 - (u : ℝ) / e) ≤ k) : t * n ^ (e - u) ≤ k ^ e := by
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hexp : (1 - (u : ℝ) / e) * (e : ℝ) = ↑(e - u) := by
    rw [Nat.cast_sub hu]; field_simp
  have hp : ((n : ℝ) ^ (1 - (u : ℝ) / e)) ^ e = (n : ℝ) ^ (e - u) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), hexp, Real.rpow_natCast]
  have hpow := pow_le_pow_left₀ (by positivity) hk e
  rw [mul_pow, hp] at hpow
  exact (Nat.mul_le_mul_right _ (Nat.le_self_pow he.ne' t)).trans (by exact_mod_cast hpow)

/-- Restore a deleted leaf at a fresh neighbor of its parent's image. -/
private theorem extend_leaf {A V : Type*} {T : SimpleGraph A} {X : SimpleGraph V}
    (l : A) (p : ({l}ᶜ : Set A)) (hp : ∀ x, T.Adj l x → x = (p : A))
    (f : (T.induce {l}ᶜ).Copy X) (y : V) (hadj : X.Adj y (f p)) (hy : ∀ a, f a ≠ y) :
    ∃ g : T.Copy X, (∀ a : ({l}ᶜ : Set A), g a.val = f a) ∧ g l = y := by
  classical
  let φ (a : A) := if h : a = l then y else f ⟨a, h⟩
  have hl : φ l = y := dif_pos rfl
  have hφ (a : ({l}ᶜ : Set A)) : φ a.val = f a := dif_neg a.prop
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩, hφ, hl⟩
  · intro a b hab
    by_cases ha : a = l
    · subst a
      rw [hp b hab, hl, hφ]
      exact hadj
    by_cases hb : b = l
    · subst b
      rw [hp a hab.symm, hl, hφ]
      exact hadj.symm
    rw [hφ ⟨a, ha⟩, hφ ⟨b, hb⟩]
    exact f.toHom.map_adj (show (T.induce {l}ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
  · intro a b hab
    change φ a = φ b at hab
    by_cases ha : a = l <;> by_cases hb : b = l
    · exact ha.trans hb.symm
    · subst a
      rw [hl, hφ ⟨b, hb⟩] at hab
      exact (hy _ hab.symm).elim
    · subst b
      rw [hl, hφ ⟨a, ha⟩] at hab
      exact (hy _ hab).elim
    · exact congrArg Subtype.val (f.injective ((hφ ⟨a, ha⟩).symm.trans (hab.trans (hφ ⟨b, hb⟩))))

-- `labelledCopyCount` makes a classical choice of a `Fintype` instance. Use its
-- cardinal with any instance, without unfolding the enumeration of homomorphisms.
private theorem labelled_card {A V : Type*} [Fintype A] [Fintype V]
    (T : SimpleGraph A) (X : SimpleGraph V) [Fintype (T.Copy X)] :
    X.labelledCopyCount T = Fintype.card (T.Copy X) := by
  unfold labelledCopyCount
  congr 1
  exact Subsingleton.elim _ _

/-- A uniform factor of `k` in the labelled count on adding one leaf. -/
private theorem leaf_count_step {A V : Type*} [Fintype A] [Fintype V]
    (T : SimpleGraph A) (X : SimpleGraph V) [DecidableRel X.Adj] (l : A) (hl : T.degree l = 1)
    {k : ℕ} (hdeg : ∀ z, Fintype.card ({l}ᶜ : Set A) + k ≤ X.degree z) :
    X.labelledCopyCount (T.induce {l}ᶜ) * k ≤ X.labelledCopyCount T := by
  classical
  let S : Set A := {l}ᶜ
  let U := T.induce S
  obtain ⟨p, hp, hpar⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  let q : S := ⟨p, hp.ne.symm⟩
  let fresh (f : U.Copy X) := X.neighborFinset (f q) \ univ.image f
  have hk (f : U.Copy X) : k ≤ (fresh f).card := by
    have ha := le_card_sdiff (univ.image f) (X.neighborFinset (f q))
    have hb : (univ.image f).card ≤ Fintype.card S := card_image_le.trans_eq card_univ
    rw [X.card_neighborFinset_eq_degree] at ha
    have hc := hdeg (f q)
    change Fintype.card S + k ≤ X.degree (f q) at hc
    dsimp only [fresh]
    omega
  let pick (f : U.Copy X) : Fin k ↪ ↥(fresh f) :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hk f)).some
  have extend (f : U.Copy X) (i : Fin k) : ∃ g : T.Copy X,
      (∀ a : S, g a.val = f a) ∧ g l = (pick f i).val := by
    have hi := mem_sdiff.mp (pick f i).prop
    exact extend_leaf l q hpar f _ ((X.mem_neighborFinset _ _).mp hi.1).symm
      (fun a ha => hi.2 (mem_image.mpr ⟨a, mem_univ _, ha⟩))
  choose g hrest hleaf using extend
  let F (z : U.Copy X × Fin k) := g z.1 z.2
  have hinj : Injective F := by
    rintro ⟨f, i⟩ ⟨f', j⟩ h
    change g f i = g f' j at h
    have hf : f = f' := Copy.ext fun a => by rw [← hrest f i a, h, hrest]
    subst f'
    have hi : i = j := (pick f).injective <| Subtype.ext <| by rw [← hleaf f i, h, hleaf]
    subst j
    rfl
  change X.labelledCopyCount U * k ≤ X.labelledCopyCount T
  rw [labelled_card U X, labelled_card T X]
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective F hinj

/-- Greedy count for an arbitrary tree on `e+1` vertices: a free starting vertex
and at least `k` fresh neighbors at each of the `e` extensions. -/
theorem tree_labelledCopyCount_ge {A V : Type*} [Fintype A] [Fintype V]
    (T : SimpleGraph A) (hT : T.IsTree) (X : SimpleGraph V) [DecidableRel X.Adj]
    {e k : ℕ} (hsize : Fintype.card A = e + 1) (hdeg : ∀ z, e + k ≤ X.degree z) :
    Fintype.card V * k ^ e ≤ X.labelledCopyCount T := by
  classical
  induction e generalizing A with
  | zero =>
    obtain ⟨a₀, hall⟩ := Fintype.card_eq_one_iff.mp hsize
    have heq (a b : A) : a = b := (hall a).trans (hall b).symm
    let F (y : V) : T.Copy X :=
      ⟨⟨fun _ => y, fun {a b} h => (h.ne (heq a b)).elim⟩, fun {a b} _ => heq a b⟩
    have hinj : Injective F := fun _ _ h => congrArg (fun c : T.Copy X => c a₀) h
    rw [pow_zero, mul_one, labelled_card T X]
    exact Fintype.card_le_of_injective F hinj
  | succ e ih =>
    have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
    let S : Set A := {l}ᶜ
    have hs : Fintype.card S = e + 1 := by
      simp only [S, Fintype.card_compl_set, Set.card_singleton, hsize, Nat.add_one_sub_one]
    have ht : (T.induce S).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce S⟩
    have hrec := ih (T.induce S) ht hs (fun z => (show e + k ≤ e + 1 + k by omega).trans (hdeg z))
    have hg := leaf_count_step T X l hl (k := k) (fun z => hs ▸ hdeg z)
    rw [pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right k hrec).trans hg

/-- `t` pairwise distinct labelled copies with a common ordered root tuple.
There is deliberately no injectivity requirement across different copies. -/
def HasRootFan {R P V : Type*} (T : RootedGraph R P) (X : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ (ρ : R → V) (F : Fin t ↪ T.graph.Copy X), ∀ i r, F i (.inl r) = ρ r

/-- Strong pigeonhole on the restriction of a labelled copy to its root tuple. -/
theorem hasRootFan_of_labelledCopyCount {R P V : Type*} [Fintype R] [Fintype P] [Fintype V]
    [Nonempty V] (T : RootedGraph R P) (X : SimpleGraph V) {t : ℕ}
    (h : (Fintype.card V ^ Fintype.card R) * t ≤ X.labelledCopyCount T.graph) : HasRootFan T X t := by
  classical
  let rootMap (f : T.graph.Copy X) (r : R) := f (.inl r)
  have ht : Fintype.card (R → V) * t ≤ Fintype.card (T.graph.Copy X) := by
    rwa [Fintype.card_fun, ← labelled_card T.graph X]
  obtain ⟨ρ, hρ⟩ := Fintype.exists_le_card_fiber_of_mul_le_card rootMap ht
  let B := univ.filter fun f => rootMap f = ρ
  have hc : Fintype.card (Fin t) ≤ Fintype.card B := by
    simpa only [Fintype.card_fin, Fintype.card_coe, B] using hρ
  let j : Fin t ↪ B := (Function.Embedding.nonempty_of_card_le hc).some
  exact ⟨ρ, j.trans (Function.Embedding.subtype _), fun i r =>
    congrFun ((mem_filter.mp (j i).prop).2) r⟩

/-- Postcompose all copies with the same injection of the host. -/
theorem HasRootFan.mono {R P V W : Type*} {T : RootedGraph R P} {X : SimpleGraph V}
    {Y : SimpleGraph W} {t : ℕ} (h : HasRootFan T X t) (hXY : X.IsContained Y) :
    HasRootFan T Y t := by
  obtain ⟨ρ, F, hF⟩ := h
  obtain ⟨c⟩ := hXY
  let post : T.graph.Copy X ↪ T.graph.Copy Y := ⟨c.comp, fun f g hfg =>
    Copy.ext fun a => c.injective (congrArg (fun b : T.graph.Copy Y => b a) hfg)⟩
  exact ⟨c ∘ ρ, F.trans post, fun i r => congrArg c (hF i r)⟩

/-- The finite-family threshold, for **every** finite labelled rooted tree with at
least one root. The edge and vertex counts are counts of actual graph edges and
vertices. The tree equation gives `#R = e - u + 1`; no balance condition is needed.

As usual with a weak edge threshold, `n` must be positive: the empty host would
have `0 ≥ C·0^α` but need not contain a copy. -/
theorem rooted_tree_upper {R P V : Type*} [Fintype R] [Fintype P] [Fintype V] [Nonempty R]
    (T : RootedGraph R P) (hT : T.graph.IsTree) (X : SimpleGraph V) [DecidableRel X.Adj]
    {e u n t : ℕ} (hE : Nat.card T.graph.edgeSet = e) (hP : Fintype.card P = u)
    (hV : Fintype.card V = n) (hn : 0 < n)
    (hd : ((e : ℝ) + t + 1) * (n : ℝ) ^ (2 - (u : ℝ) / e) ≤ X.edgeFinset.card) :
    HasRootFan T X t := by
  classical
  -- At `e=0` Lean's totalized division gives exponent 2 and the premise is impossible.
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have hb : X.edgeFinset.card < n ^ 2 := calc
      _ ≤ n.choose 2 := hV ▸ SimpleGraph.card_edgeFinset_le_card_choose_two
      _ = n * (n - 1) / 2 := Nat.choose_two_right n
      _ ≤ n * (n - 1) := Nat.div_le_self _ _
      _ < n ^ 2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hn (by decide)) hn
    have hb' : (X.edgeFinset.card : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hb
    simp only [Nat.cast_zero, zero_add, div_zero, sub_zero, Real.rpow_two] at hd
    nlinarith only [hd, hb', show 0 ≤ (t : ℝ) * (n : ℝ) ^ 2 by positivity]
  have hsize : Fintype.card (R ⊕ P) = e + 1 := by
    simpa only [hE, Nat.card_eq_fintype_card (α := R ⊕ P)] using
      (isTree_iff_connected_and_card.mp hT).2.symm
  have hs := hsize
  rw [Fintype.card_sum, hP] at hs
  have hrpos : 0 < Fintype.card R := Fintype.card_pos
  have hu : u ≤ e := by omega
  have hr : Fintype.card R = e - u + 1 := by omega
  let d : ℝ := e + t * (n : ℝ) ^ (1 - (u : ℝ) / e)
  have hd' : (Fintype.card V : ℝ) * d < X.edgeFinset.card :=
    hV ▸ (slope_lt_threshold (t := t) hn he hu).trans_le hd
  obtain ⟨m, H, hm, ⟨inc⟩, hδ⟩ := exists_minDegree_core X d hd'
  have hmn : m ≤ n := by
    simpa only [Fintype.card_fin, hV] using Fintype.card_le_of_injective inc inc.injective
  let k := H.minDegree - e
  have heδ : e ≤ H.minDegree := by
    have hle : (e : ℝ) ≤ d := le_add_of_nonneg_right (by positivity)
    exact_mod_cast hle.trans hδ
  have hk : (t : ℝ) * (n : ℝ) ^ (1 - (u : ℝ) / e) ≤ k := by
    rw [Nat.cast_sub heδ]
    dsimp only [d] at hδ
    linarith
  have hbranches : t * m ^ (e - u) ≤ k ^ e :=
    (Nat.mul_le_mul_left t (Nat.pow_le_pow_left hmn _)).trans (root_choices_le_pow he hu hk)
  have hdeg (w : Fin m) : e + k ≤ H.degree w :=
    (show e + k = H.minDegree by dsimp only [k]; omega).le.trans (H.minDegree_le_degree w)
  have hgreedy := tree_labelledCopyCount_ge T.graph hT H hsize hdeg
  have hcount : Fintype.card (Fin m) ^ Fintype.card R * t ≤ H.labelledCopyCount T.graph := calc
    _ = m * (t * m ^ (e - u)) := by rw [Fintype.card_fin, hr, pow_succ]; ring
    _ ≤ m * k ^ e := Nat.mul_le_mul_left m hbranches
    _ ≤ _ := by simpa only [Fintype.card_fin] using hgreedy
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact (hasRootFan_of_labelledCopyCount T H hcount).mono inc.isContained

/-- The threshold in `Fin` coordinates, with the same explicit constant. -/
theorem fin_rooted_tree_upper {r u e n t : ℕ} (hr : 0 < r) (hn : 0 < n)
    (T : RootedGraph (Fin r) (Fin u)) (hT : T.graph.IsTree) (hE : Nat.card T.graph.edgeSet = e)
    (X : SimpleGraph (Fin n)) [DecidableRel X.Adj]
    (hd : ((e : ℝ) + t + 1) * (n : ℝ) ^ (2 - (u : ℝ) / e) ≤ X.edgeFinset.card) :
    HasRootFan T X t := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact rooted_tree_upper T hT X hE (Fintype.card_fin u) (Fintype.card_fin n) hn hd

/-- In particular this applies to the evenly spaced balanced caterpillar from `E571.Trees`. -/
theorem caterpillar_upper {u e n t : ℕ} (hu : 0 < u) (he : u < e) (hn : 0 < n)
    (X : SimpleGraph (Fin n)) [DecidableRel X.Adj]
    (hd : ((e : ℝ) + t + 1) * (n : ℝ) ^ (2 - (u : ℝ) / e) ≤ X.edgeFinset.card) :
    HasRootFan (caterpillar hu he) X t :=
  fin_rooted_tree_upper (Nat.zero_lt_succ _) hn _ (caterpillar_isTree hu he)
    (caterpillar_card_edges hu he) X hd

section FiniteFamily
open RootedGraph

/-- An exact union of the petals, on their used vertices: the quotient map may
identify private vertices of *different* petals, but is injective on each petal,
and no two labelled petal maps are equal. The edge set is the image edge set. -/
def IsOverlap {R P W : Type*} (T : RootedGraph R P) (H : SimpleGraph W) (t : ℕ) : Prop :=
  ∃ q : PowerVertex R P t → W, Surjective q ∧
    (∀ i, Injective (q ∘ petalVertex i)) ∧ Injective (fun i => q ∘ petalVertex i) ∧
    (T.power t).map q = H

/-- A finite common label space for graphs of order at most `N`. -/
abbrev BoundedGraph (N : ℕ) := Σ m : Fin (N + 1), SimpleGraph (Fin m.val)

/-- The actual finite forbidden family; its members have no extra edges. -/
noncomputable def fanFamily {R P : Type*} [Fintype R] [Fintype P] (T : RootedGraph R P) (t : ℕ) :
    Finset (BoundedGraph (Fintype.card R + t * Fintype.card P)) :=
  univ.filter fun B => IsOverlap T B.2 t

private theorem IsOverlap.hasRootFan {R P W : Type*} {T : RootedGraph R P} {H : SimpleGraph W}
    {t : ℕ} (h : IsOverlap T H t) : HasRootFan T H t := by
  obtain ⟨q, _, hrow, hdist, rfl⟩ := h
  let F (i : Fin t) : T.graph.Copy ((T.power t).map q) :=
    ⟨⟨q ∘ petalVertex i, fun {a b} hab => SimpleGraph.map_adj_apply'
        ((T.petalEmbedding i).toHom.map_adj hab) ((hrow i).ne hab.ne)⟩, hrow i⟩
  exact ⟨fun r => q (.inl r), ⟨F, fun i j hij => hdist (congrArg
    (fun c : T.graph.Copy ((T.power t).map q) => (c : R ⊕ P → W)) hij)⟩, fun _ _ => rfl⟩

/-- Having a fan is exactly ordinary (non-induced) containment of *some* member
of the fixed finite family. This equivalence also works for infinite hosts. -/
theorem hasRootFan_iff_contains_member {R P V : Type*} [Fintype R] [Fintype P]
    (T : RootedGraph R P) (X : SimpleGraph V) (t : ℕ) :
    HasRootFan T X t ↔ ∃ B ∈ fanFamily T t, B.2.IsContained X := by
  classical
  constructor
  · rintro ⟨ρ, F, hF⟩
    let f : PowerVertex R P t → V := Sum.elim ρ (fun z => F z.1 (.inr z.2))
    have hf (i : Fin t) (a : R ⊕ P) : f (petalVertex i a) = F i a := by
      cases a with
      | inl r => exact (hF i r).symm
      | inr p => rfl
    let m := Fintype.card (Set.range f)
    let e : Set.range f ≃ Fin m := Fintype.equivFin _
    let q := e ∘ Set.rangeFactorization f
    let inc : Fin m ↪ V := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hinc (a : PowerVertex R P t) : inc (q a) = f a := congrArg Subtype.val (e.symm_apply_apply _)
    have hpetal (i : Fin t) (a : R ⊕ P) : inc (q (petalVertex i a)) = F i a :=
      (hinc _).trans (hf i a)
    have hm : m ≤ Fintype.card R + t * Fintype.card P := by
      simpa only [m, PowerVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using
        Fintype.card_range_le f
    let H := (T.power t).map q
    let B : BoundedGraph (Fintype.card R + t * Fintype.card P) := ⟨⟨m, Nat.lt_succ_of_le hm⟩, H⟩
    refine ⟨B, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · refine ⟨q, e.surjective.comp Set.rangeFactorization_surjective, ?_, ?_, rfl⟩
      · intro i a b hab
        exact (F i).injective ((hpetal i a).symm.trans ((congrArg inc hab).trans (hpetal i b)))
      · intro i j hij
        apply F.injective
        exact Copy.ext fun a => (hpetal i a).symm.trans
          ((congrArg inc (congrFun hij a)).trans (hpetal j a))
    · refine ⟨⟨⟨inc, ?_⟩, inc.injective⟩⟩
      intro x y hxy
      obtain ⟨_, a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj' q (T.power t) x y).mp hxy
      obtain ⟨i, v, w, hvw, rfl, rfl⟩ := T.power_adj.mp hab
      rw [hpetal, hpetal]
      exact (F i).toHom.map_adj hvw
  · rintro ⟨B, hB, hX⟩
    exact ((mem_filter.mp hB).2 : IsOverlap T B.2 t).hasRootFan.mono hX

end FiniteFamily

/-- Pointwise extremal bound for hosts avoiding every member of the finite family.
It does not suffice here to assume that only the clean power is forbidden. -/
theorem fanFamily_edge_bound {R P V : Type*} [Fintype R] [Fintype P] [Fintype V] [Nonempty R]
    (T : RootedGraph R P) (hT : T.graph.IsTree) (X : SimpleGraph V) [DecidableRel X.Adj]
    {e u n t : ℕ} (hE : Nat.card T.graph.edgeSet = e) (hP : Fintype.card P = u)
    (hV : Fintype.card V = n) (hn : 0 < n) (hfree : ∀ B ∈ fanFamily T t, B.2.Free X) :
    (X.edgeFinset.card : ℝ) < ((e : ℝ) + t + 1) * (n : ℝ) ^ (2 - (u : ℝ) / e) := by
  apply lt_of_not_ge
  intro hd
  have fan := rooted_tree_upper T hT X hE hP hV hn hd
  obtain ⟨B, hB, hX⟩ := (hasRootFan_iff_contains_member T X t).mp fan
  exact hfree B hB hX

end Erdos571.FamilyUpper
