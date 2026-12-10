import Submission.CommonNeighborIncidence
import Submission.CommonNeighborEmbedding

/-!
# Actual leaf-rooted target powers with at most two minority roots

`LeafCore` is a concrete, labelled target: its nonroot graph is any ordinary
bipartite tree on `A ⊕ B`. An injective map `privateParent : R ↪ A` specifies exactly
the A roles that have a private leaf. The remaining roots are `Fin m`, attached
arbitrarily to B, with `m ≤ 2`. In particular two minority roots may have the
same parent. Missing A roots are NOT vertices of the target.
-/

noncomputable section
open scoped Classical

namespace Erdos571.CommonNeighbor
open Finset SimpleGraph

/-- Explicit leaf-rooted core data. No growth, embedding, or counting property
is included as an input. -/
structure LeafCore (A B R : Type*) (m : ℕ) where
  core : SimpleGraph (A ⊕ B)
  tree : core.IsTree
  noAA : ∀ a a', ¬ core.Adj (.inl a) (.inl a')
  noBB : ∀ b b', ¬ core.Adj (.inr b) (.inr b')
  privateParent : R ↪ A
  minority : Fin m → B
  atMostTwo : m ≤ 2

namespace LeafCore
variable {A B R V : Type*} {m : ℕ} (P : LeafCore A B R m)

/-- Every original root has its one prescribed core neighbour. -/
def parent : R ⊕ Fin m → A ⊕ B := Sum.elim (fun r => .inl (P.privateParent r)) (fun j => .inr (P.minority j))

/-- The actual target graph; no dummy roots are inserted. -/
def target : SimpleGraph ((R ⊕ Fin m) ⊕ (A ⊕ B)) where
  Adj
    | .inl _, .inl _ => False
    | .inl r, .inr u => u = P.parent r
    | .inr u, .inl r => u = P.parent r
    | .inr u, .inr w => P.core.Adj u w
  symm.symm := by
    rintro (r | u) (s | w) hh
    · exact hh
    · exact hh
    · exact hh
    · exact hh.symm
  loopless.irrefl := by
    rintro (r | u) hh
    · exact hh.elim
    · exact P.core.irrefl hh

lemma rootsIndependent : RootedGraph.RootsIndependent P.target := fun _ _ => not_false

@[simp] lemma target_root_adj (r : R ⊕ Fin m) (u : A ⊕ B) :
    P.target.Adj (.inl r) (.inr u) ↔ u = P.parent r := Iff.rfl

@[simp] lemma target_core_adj (u w : A ⊕ B) :
    P.target.Adj (.inr u) (.inr w) ↔ P.core.Adj u w := Iff.rfl

/-- A has colour `c`, B has colour `!c`; the leaf colours are forced. -/
def color (_P : LeafCore A B R m) (c : Bool) : (R ⊕ Fin m) ⊕ (A ⊕ B) → Bool :=
  Sum.elim (Sum.elim (fun _ => !c) (fun _ => c))
    (Sum.elim (fun _ => c) (fun _ => !c))

/-- The whole target, not just a seed, is placed in this prescribed orientation. -/
def powerColor (t : ℕ) (c : Bool) : (R ⊕ Fin m) ⊕ (Fin t × (A ⊕ B)) → Bool :=
  P.color c ∘ RootedGraph.foldVertex

lemma color_proper (c : Bool) : ∀ ⦃u w⦄, P.target.Adj u w → P.color c u ≠ P.color c w := by
  rintro (r | a | b) (s | a' | b') hh
  · exact hh.elim
  · cases r with
    | inl r => simp only [target_root_adj, parent, Sum.elim_inl, Sum.inl.injEq] at hh
               subst a'; cases c <;> simp [color]
    | inr j => cases hh
  · cases r with
    | inl r => cases hh
    | inr j => simp only [target_root_adj, parent, Sum.elim_inr, Sum.inr.injEq] at hh
               subst b'; cases c <;> simp [color]
  · cases s with
    | inl r => cases c <;> simp [color]
    | inr j => cases hh
  · exact (P.noAA a a' hh).elim
  · cases c <;> simp [color]
  · cases s with
    | inl r => cases hh
    | inr j => cases c <;> simp [color]
  · cases c <;> simp [color]
  · exact (P.noBB b b' hh).elim

/-- Absence in just this prescribed orientation. Unoriented freeness implies it
for either value of `c`; the converse is not silently used. -/
def OrientedFree (G : SimpleGraph V) (side : V → Bool) (t : ℕ) (c : Bool) : Prop :=
  ¬ ∃ e : Copy (RootedGraph.power P.target (Fin t)) G,
    ∀ w, side (e w) = P.powerColor t c w

lemma orientedFree_of_free (G : SimpleGraph V) (side : V → Bool) (t : ℕ) (c : Bool)
    (hf : (RootedGraph.power P.target (Fin t)).Free G) : P.OrientedFree G side t c := by
  rintro ⟨e, _⟩
  exact hf ⟨e⟩

/-- A B starting role compatible with the second minority root, if it exists.
The choice is made once, before any of the petals are embedded. -/
def start [Nonempty B] : B :=
  if hj : 1 < m then P.minority ⟨1, hj⟩ else Classical.choice (inferInstance : Nonempty B)

lemma minority_eq_start [Nonempty B] (j : Fin m) (hj : j.val ≠ 0) :
    P.minority j = P.start := by
  have hj1 : j.val = 1 := by have := P.atMostTwo; omega
  have hm : 1 < m := by omega
  have he : j = ⟨1, hm⟩ := Fin.ext hj1
  simp [start, hm, he]

section Embedding
variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- The core size and the exact greedy threshold from the pruning estimate. -/
def threshold (_P : LeafCore A B R m) (t : ℕ) : ℕ := (Fintype.card A + Fintype.card B) * t + 2

omit [Nonempty A] [Nonempty B] in
lemma threshold_pos (t : ℕ) : 0 < P.threshold t := by unfold threshold; omega

/-- Dense typed incidences produce an injective copy of the ACTUAL rooted
power. The fixed roots are `x (private r)`, `v`, and (when present) `z*`.
Every unused `x i` is only a dummy choice and is absent from the target.
The conclusion also records the prescribed orientation of the entire copy. -/
theorem embed_power_of_dense_lists (G : SimpleGraph V) (side : V → Bool)
    (hside : ∀ ⦃u w⦄, G.Adj u w → side u ≠ side w)
    (v : V) (x : A → V) (hxinj : Function.Injective x)
    (hx : ∀ i, G.Adj v (x i)) (Y : Finset V) (Z : A → Finset V)
    (hy : ∀ y ∈ Y, G.Adj v y)
    (havoid : ∀ y ∈ Y, ∀ i, y ≠ x i)
    (hz : ∀ i, ∀ z ∈ Z i, G.Adj (x i) z ∧ z ≠ v)
    (t : ℕ) (hd : DenseLists G.Adj (P.threshold t) Y Z) :
    ∃ e : Copy (RootedGraph.power P.target (Fin t)) G,
      (∀ w, side (e w) = P.powerColor t (side v) w) ∧
      (∀ r : R, e (.inl (.inl r)) = x (P.privateParent r)) ∧
      (∀ j : Fin m, j.val = 0 → e (.inl (.inr j)) = v) ∧
      ∃ z, z ≠ v ∧ (∃ i, z ∈ Z i) ∧
        (∀ j : Fin m, j.val ≠ 0 → e (.inl (.inr j)) = z) ∧
        (∀ j u, e (.inr (j,u)) ≠ v ∧ e (.inr (j,u)) ≠ z ∧
          ∀ i, e (.inr (j,u)) ≠ x i) := by
  classical
  obtain ⟨y₀, hy₀⟩ := hd.1
  let i₀ : A := Classical.choice (inferInstance : Nonempty A)
  have hZn : ((Z i₀).filter (G.Adj y₀)).Nonempty :=
    Finset.card_pos.mp ((P.threshold_pos t).trans_le (hd.2.1 y₀ hy₀ i₀))
  obtain ⟨z, hz'⟩ := hZn
  have hzZ := (Finset.mem_filter.mp hz').1
  have hzv : z ≠ v := (hz i₀ z hzZ).2
  have hxc (i : A) : side (x i) = !(side v) := by
    have hn := hside (hx i)
    cases hv : side v <;> cases hi : side (x i) <;> simp_all
  have hYc (y : V) (hY : y ∈ Y) : side y = !(side v) := by
    have hn := hside (hy y hY)
    cases hv : side v <;> cases hi : side y <;> simp_all
  have hZc (i : A) (w : V) (hw : w ∈ Z i) : side w = side v := by
    have hn := hside (hz i w hw).1
    rw [hxc i] at hn
    cases hv : side v <;> cases hi : side w <;> simp_all
  have hzc : side z = side v := hZc i₀ z hzZ
  let D : A ⊕ B → Finset V := Sum.elim Z (fun _ => Y)
  let S : Finset V := Y.filter (G.Adj z)
  let F : Finset V := {v,z}
  have hF : F.card ≤ 2 := Finset.card_le_two
  have hdeg : ListDegrees P.core G D (P.threshold t) := by
    rintro (a | b) (a' | b') hab w hw
    · exact (P.noAA a a' hab).elim
    · change P.threshold t ≤ (Y.filter (G.Adj w)).card
      simpa only [G.adj_comm] using hd.2.2 a w hw
    · exact hd.2.1 w hw a'
    · exact (P.noBB b b' hab).elim
  have hS : P.threshold t ≤ S.card := by
    simpa only [S, G.adj_comm] using hd.2.2 i₀ z hzZ
  have hbudget : F.card + t * Fintype.card (A ⊕ B) ≤ P.threshold t := by
    rw [Fintype.card_sum]
    dsimp [threshold]
    nlinarith
  obtain ⟨e, heD, heF, heS, hein⟩ := tree_pack_lists P.tree (.inr P.start) G D S F
    (P.threshold t) t (Finset.filter_subset _ _) hS hdeg hbudget
  let roots : R ⊕ Fin m → V := Sum.elim (fun r => x (P.privateParent r))
    (fun j => if j.val = 0 then v else z)
  have hminor_color (j : Fin m) : side (roots (.inr j)) = side v := by
    dsimp [roots]; split_ifs <;> simp [hzc]
  have hrootinj : Function.Injective roots := by
    rintro (r | j) (r' | j') he
    · exact congrArg Sum.inl (P.privateParent.injective (hxinj he))
    · have hc := congrArg side he
      change side (x (P.privateParent r)) = side (roots (.inr j')) at hc
      rw [hxc, hminor_color] at hc
      cases hv : side v <;> simp [hv] at hc
    · have hc := congrArg side he
      change side (roots (.inr j)) = side (x (P.privateParent r')) at hc
      rw [hxc, hminor_color] at hc
      cases hv : side v <;> simp [hv] at hc
    · change (if j.val = 0 then v else z) = (if j'.val = 0 then v else z) at he
      by_cases hj : j.val = 0 <;> by_cases hj' : j'.val = 0
      · exact congrArg Sum.inr (Fin.ext (hj.trans hj'.symm))
      · simp only [if_pos hj, if_neg hj'] at he
        exact (hzv he.symm).elim
      · simp only [if_neg hj, if_pos hj'] at he
        exact (hzv he).elim
      · have hm := P.atMostTwo
        exact congrArg Sum.inr (Fin.ext (by omega))
  have havoidroots (j : Fin t) (u : A ⊕ B) (r : R ⊕ Fin m) : e j u ≠ roots r := by
    cases r with
    | inl r =>
      cases u with
      | inl a =>
        intro he
        have hc := congrArg side he
        change side (e j (.inl a)) = side (x (P.privateParent r)) at hc
        rw [hZc a _ (heD j (.inl a)), hxc] at hc
        cases hv : side v <;> simp [hv] at hc
      | inr b => exact havoid _ (heD j (.inr b)) (P.privateParent r)
    | inr k =>
      intro he
      apply heF j u
      rw [he]
      dsimp [roots, F]
      split_ifs <;> simp
  have hrootedge (j : Fin t) (r : R ⊕ Fin m) : G.Adj (roots r) (e j (P.parent r)) := by
    cases r with
    | inl r => exact (hz (P.privateParent r) _ (heD j (.inl (P.privateParent r)))).1
    | inr k =>
      change G.Adj (if k.val = 0 then v else z) (e j (.inr (P.minority k)))
      by_cases hk : k.val = 0
      · rw [if_pos hk]
        exact hy _ (heD j (.inr (P.minority k)))
      · rw [if_neg hk, P.minority_eq_start k hk]
        exact (Finset.mem_filter.mp (heS j)).2
  let f : Copy (RootedGraph.power P.target (Fin t)) G := {
    toHom := {
      toFun := Sum.elim roots (fun p : Fin t × (A ⊕ B) => e p.1 p.2)
      map_rel' := by
        rintro (r | ⟨j,u⟩) (s | ⟨k,w⟩) hab
        · exact hab.elim
        · change w = P.parent r at hab
          subst w
          exact hrootedge k r
        · change u = P.parent s at hab
          subst u
          exact (hrootedge j s).symm
        · obtain ⟨rfl, hab⟩ := hab
          exact (e j).toHom.map_rel hab }
    injective' := by
      rintro (r | ⟨j,u⟩) (s | ⟨k,w⟩) he
      · exact congrArg Sum.inl (hrootinj he)
      · exact (havoidroots k w r he.symm).elim
      · exact (havoidroots j u s he).elim
      · exact congrArg Sum.inr (hein he) }
  refine ⟨f, ?_, fun _ => rfl, ?_, z, hzv, ⟨i₀, hzZ⟩, ?_, ?_⟩
  · rintro ((r | k) | ⟨j, a | b⟩)
    · exact hxc _
    · exact hminor_color k
    · exact hZc a _ (heD j (.inl a))
    · exact hYc _ (heD j (.inr b))
  · intro j hj
    change (if j.val = 0 then v else z) = v
    rw [if_pos hj]
  · intro j hj
    change (if j.val = 0 then v else z) = z
    rw [if_neg hj]
  · intro j u
    change e j u ≠ v ∧ e j u ≠ z ∧ ∀ i, e j u ≠ x i
    refine ⟨?_, ?_, ?_⟩
    · intro he
      exact heF j u (by simp [F, he])
    · intro he
      exact heF j u (by simp [F, he])
    · intro i
      cases u with
      | inl a =>
        intro he
        have hc := congrArg side he
        rw [hZc a _ (heD j (.inl a)), hxc] at hc
        cases hv : side v <;> simp [hv] at hc
      | inr b => exact havoid _ (heD j (.inr b)) i

/-- The embedding alternative is now discharged by actual target-power
freeness, in this orientation only. -/
theorem no_dense_core (G : SimpleGraph V) (side : V → Bool)
    (hside : ∀ ⦃u w⦄, G.Adj u w → side u ≠ side w)
    (v : V) (x : A → V) (hxinj : Function.Injective x) (hx : ∀ i, G.Adj v (x i))
    (Y : Finset V) (Z : A → Finset V)
    (hy : ∀ y ∈ Y, G.Adj v y) (havoid : ∀ y ∈ Y, ∀ i, y ≠ x i)
    (hz : ∀ i, ∀ z ∈ Z i, G.Adj (x i) z ∧ z ≠ v) (t : ℕ)
    (hfree : P.OrientedFree G side t (side v)) :
    ¬ HasDenseCore G.Adj (P.threshold t) Y Z := by
  rintro ⟨Y', Z', hY, hZ, hd⟩
  obtain ⟨e, he, _⟩ := P.embed_power_of_dense_lists G side hside v x hxinj hx Y' Z'
    (fun y hy' => hy y (hY hy')) (fun y hy' => havoid y (hY hy'))
    (fun i z hz' => hz i z (hZ i hz')) t hd
  exact hfree ⟨e, he⟩

end Embedding
end LeafCore
end Erdos571.CommonNeighbor
