import Submission.PortBase

/-!
# Counting oriented placements

A parent order on the vertices off a prescribed label set bounds each restriction
fiber. For a connected shape, shortest walks toward any one label of a nonempty
set give such an order. Neither this counting argument nor the labelled
sunflower argument needs any compatibility between the two shore functions:
only the placements themselves must preserve shores.
-/

namespace Erdos571.Port

open Finset Fintype SimpleGraph Function
open Erdos571.Obstructions (Piece)

universe u v

variable {X : Type u} {V : Type v} {T : SimpleGraph X} {G : SimpleGraph V}
  {P B Q : Part X} {s : X → Bool} {c : V → Bool} {D : ℕ}

/-- In a connected graph, descend towards one fixed `a ∈ Q.verts`, taking the
first step of a shortest walk to `a`. No assumptions on the roots of `Q` or on
the connectedness of `Q.verts` itself are needed. -/
noncomputable def parentOrderOfConnected (Q : Part X) (hconn : T.Connected)
    (hne : Q.verts.Nonempty) : Q.ParentOrder T := by
  let a := hne.choose
  have ha : a ∈ Q.verts := hne.choose_spec
  let w (x : X) := (hconn.exists_walk_length_eq_dist x a).choose
  have hw (x : X) : (w x).length = T.dist x a := (hconn.exists_walk_length_eq_dist x a).choose_spec
  have hp (x : X) (hx : x ∉ Q.verts) : 0 < (w x).length := by
    rw [hw]
    exact hconn.pos_dist_of_ne (fun h ↦ hx (h ▸ ha))
  refine ⟨fun x ↦ (w x).snd, fun x ↦ T.dist x a, ?_, ?_⟩
  · intro x hx
    exact (Walk.adj_snd (Walk.not_nil_iff_lt_length.mpr (hp x hx))).symm
  · intro x hx
    have ht := dist_le (w x).tail
    rw [Walk.length_tail, hw] at ht
    have hpos := hp x hx
    rw [hw] at hpos
    omega

/-- View the labels and roots of `Q` inside the vertex type of `B`. -/
noncomputable def within (B Q : Part X) : Part B.verts :=
  open Classical in ⟨Q.verts.subtype (· ∈ B.verts), Q.roots.subtype (· ∈ B.verts)⟩

@[simp] theorem mem_within_verts {x : B.verts} :
    x ∈ (within B Q).verts ↔ x.val ∈ Q.verts := by
  classical
  exact mem_subtype

@[simp] theorem card_within_verts (h : Q.verts ⊆ B.verts) :
    (within B Q).verts.card = Q.verts.card := by
  classical
  simp only [within, card_subtype, filter_eq_self.mpr h]

theorem nonempty_within_verts (h : Q.verts ⊆ B.verts) (hne : Q.verts.Nonempty) :
    (within B Q).verts.Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨⟨x, h hx⟩, mem_within_verts.mpr hx⟩

section Degree

variable [Fintype V] [DecidableRel G.Adj]

/-- A family of placements agreeing on `U.verts` injects, by forgetting the
shore proof, into one of `Piece.extension_bound`'s fibers of ordinary copies. -/
theorem card_placements_agree_le (U : Part P.verts) (parents : U.ParentOrder (Shape P T))
    (hD : ∀ v, G.degree v ≤ D) (F : Finset (Placement T P G s c))
    (hfix : ∀ f ∈ F, ∀ g ∈ F, ∀ x ∈ U.verts, f.val x = g.val x) :
    F.card ≤ D ^ (P.verts.card - U.verts.card) := by
  classical
  by_cases hn : F.Nonempty
  · obtain ⟨f₀, h₀⟩ := hn
    let forget : Placement T P G s c ↪ Copy (Shape P T) G := Function.Embedding.subtype _
    have hb := U.extension_bound (T := Shape P T) (G := G) parents hD (U.restrict f₀.val)
    have hcard : Fintype.card (P.verts : Set X) = P.verts.card := Fintype.card_coe P.verts
    rw [hcard] at hb
    rw [← card_map forget (s := F)]
    refine (card_le_card ?_).trans hb
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_map.mp hf
    simp only [mem_filter, mem_univ, true_and]
    exact Copy.ext fun x ↦ hfix g hg f₀ h₀ x.val x.prop
  · simp [not_nonempty_iff_eq_empty.mp hn]

/-- Maximum number of extensions of a prescribed oriented placement. -/
theorem cut_fiber_bound (h : Q.verts ⊆ B.verts) (parents : (within B Q).ParentOrder (Shape B T))
    (hD : ∀ v, G.degree v ≤ D) (g : Placement T Q G s c) :
    open Classical in
    #{f : Placement T B G s c | cut h f = g} ≤ D ^ (B.verts.card - Q.verts.card) := by
  classical
  rw [← card_within_verts h]
  apply card_placements_agree_le (within B Q) parents hD
  intro f hf f' hf' x hx
  let y : Q.verts := ⟨x.val, mem_within_verts.mp hx⟩
  exact congrArg (fun k : Placement T Q G s c ↦ k.val y)
    ((mem_filter.mp hf).2.trans (mem_filter.mp hf').2.symm)

/-- Count extensions of any property of the restricted placement. -/
theorem bound_lifts (h : Q.verts ⊆ B.verts) (parents : (within B Q).ParentOrder (Shape B T))
    (hD : ∀ v, G.degree v ≤ D) (p : Placement T Q G s c → Prop) :
    open Classical in
    #{f : Placement T B G s c | p (cut h f)} ≤
      D ^ (B.verts.card - Q.verts.card) * #{g : Placement T Q G s c | p g} := by
  classical
  apply Finset.card_le_mul_card_image_of_maps_to (f := cut h)
  · exact fun f hf ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2⟩
  · intro g _
    have hb := cut_fiber_bound h parents hD g
    refine (card_le_card ?_).trans hb
    exact filter_subset_filter (fun f : Placement T B G s c ↦ cut h f = g) (filter_subset ..)

/-- Local degree upper bound: choose the value at the distinguished label in
`S`, then use at most one degree factor per remaining label. -/
theorem card_placements_at_mem_le (hconn : (Shape P T).Connected) (z : P.verts) (S : Finset V)
    (hD : ∀ v, G.degree v ≤ D) :
    open Classical in
    #{f : Placement T P G s c | f.val z ∈ S} ≤ S.card * D ^ (P.verts.card - 1) := by
  classical
  let U : Part P.verts := ⟨{z}, ∅⟩
  have hpar := parentOrderOfConnected U hconn ⟨z, mem_singleton_self _⟩
  have hU : U.verts.card = 1 := card_singleton _
  rw [Nat.mul_comm S.card, ← hU]
  apply card_le_mul_card_image_of_maps_to (f := fun f : Placement T P G s c ↦ f.val z)
  · exact fun f hf ↦ (mem_filter.mp hf).2
  · intro v _
    apply card_placements_agree_le U hpar hD
    intro f hf g hg x hx
    obtain rfl : x = z := mem_singleton.mp hx
    exact (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm

/-- Global degree upper bound for a connected shape (including a singleton). -/
theorem card_placements_le (hconn : (Shape P T).Connected) (hD : ∀ v, G.degree v ≤ D) :
    open Classical in
    Fintype.card (Placement T P G s c) ≤ Fintype.card V * D ^ (P.verts.card - 1) := by
  classical
  simpa using card_placements_at_mem_le (s := s) (c := c) hconn hconn.nonempty.some univ hD

end Degree

/-- Every strictly enlarged, still proper, kernel on `B` looks exactly like
some family member's root set when inspected on that member's labels. In
particular, roots of `B` outside `B.verts` play no role. -/
def ExposesOn (B : Part X) (fam : Finset (Part X)) : Prop :=
  open Classical in ∀ K : Finset X, B.verts ∩ B.roots ⊂ K → K ⊂ B.verts →
    ∃ Q ∈ fam, ∀ x ∈ Q.verts, x ∈ K ↔ x ∈ Q.roots

/-- For a family of placements it suffices to verify the kernel on distinct
layers: the diagonal case holds by injectivity of each placement. -/
def Bundle.ofCross {t : ℕ} (lay : Fin t → Placement T P G s c)
    (cross : ∀ ⦃i j⦄, i ≠ j → ∀ x y : P.verts,
      (lay i).val x = (lay j).val y ↔ x = y ∧ x.val ∈ P.roots) : Bundle T P G s c t where
  lay := lay
  ker i j x y := by
    by_cases hij : i = j
    · subst j
      simp only [true_or, and_true]
      exact ⟨fun h ↦ (lay i).val.injective h, fun h ↦ congrArg (lay i).val h⟩
    · simpa only [hij, false_or] using cross hij x y

/-- From enough distinct placements agreeing on the pins of `B`, extract either
an oriented bundle of `B` or an ample oriented cut of one of the placements.
The labelled sunflower is taken on `B.verts`, not on the ambient type `X`. -/
theorem many_placements_alternative (T : SimpleGraph X) (B : Part X) (fam : Finset (Part X))
    (hsub : ∀ Q ∈ fam, Q.verts ⊆ B.verts) (hobs : ExposesOn B fam) (A t : ℕ) :
    ∃ N : ℕ, ∀ {V : Type v} (s : X → Bool) (c : V → Bool) (G : SimpleGraph V)
      (f : Fin N ↪ Placement T B G s c),
      (∀ i j (x : B.verts), x.val ∈ B.roots → (f i).val x = (f j).val x) →
      Nonempty (Bundle T B G s c t) ∨
        ∃ (i : Fin N) (Q : Part X) (hQ : Q ∈ fam), Ample A (cut (hsub Q hQ) (f i)) := by
  classical
  let L := max A t + 3
  have hA : A ≤ L := by dsimp [L]; omega
  have ht : t ≤ L := by dsimp [L]; omega
  obtain ⟨N, hN⟩ := Sunflower.labelled.{u,v} (J := B.verts) L (by dsimp [L]; omega)
  use N
  intro V s c G f hpin
  obtain ⟨g, M, hM⟩ := hN (fun i ↦ (f i).val.toEmbedding)
  let K := M.map (Function.Embedding.subtype (· ∈ B.verts))
  have memK (x : B.verts) : x.val ∈ K ↔ x ∈ M := mem_map' _
  have cross ⦃i j : Fin L⦄ (hij : i ≠ j) (x y : B.verts) :
      (f (g i)).val x = (f (g j)).val y ↔ x = y ∧ x.val ∈ K := by
    rw [memK]
    exact hM hij x y
  let i₀ : Fin L := ⟨0, by dsimp [L]; omega⟩
  let i₁ : Fin L := ⟨1, by dsimp [L]; omega⟩
  have h01 : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hR : B.verts ∩ B.roots ⊆ K := by
    intro x hx
    obtain ⟨hv, hr⟩ := mem_inter.mp hx
    exact ((cross h01 ⟨x, hv⟩ ⟨x, hv⟩).mp (hpin _ _ _ hr)).2
  have proper : K ⊂ B.verts := by
    apply ssubset_of_subset_of_ne
    · intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact y.prop
    · intro he
      apply h01
      apply g.injective
      apply f.injective
      apply Subtype.ext
      exact Copy.ext fun x ↦ (cross h01 x x).mpr ⟨rfl, by rw [he]; exact x.prop⟩
  by_cases hK : B.verts ∩ B.roots = K
  · left
    let q := Fin.castLEEmb ht
    refine ⟨Bundle.ofCross (fun i ↦ f (g (q i))) ?_⟩
    intro i j hij x y
    simpa only [← hK, mem_inter, x.prop, true_and] using cross (q.injective.ne hij) x y
  · right
    obtain ⟨Q, hQ, matchQ⟩ := hobs K (ssubset_of_subset_of_ne hR hK) proper
    let q := Fin.castLEEmb hA
    let inc : Q.verts ↪ B.verts :=
      ⟨fun x ↦ ⟨x.val, hsub Q hQ x.prop⟩, fun _ _ e ↦ Subtype.ext (congrArg (fun z : B.verts ↦ z.val) e)⟩
    let row (i : Fin A) := cut (hsub Q hQ) (f (g (q i)))
    have crossQ ⦃i j : Fin A⦄ (hij : i ≠ j) (x y : Q.verts) :
        (row i).val x = (row j).val y ↔ x = y ∧ x.val ∈ Q.roots := by
      change (f (g (q i))).val (inc x) = (f (g (q j))).val (inc y) ↔ _
      rw [cross (q.injective.ne hij)]
      exact and_congr inc.injective.eq_iff (matchQ x.val x.prop)
    refine ⟨g i₀, Q, hQ, Bundle.ofCross row crossQ, ?_⟩
    intro i x hx
    change (f (g (q i))).val (inc x) = (f (g i₀)).val (inc x)
    by_cases he : q i = i₀
    · rw [he]
    · exact (cross he _ _).mpr ⟨rfl, (matchQ x.val x.prop).mpr hx⟩

/-- Count by tags when `C` cannot contain `N` distinct objects of the same tag. -/
private lemma card_le_of_no_uniform_family {Y W : Type*} [Fintype W] (N : ℕ)
    (C : Finset Y) (tag : Y → W) (exclude : ∀ f : Fin N ↪ Y, (∀ i, f i ∈ C) →
      (∀ i j, tag (f i) = tag (f j)) → False) : C.card ≤ N * Fintype.card W := by
  classical
  rw [← card_univ (α := W)]
  apply card_le_mul_card_image_of_maps_to (f := tag) (fun _ _ ↦ mem_univ _)
  intro x _
  by_contra! hh
  let F := C.filter (fun y ↦ tag y = x)
  have hn : Fintype.card (Fin N) ≤ Fintype.card F := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using hh.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  let f := e.trans (Function.Embedding.subtype (· ∈ F))
  have hF (i : Fin N) : f i ∈ C ∧ tag (f i) = x := mem_filter.mp (e i).prop
  exact exclude f (fun i ↦ (hF i).1) (fun i j ↦ (hF i).2.trans (hF j).2.symm)

/-- The oriented obstruction count, in its parent-order form. This version can
also handle disconnected shapes, provided the required orders exist. The
coefficient of each ample-piece count is independent of `A` and `t`. -/
theorem bound_placements_of_parentOrders (T : SimpleGraph X) (B : Part X)
    (fam : Finset (Part X)) (hsub : ∀ Q ∈ fam, Q.verts ⊆ B.verts) (hobs : ExposesOn B fam)
    (parents : ∀ Q ∈ fam, (within B Q).ParentOrder (Shape B T)) (A t : ℕ) :
    ∃ N : ℕ, ∀ {V : Type v} [Fintype V] (s : X → Bool) (c : V → Bool)
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
      (∀ v, G.degree v ≤ D) → ¬ Nonempty (Bundle T B G s c t) →
      open Classical in
      Fintype.card (Placement T B G s c) ≤ N * (Fintype.card V) ^ (B.verts ∩ B.roots).card +
        ∑ Q ∈ fam, D ^ (B.verts.card - Q.verts.card) * #{g : Placement T Q G s c | Ample A g} := by
  classical
  obtain ⟨N, hN⟩ := many_placements_alternative.{u,v} T B fam hsub hobs A t
  use N
  intro V _ s c G _ D hD hfree
  let bad (q : fam) := univ.filter fun f : Placement T B G s c ↦ Ample A (cut (hsub q q.prop) f)
  let hits := fam.attach.biUnion bad
  let clean := hitsᶜ
  let R := B.verts ∩ B.roots
  let tag (f : Placement T B G s c) : R → V :=
    fun x ↦ f.val ⟨x.val, (mem_inter.mp x.prop).1⟩
  -- Each fiber of root tuples among the clean placements has size at most N.
  have hc : clean.card ≤ N * (Fintype.card V) ^ (B.verts ∩ B.roots).card := by
    have htuples : Fintype.card (R → V) = (Fintype.card V) ^ (B.verts ∩ B.roots).card := by simp [R]
    rw [← htuples]
    apply card_le_of_no_uniform_family N clean tag
    intro f hclean same
    obtain forb | ⟨i, Q, hQ, hamp⟩ := hN s c G f (by
      intro i j u hu
      exact congrFun (same i j) ⟨u.val, mem_inter.mpr ⟨u.prop, hu⟩⟩)
    · exact hfree forb
    · have outside : f i ∉ hits := by simpa only [clean, mem_compl] using hclean i
      apply outside
      apply mem_biUnion.mpr
      refine ⟨⟨Q, hQ⟩, mem_attach _ _, ?_⟩
      simp only [bad, mem_filter, mem_univ, true_and]
      exact hamp
  -- Charge a placement with an ample cut to at least one member of the family.
  let wt (Q : Part X) := D ^ (B.verts.card - Q.verts.card) * #{g : Placement T Q G s c | Ample A g}
  have hhits : hits.card ≤ ∑ Q ∈ fam, wt Q := calc
    _ ≤ ∑ q ∈ fam.attach, (bad q).card := card_biUnion_le
    _ ≤ ∑ q ∈ fam.attach, wt q.val := sum_le_sum fun q _ ↦
      bound_lifts (hsub q q.prop) (parents q q.prop) hD (Ample A)
    _ = _ := sum_attach fam wt
  have split : clean.card + hits.card = Fintype.card (Placement T B G s c) := card_compl_add_card hits
  exact split ▸ Nat.add_le_add hc hhits

/-- Oriented obstruction count for a connected shape. It is enough for each
family member to have one label; its induced subgraph need not be connected.
The choices of the host, its degree bound, and both shore functions all come
*after* the sunflower threshold `N`. -/
theorem bound_placements (T : SimpleGraph X) (B : Part X) (fam : Finset (Part X))
    (hsub : ∀ Q ∈ fam, Q.verts ⊆ B.verts) (hobs : ExposesOn B fam)
    (hconn : (Shape B T).Connected) (hne : ∀ Q ∈ fam, Q.verts.Nonempty) (A t : ℕ) :
    ∃ N : ℕ, ∀ {V : Type v} [Fintype V] (s : X → Bool) (c : V → Bool)
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
      (∀ v, G.degree v ≤ D) → ¬ Nonempty (Bundle T B G s c t) →
      open Classical in
      Fintype.card (Placement T B G s c) ≤ N * (Fintype.card V) ^ (B.verts ∩ B.roots).card +
        ∑ Q ∈ fam, D ^ (B.verts.card - Q.verts.card) * #{g : Placement T Q G s c | Ample A g} :=
  bound_placements_of_parentOrders T B fam hsub hobs (fun Q hQ ↦
    parentOrderOfConnected (within B Q) hconn (nonempty_within_verts (hsub Q hQ) (hne Q hQ))) A t

end Erdos571.Port
