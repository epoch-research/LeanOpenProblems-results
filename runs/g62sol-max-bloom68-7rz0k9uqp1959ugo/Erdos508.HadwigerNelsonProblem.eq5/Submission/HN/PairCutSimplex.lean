import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Homotopy.Contractible

/-! # The barycentric graph skeleton

A point consists of simplex weights on a single vertex or an edge. Vertex
maps that may collapse edges give continuous pushforwards. Sliding the
weight of a leaf to its unique neighbor contracts all finite trees, and
reduces a triangle with a pendant edge to the triangle skeleton.
-/

open Set Function ContinuousMap
open scoped unitInterval

namespace HN.PairCut

noncomputable section

universe u v w

variable {V : Type u} {W : Type v} {Z : Type w}
variable [Fintype V] [Fintype W] [Fintype Z]

/-- The simplex graph consisting of barycentric weights on the vertices and edges of `G`. -/
def skeleton (G : SimpleGraph V) : Set (V → ℝ) :=
  {w | w ∈ stdSimplex ℝ V ∧ ∃ a b : V, (a = b ∨ G.Adj a b) ∧ ∀ x, x ≠ a → x ≠ b → w x = 0}

/-- The finite positive coordinate set of a barycentric vector. -/
def positiveSupport (w : V → ℝ) : Finset V := Finset.univ.filter fun v ↦ 0 < w v

@[simp] theorem mem_positiveSupport (w : V → ℝ) (i : V) :
    i ∈ positiveSupport w ↔ 0 < w i := by simp [positiveSupport]

theorem positiveSupport_nonempty {w : V → ℝ} (hw : w ∈ stdSimplex ℝ V) : (positiveSupport w).Nonempty := by
  by_contra hn
  have hn' : ∀ i, w i = 0 := fun i ↦ le_antisymm
    (le_of_not_gt fun h ↦ hn ⟨i,(mem_positiveSupport w i).mpr h⟩) (hw.1 i)
  have hs := hw.2
  simp [hn'] at hs

/-- For a simplex point, membership in the graph tests just the positive coordinates. -/
theorem mem_skeleton_iff (G : SimpleGraph V) (w : V → ℝ) :
    w ∈ skeleton G ↔ w ∈ stdSimplex ℝ V ∧ (positiveSupport w).card ≤ 2 ∧
      ∀ a b, a ≠ b → 0 < w a → 0 < w b → G.Adj a b := by
  classical
  constructor
  · rintro ⟨hw,a,b,hab,hzero⟩
    have hsub : positiveSupport w ⊆ ({a,b} : Finset V) := by
      intro x hx
      by_contra h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      have hp := (mem_positiveSupport w x).mp hx
      rw [hzero x h.1 h.2] at hp
      exact (lt_irrefl 0) hp
    refine ⟨hw,(Finset.card_le_card hsub).trans Finset.card_le_two,?_⟩
    intro c d hcd hc hd
    have hc' := hsub ((mem_positiveSupport w c).mpr hc)
    have hd' := hsub ((mem_positiveSupport w d).mpr hd)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc' hd'
    rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
    · exact (hcd rfl).elim
    · exact hab.resolve_left hcd
    · exact (hab.resolve_left hcd.symm).symm
    · exact (hcd rfl).elim
  · rintro ⟨hw,hcard,hG⟩
    have hp := Finset.card_pos.mpr (positiveSupport_nonempty hw)
    have hc : (positiveSupport w).card = 1 ∨ (positiveSupport w).card = 2 := by omega
    refine ⟨hw, ?_⟩
    have hzero (x : V) (hx : x ∉ positiveSupport w) : w x = 0 :=
      le_antisymm (le_of_not_gt fun h ↦ hx ((mem_positiveSupport w x).mpr h)) (hw.1 x)
    rcases hc with h | h
    · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
      exact ⟨a,a,Or.inl rfl,fun x hx _ ↦ hzero x (by simpa only [ha, Finset.mem_singleton])⟩
    · obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp h
      refine ⟨a,b,Or.inr (hG a b hab ?_ ?_),?_⟩
      · exact (mem_positiveSupport w a).mp (by rw [he]; simp)
      · exact (mem_positiveSupport w b).mp (by rw [he]; simp)
      · exact fun x ha hb ↦ hzero x (by simp [he, ha, hb])

/-- Push weights forward along a map on vertices by adding weights in each fiber. -/
def push (f : V → W) (w : V → ℝ) : W → ℝ := FunOnFinite.linearMap ℝ ℝ f w

@[fun_prop] theorem continuous_push (f : V → W) : Continuous (push f) :=
  FunOnFinite.continuous_linearMap ℝ ℝ f

theorem push_mem_stdSimplex (f : V → W) {w : V → ℝ} (hw : w ∈ stdSimplex ℝ V) :
    push f w ∈ stdSimplex ℝ W := stdSimplex.image_linearMap f (mem_image_of_mem _ hw)

@[simp] theorem push_id (w : V → ℝ) : push id w = w := by
  simp [push, FunOnFinite.linearMap_id]

theorem push_comp (g : W → Z) (f : V → W) (w : V → ℝ) : push g (push f w) = push (g ∘ f) w := by
  simp [push, FunOnFinite.linearMap_comp]

/-- A pushforward cannot create weight outside the image of the nonzero coordinates. -/
theorem push_zero_of_fiber {f : V → W} {w : V → ℝ} {j : W} (h : ∀ i, f i = j → w i = 0) :
    push f w j = 0 := by
  classical
  rw [push, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun i hi ↦ h i (Finset.mem_filter.mp hi).2

theorem push_zero_of_two {f : V → W} {w : V → ℝ} {a b : V}
    (hw : ∀ x, x ≠ a → x ≠ b → w x = 0) {j : W} (ha : j ≠ f a) (hb : j ≠ f b) :
    push f w j = 0 := by
  apply push_zero_of_fiber
  intro i hi
  exact hw i (fun h ↦ ha (h ▸ hi.symm)) (fun h ↦ hb (h ▸ hi.symm))

/-- Positive pushforward weight has a positive preimage. -/
theorem exists_of_push_pos {f : V → W} {w : V → ℝ} {j : W} (h : 0 < push f w j) :
    ∃ i, f i = j ∧ 0 < w i := by
  classical
  by_contra! hn
  apply not_le_of_gt h
  rw [push, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_nonpos fun i hi ↦ hn i (Finset.mem_filter.mp hi).2

theorem push_pos_of {f : V → W} {w : V → ℝ} (h₀ : ∀ i, 0 ≤ w i) {i : V} (hi : 0 < w i) :
    0 < push f w (f i) := by
  classical
  rw [push, FunOnFinite.linearMap_apply_apply]
  exact hi.trans_le (Finset.single_le_sum (fun j _ ↦ h₀ j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩))

/-- A vertex map is allowed to collapse an edge to a vertex. -/
protected abbrev Respects (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  ∀ a b, G.Adj a b → f a = f b ∨ H.Adj (f a) (f b)

theorem push_mem_skeleton {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    (hf : PairCut.Respects G H f) {w : V → ℝ} (hw : w ∈ skeleton G) : push f w ∈ skeleton H := by
  obtain ⟨hstd,a,b,hab,hzero⟩ := hw
  refine ⟨push_mem_stdSimplex f hstd, f a, f b, ?_, fun _ ha hb ↦ push_zero_of_two hzero ha hb⟩
  exact hab.elim (fun he ↦ Or.inl (congrArg f he)) (hf a b)

/-- The continuous pushforward of a map that sends each edge to a vertex or edge. -/
def skeletonMap {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : PairCut.Respects G H f) : C(skeleton G, skeleton H) where
  toFun w := ⟨push f w.val, push_mem_skeleton hf w.property⟩
  continuous_toFun := ((continuous_push f).comp continuous_subtype_val).subtype_mk _

@[simp] theorem skeletonMap_val {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : PairCut.Respects G H f) (x : skeleton G) : (skeletonMap f hf x).val = push f x.val := rfl

omit [Fintype V] [Fintype W] in
theorem respects_top (G : SimpleGraph V) (f : V → W) : PairCut.Respects G (⊤ : SimpleGraph W) f := by
  intro a b _
  exact (eq_or_ne (f a) (f b)).imp_right id

theorem skeletonMap_comp_eq {G : SimpleGraph V} {H : SimpleGraph W} {J : SimpleGraph Z}
    {f : V → W} {g : W → Z} {k : V → Z}
    (hf : PairCut.Respects G H f) (hg : PairCut.Respects H J g) (hk : PairCut.Respects G J k)
    (he : g ∘ f = k) : (skeletonMap g hg).comp (skeletonMap f hf) = skeletonMap k hk := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact (push_comp g f x.val).trans (congrArg (fun l ↦ push l x.val) he)

@[simp] theorem skeletonMap_id (G : SimpleGraph V) (hf : PairCut.Respects G G id) :
    skeletonMap id hf = ContinuousMap.id (skeleton G) := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (push_id x.val)

/-- A common allowed edge containing both the source and image endpoints lets us interpolate
linearly in barycentric coordinates without ever entering a two-dimensional face. -/
theorem homotopic_id_skeletonMap {G : SimpleGraph V} {f : V → V} (hf : PairCut.Respects G G f)
    (hfaces : ∀ a b, (a = b ∨ G.Adj a b) → ∃ c d, (c = d ∨ G.Adj c d) ∧
      (a = c ∨ a = d) ∧ (b = c ∨ b = d) ∧ (f a = c ∨ f a = d) ∧ (f b = c ∨ f b = d)) :
    (ContinuousMap.id (skeleton G)).Homotopic (skeletonMap f hf) := by
  let k (z : I × skeleton G) := (1 - (z.1 : ℝ)) • z.2.val + (z.1 : ℝ) • push f z.2.val
  have hk (z : I × skeleton G) : k z ∈ skeleton G := by
    obtain ⟨hw,a,b,hab,hzero⟩ := z.2.property
    obtain ⟨c,d,hcd,ha,hb,hfa,hfb⟩ := hfaces a b hab
    refine ⟨convex_stdSimplex ℝ V hw (push_mem_stdSimplex f hw)
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 _), c, d, hcd, ?_⟩
    intro i hic hid
    have hn (j : V) (hj : j = c ∨ j = d) : i ≠ j := by
      rcases hj with rfl | rfl <;> assumption
    have hz := hzero i (hn a ha) (hn b hb)
    have hpush := push_zero_of_two hzero (hn (f a) hfa) (hn (f b) hfb)
    simp [k, hz, hpush]
  have hc : Continuous k := by unfold k; fun_prop
  refine ⟨{ toFun := fun z ↦ ⟨k z, hk z⟩
            continuous_toFun := hc.subtype_mk _
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    apply Subtype.ext
    change k (0,x) = x.val
    simp [k]
  · intro x
    apply Subtype.ext
    change k (1,x) = push f x.val
    simp [k]

/-- The vertex map sending a pendant vertex to its sole neighbor, fixing all others. -/
def collapseLeaf [DecidableEq V] (leaf hub : V) (a : V) : V := if a = leaf then hub else a

omit [Fintype V] in
private theorem collapseLeaf_faces [DecidableEq V] {G : SimpleGraph V} {l r : V}
    (hlr : G.Adj l r) (hu : ∀ a, G.Adj l a → a = r) (a b : V) (hab : a = b ∨ G.Adj a b) :
    ∃ c d, (c = d ∨ G.Adj c d) ∧ (a = c ∨ a = d) ∧ (b = c ∨ b = d) ∧
      (collapseLeaf l r a = c ∨ collapseLeaf l r a = d) ∧
      (collapseLeaf l r b = c ∨ collapseLeaf l r b = d) := by
  by_cases ha : a = l
  · subst a
    have hb : b = l ∨ b = r := hab.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (hu _ h))
    rcases hb with hb | hb
    · exact ⟨l,r,Or.inr hlr,by simp [collapseLeaf, hb]⟩
    · exact ⟨l,r,Or.inr hlr,by simp [collapseLeaf, hb, hlr.ne.symm]⟩
  by_cases hb : b = l
  · subst b
    have har := hu a ((hab.resolve_left ha).symm)
    subst a
    exact ⟨l,r,Or.inr hlr,by simp [collapseLeaf, hlr.ne.symm]⟩
  exact ⟨a,b,hab,by simp [collapseLeaf, ha, hb]⟩

omit [Fintype V] in
theorem respects_collapseLeaf [DecidableEq V] {G : SimpleGraph V} {l r : V}
    (hu : ∀ a, G.Adj l a → a = r) : PairCut.Respects G G (collapseLeaf l r) := by
  intro a b hab
  by_cases ha : a = l
  · subst a
    obtain rfl := hu b hab
    exact Or.inl (by simp [collapseLeaf, hab.ne.symm])
  by_cases hb : b = l
  · subst b
    obtain rfl := hu a hab.symm
    exact Or.inl (by simp [collapseLeaf, hab.ne])
  exact Or.inr (by simpa [collapseLeaf, ha, hb] using hab)

/-- The explicit edge slide from the identity to the leaf-collapse map. -/
theorem homotopic_collapseLeaf [DecidableEq V] {G : SimpleGraph V} {l r : V}
    (hlr : G.Adj l r) (hu : ∀ a, G.Adj l a → a = r) :
    (ContinuousMap.id (skeleton G)).Homotopic (skeletonMap (collapseLeaf l r) (respects_collapseLeaf hu)) :=
  homotopic_id_skeletonMap _ (collapseLeaf_faces hlr hu)

/-- The unique remaining neighbor receives the removed leaf's coordinate. -/
def foldLeaf [DecidableEq V] {l r : V} (hne : l ≠ r) (a : V) : ({l}ᶜ : Set V) :=
  ⟨collapseLeaf l r a, by
    change collapseLeaf l r a ≠ l
    by_cases h : a = l <;> simp [collapseLeaf, h, hne.symm]⟩

/-- The induced graph on vertices other than the leaf. -/
abbrev eraseLeaf (G : SimpleGraph V) (l : V) := G.induce ({l}ᶜ : Set V)

omit [Fintype V] in
theorem respects_foldLeaf [DecidableEq V] {G : SimpleGraph V} {l r : V}
    (hlr : G.Adj l r) (hu : ∀ a, G.Adj l a → a = r) :
    PairCut.Respects G (eraseLeaf G l) (foldLeaf hlr.ne) := by
  intro a b h
  exact (respects_collapseLeaf hu a b h).imp Subtype.ext SimpleGraph.induce_adj.mpr

omit [Fintype V] in
theorem respects_eraseLeaf_inclusion (G : SimpleGraph V) (l : V) :
    PairCut.Respects (eraseLeaf G l) G Subtype.val := fun _ _ h ↦ Or.inr (SimpleGraph.induce_adj.mp h)

/-- Sliding the leaf is a homotopy to the inclusion after the fold onto the pruned graph. -/
theorem homotopic_eraseLeaf [DecidableEq V] {G : SimpleGraph V} {l r : V}
    (hlr : G.Adj l r) (hu : ∀ a, G.Adj l a → a = r) :
    (ContinuousMap.id (skeleton G)).Homotopic
      ((skeletonMap Subtype.val (respects_eraseLeaf_inclusion G l)).comp
        (skeletonMap (foldLeaf hlr.ne) (respects_foldLeaf hlr hu))) := by
  rw [skeletonMap_comp_eq _ _ (respects_collapseLeaf hu) rfl]
  exact homotopic_collapseLeaf hlr hu

/-- The barycentric skeleton of a finite tree is contractible. The induction is
by pruning a leaf and uses the explicit leaf homotopy, not graph fundamental groups. -/
theorem contractible_skeleton_of_isTree {G : SimpleGraph V} (hG : G.IsTree) :
    ContractibleSpace (skeleton G) := by
  classical
  let C (n : ℕ) := ∀ {U : Type u} [Fintype U], Fintype.card U = n →
    ∀ T : SimpleGraph U, T.IsTree → ContractibleSpace (skeleton T)
  suffices h : ∀ n, C n from h _ rfl G hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U inst hn T hT
    by_cases hNT : Nontrivial U
    · have := hNT
      obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨r, hlr, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
      have ht' : (eraseLeaf T l).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩
      have hlt : Fintype.card ({l}ᶜ : Set U) < n := by
        rw [← hn]
        apply Fintype.card_lt_of_injective_of_notMem (Subtype.val : ({l}ᶜ : Set U) → U)
          Subtype.val_injective (b := l)
        rintro ⟨x,hx⟩
        exact x.property (mem_singleton_iff.mpr hx)
      have : ContractibleSpace (skeleton (eraseLeaf T l)) := ih _ hlt rfl _ ht'
      let f := skeletonMap (foldLeaf hlr.ne) (respects_foldLeaf hlr hu)
      let g := skeletonMap Subtype.val (respects_eraseLeaf_inclusion T l)
      have hh : (ContinuousMap.id (skeleton T)).Homotopic (g.comp f) := homotopic_eraseLeaf hlr hu
      have hc : (g.comp f).Nullhomotopic := by
        simpa only [ContinuousMap.id_comp] using
          ((id_nullhomotopic (skeleton (eraseLeaf T l))).comp_left f).comp_right g
      obtain ⟨z,hz⟩ := hc
      exact (contractible_iff_id_nullhomotopic _).mpr ⟨z, hh.trans hz⟩
    · have : Subsingleton U := not_nontrivial_iff_subsingleton.mp hNT
      have : Nonempty U := hT.connected.nonempty
      inhabit U
      have : Nonempty (skeleton T) := ⟨⟨Pi.single default 1, single_mem_stdSimplex ℝ default,
        default, default, Or.inl rfl, fun x hx _ ↦ (hx (Subsingleton.elim x default)).elim⟩⟩
      have : Subsingleton (skeleton T) := by
        constructor
        intro a b
        have ha := a.property.1
        have hb := b.property.1
        rw [stdSimplex_unique, Set.mem_singleton_iff] at ha hb
        exact Subtype.ext (ha.trans hb.symm)
      infer_instance

/-- In particular a loop, or any continuous map, into the surviving tree is nullhomotopic. -/
theorem nullhomotopic_to_tree_skeleton {G : SimpleGraph V} (hG : G.IsTree)
    {X : Type*} [TopologicalSpace X] (f : C(X, skeleton G)) : f.Nullhomotopic := by
  have := contractible_skeleton_of_isTree hG
  simpa only [ContinuousMap.id_comp] using (id_nullhomotopic (skeleton G)).comp_left f

end
end HN.PairCut
