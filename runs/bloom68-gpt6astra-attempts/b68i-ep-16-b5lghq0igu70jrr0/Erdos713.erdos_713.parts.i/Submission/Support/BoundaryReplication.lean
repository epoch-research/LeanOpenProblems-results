import Submission.Support.FinitePatternCleanup

/-!
# Finite-pattern cleanup and replication over a fixed boundary

The profiles record a subset of forbidden vertices and a partial map to the
boundary. Surviving profiles can be embedded avoiding any further `|V(F)|`
vertices. An alleged forbidden copy in replicated blocks can therefore be
lifted back to the original host, one block at a time.
-/

namespace Erdos713
namespace BoundaryReplication

open SimpleGraph
open scoped Classical

noncomputable section

abbrev Profile (V W : Type*) (S : Finset W) := Finset V × (V → Option S)

/-- A copy of one partial pattern, including all its adjacency requirements to
the fixed boundary. No conditions are imposed on edges to ignored vertices. -/
structure PartialCopy {V W : Type*} (F : SimpleGraph V) (G : SimpleGraph W)
    (S D : Finset W) (p : Profile V W S) where
  toFun : p.1 → W
  injective : Function.Injective toFun
  avoid : ∀ v, toFun v ∉ S ∧ toFun v ∉ D
  map_adj : ∀ {u v : p.1}, F.Adj (u : V) (v : V) → G.Adj (toFun u) (toFun v)
  boundary_adj : ∀ (u : p.1) (v : V) (a : S), p.2 v = some a → F.Adj (u : V) v → G.Adj (toFun u) a

lemma occurs_antitone {V W : Type*} {F : SimpleGraph V} {G : SimpleGraph W}
    {S D E : Finset W} {p : Profile V W S} (hDE : D ⊆ E) :
    Nonempty (PartialCopy F G S E p) → Nonempty (PartialCopy F G S D p) := by
  rintro ⟨f⟩
  exact ⟨{ f with avoid := fun v => ⟨(f.avoid v).1, fun h => (f.avoid v).2 (hDE h)⟩ }⟩

/-- Simultaneous robustness of all partial patterns. -/
def Robust {V W : Type*} [Fintype V] (F : SimpleGraph V) (G : SimpleGraph W)
    (S D : Finset W) : Prop :=
  ∀ p : Profile V W S, Nonempty (PartialCopy F G S D p) →
    ∀ X : Finset W, Disjoint S X → X.card ≤ Fintype.card V →
      Nonempty (PartialCopy F G S (D ∪ X) p)

/-- A uniform bound on the number of deleted vertices. -/
def cleanupBound (h s : ℕ) : ℕ := h * (2 ^ h * (s + 1) ^ h)

lemma cleanupBound_mono (h : ℕ) : Monotone (cleanupBound h) := by
  intro s t hst
  dsimp [cleanupBound]
  gcongr

/-- Every boundary admits a small cleanup making all surviving profiles robust. -/
theorem exists_cleanup {V W : Type*} [Fintype V] [Fintype W]
    (F : SimpleGraph V) (G : SimpleGraph W) (S : Finset W) :
    ∃ D : Finset W, Disjoint S D ∧
      D.card ≤ cleanupBound (Fintype.card V) S.card ∧ Robust F G S D := by
  classical
  obtain ⟨D, hDA, hcard, hrob⟩ := FinitePatternCleanup.clean
    (Finset.univ : Finset (Profile V W S)) (Finset.univ \ S) (Fintype.card V)
    (fun p D => Nonempty (PartialCopy F G S D p))
    (fun _ _ _ h => occurs_antitone h)
  have hdis : Disjoint S D := by
    rw [Finset.disjoint_left]
    intro x hx hxD
    exact (Finset.mem_sdiff.mp (hDA hxD)).2 hx
  refine ⟨D, hdis, ?_, ?_⟩
  · simpa [cleanupBound, Profile, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_finset, Fintype.card_option] using hcard
  · intro p hp X hSX hX
    apply hrob p (Finset.mem_univ _) hp X _ hX
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hs => Finset.disjoint_left.mp hSX hs hx⟩

/-- Vertices outside both the boundary and the cleanup set. -/
abbrev Remainder {W : Type*} (S D : Finset W) := {w : W // w ∉ S ∧ w ∉ D}

/-- The vertex type of arbitrarily many blocks with a shared boundary. -/
abbrev RepVertex {W : Type*} (S D : Finset W) (I : Type*) := S ⊕ (I × Remainder S D)

def project {W I : Type*} {S D : Finset W} : RepVertex S D I → W
  | .inl s => s
  | .inr r => r.2

def tag {W I : Type*} {S D : Finset W} : RepVertex S D I → Option I
  | .inl _ => none
  | .inr r => some r.1

def boundary {W I : Type*} {S D : Finset W} : RepVertex S D I → Option S
  | .inl s => some s
  | .inr _ => none

/-- Replicate the remainder, keeping just one copy of the boundary. -/
def graph {W : Type*} (G : SimpleGraph W) (S D : Finset W) (I : Type*) :
    SimpleGraph (RepVertex S D I) where
  Adj x y := G.Adj (project x) (project y) ∧
    ∀ i j, tag x = some i → tag y = some j → i = j
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i j hi hj => (h.2 j i hj hi).symm⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- Source vertices assigned to one replicated block. -/
def group {V W I : Type*} [Fintype V] {S D : Finset W}
    (f : V → RepVertex S D I) (i : I) : Finset V :=
  Finset.univ.filter (fun v => tag (f v) = some i)

@[simp] lemma mem_group {V W I : Type*} [Fintype V] {S D : Finset W}
    (f : V → RepVertex S D I) (i : I) (v : V) :
    v ∈ group f i ↔ tag (f v) = some i := by simp [group]

/-- Each block used by a forbidden copy supplies an occurring partial pattern. -/
lemma partialCopy_of_copy {V W I : Type*} [Fintype V]
    {F : SimpleGraph V} {G : SimpleGraph W} {S D : Finset W}
    (f : Copy F (graph G S D I)) (i : I) :
    Nonempty (PartialCopy F G S D (group f i, fun v => boundary (f v))) := by
  refine ⟨{ toFun := fun v => project (f v)
            injective := ?_
            avoid := ?_
            map_adj := ?_
            boundary_adj := ?_ }⟩
  · intro u v huv
    apply Subtype.ext
    apply f.injective
    have hu := (mem_group f i u).mp u.property
    have hv := (mem_group f i v).mp v.property
    cases hfu : f u with
    | inl a => simp [hfu, tag] at hu
    | inr a =>
      cases hfv : f v with
      | inl b => simp [hfv, tag] at hv
      | inr b =>
        simp only [hfu, hfv, project] at huv
        simp only [hfu, hfv, tag, Option.some.injEq] at hu hv
        congr 1
        exact Prod.ext (hu.trans hv.symm) (Subtype.ext huv)
  · intro v
    have hv := (mem_group f i v).mp v.property
    cases hfv : f v with
    | inl a => simp [hfv, tag] at hv
    | inr a => simpa only [hfv, project] using a.2.property
  · intro u v huv
    exact (f.toHom.map_adj huv).1
  · intro u v a hv huv
    have ha : project (f v) = a := by
      cases hfv : f v with
      | inl b => simpa [hfv, boundary, project] using hv
      | inr b => simp [hfv, boundary] at hv
    simpa only [Copy.toHom_apply, ha] using (f.toHom.map_adj huv).1


/-- A projection-compatible homomorphism into the original graph. -/
def Compatible {V W I : Type*} {F : SimpleGraph V} {G : SimpleGraph W}
    {S D : Finset W} (f : Copy F (graph G S D I)) (g : V → W) : Prop :=
  (∀ ⦃u v⦄, F.Adj u v → G.Adj (g u) (g v)) ∧
  (∀ v (a : S), f v = Sum.inl a → g v = a) ∧
  (∀ v (r : I × Remainder S D), f v = Sum.inr r → g v ∉ S ∧ g v ∉ D)

/-- Re-embed a whole block using fresh vertices. This preserves the homomorphism
and every already singleton fiber, and makes every fiber in this block singleton. -/
lemma replace_group {V W I : Type*} [Fintype V]
    {F : SimpleGraph V} {G : SimpleGraph W} {S D : Finset W}
    (hrob : Robust F G S D) (f : Copy F (graph G S D I))
    (g : V → W) (hg : Compatible f g) (i : I) :
    ∃ g' : V → W, Compatible f g' ∧
      ∀ u, (u ∈ group f i ∨ ∀ v, g u = g v → u = v) →
        ∀ v, g' u = g' v → u = v := by
  classical
  rcases hg with ⟨hmap, hcore, hout⟩
  let U := group f i
  let p : Profile V W S := (U, fun v => boundary (f v))
  let X := (Finset.univ.image g) \ S
  have hSX : Disjoint S X := by
    rw [Finset.disjoint_left]
    intro x hx hxX
    exact (Finset.mem_sdiff.mp hxX).2 hx
  have hX : X.card ≤ Fintype.card V :=
    (Finset.card_le_card Finset.sdiff_subset).trans ((Finset.card_image_le).trans_eq (Finset.card_univ))
  obtain ⟨c⟩ := hrob p (partialCopy_of_copy f i) X hSX hX
  have hfresh (u : U) (v : V) : c.toFun u ≠ g v := by
    intro heq
    by_cases hv : g v ∈ S
    · exact (c.avoid u).1 (heq ▸ hv)
    · have hvX : g v ∈ X := Finset.mem_sdiff.mpr
        ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, hv⟩
      exact (c.avoid u).2 (Finset.mem_union_right D (heq ▸ hvX))
  have hcross {u v : V} (hu : u ∈ U) (hv : v ∉ U) (ha : F.Adj u v) :
      ∃ a : S, f v = Sum.inl a := by
    cases hfv : f v with
    | inl a => exact ⟨a, rfl⟩
    | inr r =>
      have hui : tag (f u) = some i := (mem_group f i u).mp hu
      have hvi : tag (f v) = some r.1 := by simp [hfv, tag]
      have heq : i = r.1 := (f.toHom.map_adj ha).2 i r.1 hui hvi
      exact (hv ((mem_group f i v).mpr (by simpa only [heq] using hvi))).elim
  let g' : V → W := fun v => if hv : v ∈ U then c.toFun ⟨v, hv⟩ else g v
  have hmap' : ∀ ⦃u v⦄, F.Adj u v → G.Adj (g' u) (g' v) := by
    intro u v ha
    by_cases hu : u ∈ U <;> by_cases hv : v ∈ U
    · simpa only [g', dif_pos hu, dif_pos hv] using c.map_adj ha
    · obtain ⟨a, hva⟩ := hcross hu hv ha
      simp only [g', dif_pos hu, dif_neg hv, hcore v a hva]
      exact c.boundary_adj ⟨u, hu⟩ v a (by simp [p, hva, boundary]) ha
    · obtain ⟨a, hua⟩ := hcross hv hu ha.symm
      simp only [g', dif_neg hu, dif_pos hv, hcore u a hua]
      exact (c.boundary_adj ⟨v, hv⟩ u a (by simp [p, hua, boundary]) ha.symm).symm
    · simpa only [g', dif_neg hu, dif_neg hv] using hmap ha
  refine ⟨g', ⟨hmap', ?_, ?_⟩, ?_⟩
  · intro v a hva
    have hv : v ∉ U := by simp [U, mem_group, hva, tag]
    simpa only [g', dif_neg hv] using hcore v a hva
  · intro v r hvr
    by_cases hv : v ∈ U
    · simp only [g', dif_pos hv]
      exact ⟨(c.avoid ⟨v, hv⟩).1,
        fun h => (c.avoid ⟨v, hv⟩).2 (Finset.mem_union_left X h)⟩
    · simpa only [g', dif_neg hv] using hout v r hvr
  · intro u hu v huv
    by_cases huU : u ∈ U <;> by_cases hvU : v ∈ U
    · simp only [g', dif_pos huU, dif_pos hvU] at huv
      exact congrArg Subtype.val (c.injective huv)
    · simp only [g', dif_pos huU, dif_neg hvU] at huv
      exact (hfresh ⟨u, huU⟩ v huv).elim
    · simp only [g', dif_neg huU, dif_pos hvU] at huv
      exact (hfresh ⟨v, hvU⟩ u huv.symm).elim
    · simp only [g', dif_neg huU, dif_neg hvU] at huv
      exact (hu.resolve_left huU) v huv

/-- Robust cleanup permits arbitrarily many replicated blocks without creating
a forbidden copy. The index type may even be infinite. Isolated vertices in
the forbidden graph are allowed. -/
theorem free_graph {V W I : Type*} [Fintype V]
    {F : SimpleGraph V} {G : SimpleGraph W} {S D : Finset W}
    (hfree : F.Free G) (hrob : Robust F G S D) : F.Free (graph G S D I) := by
  classical
  rintro ⟨f⟩
  have hbuild (T : Finset V) : ∃ g : V → W, Compatible f g ∧
      ∀ u ∈ T, ∀ v, g u = g v → u = v := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun v => project (f v), ⟨?_, ?_, ?_⟩, by simp⟩
      · intro u v huv
        exact (f.toHom.map_adj huv).1
      · intro v a hva
        simp only [hva, project]
      · intro v r hvr
        simpa only [hvr, project] using r.2.property
    | @insert a T ha ih =>
      obtain ⟨g, hg, hu⟩ := ih
      cases hfa : f a with
      | inl s =>
        refine ⟨g, hg, ?_⟩
        intro u huT v huv
        rcases Finset.mem_insert.mp huT with rfl | huT
        · cases hfv : f v with
          | inl t =>
            apply f.injective
            change f u = f v
            rw [hfa, hfv]
            congr 1
            apply Subtype.ext
            simpa only [hg.2.1 u s hfa, hg.2.1 v t hfv] using huv
          | inr r =>
            have hvS : g v ∈ S := by rw [← huv, hg.2.1 u s hfa]; exact s.property
            exact ((hg.2.2 v r hfv).1 hvS).elim
        · exact hu u huT v huv
      | inr r =>
        obtain ⟨g', hg', huniq⟩ := replace_group hrob f g hg r.1
        refine ⟨g', hg', ?_⟩
        intro u huT
        apply huniq u
        rcases Finset.mem_insert.mp huT with rfl | huT
        · exact Or.inl ((mem_group f r.1 u).mpr (by simp [hfa, tag]))
        · exact Or.inr (hu u huT)
  obtain ⟨g, hg, hinj⟩ := hbuild Finset.univ
  apply hfree
  exact ⟨{ toHom := { toFun := g, map_rel' := fun h => hg.1 h }
           injective' := fun u v h => hinj u (Finset.mem_univ _) v h }⟩

end

end BoundaryReplication
end Erdos713
