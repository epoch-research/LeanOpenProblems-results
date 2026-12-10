import Submission.Reservoir
import Submission.PathCleaning

/-!
# All-length ordinary reservoirs and ample-path tails

`exists_copy_budget` closes finite alternating-joint allocation for every
`2 ≤ j ≤ k`, with exactly the `tupleSize`, `targetSize`, `forbiddenBudget`,
and `fanConstant` of `Reservoir`. No geometry or copy is assumed in its input.
For quotients at least two, the tuple has room for the entire short skeleton;
finite injective selections in both palettes therefore suffice.

`pathCleaning_ample_iff` identifies the ordinary witness interfaces.
`exists_copy_of_clean_mass` composes the rectangular counting theorem with
this local copy theorem. `exists_path_tail` proves the parameter-uniform
ε bound for all ordinary ample paths by induction on their length, conditional
only on exclusion of the actual anchored target `T_k(K_{q,q})`.
-/

open scoped BigOperators
open PathCounting AnchoredGraph
namespace Reservoir

section EndGeometry
variable {A : Type*} [Fintype A] [DecidableEq A]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

/-- The selected end structures, before the alternating joints are allocated. -/
structure EndGeometry (q i : ℕ) (L Y : Finset A) where
  geometry : ChainGeometry G (Complete q) 1 i
  left_mem : ∀ t, geometry.reserved (left (Complete q) (1 + i) t) ∈ L
  terminal_mem : ∀ e : Edge (Complete q),
    geometry.reserved (pathVertex (Complete q) (1 + i) e ⟨1, by omega⟩) ∈ Y

/-- A protected fan supplies the final fixed tail, including its terminal. -/
theorem endGeometry_of_fan {l q : ℕ} {b : A} {P : Finset (Fin (l + 2) → A)}
    (fan : DegreeFan G l q b P) (u : Fin q ↪ A) (a : A) (F L Y : Finset A)
    (hua : ∀ t, G.Adj a (u t)) (huF : ∀ t, u t ∈ F) (haF : a ∈ F) (hbF : b ∉ F)
    (hF : ∀ p ∈ P, Disjoint (vertices p) F)
    (huL : ∀ t, u t ∈ L) (hY : ∀ p ∈ P, p (Fin.last (l + 1)) ∈ Y) :
    Nonempty (EndGeometry G q l L Y) := by
  classical
  let Z : Fin q ≃ fan.centers :=
    (Fintype.equivFinOfCardEq (by simpa using fan.card_centers) : fan.centers ≃ Fin q).symm
  let z : Fin q ↪ A := Z.toEmbedding.trans (Function.Embedding.subtype _)
  have hzF (v : Fin q) : z v ∉ F := by
    have h0 := ((mem_simplePathsFrom G).mp (fan.leg_mem (Z v) v)).1
    intro hv
    exact Finset.disjoint_left.mp (fan_leg_avoids G fan F hF (Z v) v)
      ((mem_vertices _ _).mpr ⟨0, h0⟩) hv
  have huz (t v : Fin q) : u t ≠ z v := fun he => hzF v (he ▸ huF t)
  have hua' (t : Fin q) : u t ≠ a := (hua t).ne.symm
  have hub (t : Fin q) : u t ≠ b := fun he => hbF (he ▸ huF t)
  have hza (v : Fin q) : z v ≠ a := fun he => hzF v (he.symm ▸ haF)
  have hzb (v : Fin q) : z v ≠ b := (fan.centers_adj _ (Z v).property).ne.symm
  have hab : a ≠ b := fun he => hbF (he ▸ haF)
  let br : ((Fin q ⊕ Fin q) ⊕ Fin 2) ↪ A :=
    ⟨branchMap u z a b, branchMap_injective u z a b huz hua' hub hza hzb hab⟩
  let revSlot : Fin (1 + l - 1) → Fin l :=
    fun t => ⟨l - 1 - t.val, by have := t.isLt; omega⟩
  have hrev : Function.Injective revSlot := by
    intro t t' he
    have hv := congrArg Fin.val he
    have := t.isLt
    have := t'.isLt
    apply Fin.ext
    dsimp [revSlot] at hv
    omega
  let idx : (AnchoredGraph.Edge (AnchoredGraph.Complete q) × Fin (1 + l - 1)) →
      (fan.centers × Fin q) × Fin l := fun p => ((Z p.1.val.2, p.1.val.1), revSlot p.2)
  have hidx : Function.Injective idx := by
    rintro ⟨e, t⟩ ⟨e', t'⟩ he
    have he1 := congrArg (fun p : (fan.centers × Fin q) × Fin l => p.1.1) he
    have he2 := congrArg (fun p : (fan.centers × Fin q) × Fin l => p.1.2) he
    have he3 := congrArg (fun p : (fan.centers × Fin q) × Fin l => p.2) he
    exact Prod.ext (Subtype.ext (Prod.ext he2 (Z.injective he1))) (hrev he3)
  let mid : (AnchoredGraph.Edge (AnchoredGraph.Complete q) × Fin (1 + l - 1)) ↪ A :=
    ⟨fun p => fan.leg (Z p.1.val.2) p.1.val.1 (revSlot p.2).succ,
      (fan_tails_injective G fan).comp hidx⟩
  have hmid : ∀ p v, mid p ≠ br v := by
    intro p v he
    have hleg : mid p ∈ vertices (fan.leg (Z p.1.val.2) p.1.val.1) :=
      (mem_vertices _ _).mpr ⟨(revSlot p.2).succ, rfl⟩
    have htail : mid p ∈ tailVertices (fan.leg (Z p.1.val.2) p.1.val.1) :=
      (mem_tailVertices _ _).mpr ⟨revSlot p.2, rfl⟩
    rcases v with (t | v) | c
    · exact Finset.disjoint_left.mp (fan_leg_avoids G fan F hF _ _) hleg
        (he.symm ▸ huF t)
    · exact Finset.disjoint_left.mp (fan.avoids_centers _ _) htail
        (he.symm ▸ (Z v).property)
    · fin_cases c
      · exact Finset.disjoint_left.mp (fan_leg_avoids G fan F hF _ _) hleg
          (he.symm ▸ haF)
      · exact fan.avoids_root _ _ (he ▸ hleg)
  let reserved := AnchoredGraph.roleEmbedding (AnchoredGraph.Complete q) (1 + l) br mid hmid
  have htail (e : AnchoredGraph.Edge (AnchoredGraph.Complete q)) (t : Fin (l + 1)) :
      reserved (AnchoredGraph.pathVertex (AnchoredGraph.Complete q) (1 + l) e
        ⟨1 + t.val, by have := t.isLt; omega⟩) = fan.leg (Z e.val.2) e.val.1 t.rev := by
    by_cases ht : t.val = l
    · have ht' : t = Fin.last l := Fin.ext ht
      subst t
      have he : (⟨1 + (Fin.last l).val, by omega⟩ : Fin (1 + l + 1)) = Fin.last (1 + l) := rfl
      rw [he, AnchoredGraph.pathVertex_last _ (by omega), Fin.rev_last]
      exact (((mem_simplePathsFrom G).mp (fan.leg_mem (Z e.val.2) e.val.1)).1).symm
    · let ti : Fin (1 + l - 1) := ⟨t.val, by have := t.isLt; omega⟩
      have hpos : (⟨1 + t.val, by have := t.isLt; omega⟩ : Fin (1 + l + 1)) =
          AnchoredGraph.interiorIndex ti := by apply Fin.ext; simp [ti, Nat.add_comm]
      rw [hpos, AnchoredGraph.pathVertex_interior]
      change fan.leg (Z e.val.2) e.val.1 (revSlot ti).succ = _
      congr 1
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_rev]
      dsimp [revSlot, ti]
      have := t.isLt
      omega
  have hfixed : ∀ {v w}, (AnchoredGraph.Chain.fixedGraph (AnchoredGraph.Complete q) 1 l).Adj v w →
      G.Adj (reserved v) (reserved w) := by
    have hs : ∀ v w, AnchoredGraph.Chain.FixedStep (AnchoredGraph.Complete q) 1 l v w →
        G.Adj (reserved v) (reserved w) := by
      intro v w h
      rcases h with ⟨t, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨e, t, rfl, rfl⟩
      · exact hua t
      · exact fan.centers_adj _ (Z v).property
      · have hp := ((mem_simplePathsFrom G).mp (fan.leg_mem (Z e.val.2) e.val.1)).2.1 t.rev
        have h1 := htail e t.castSucc
        have h2 := htail e t.succ
        erw [h1]
        have hi : (⟨1 + t.val + 1, by have := t.isLt; omega⟩ : Fin (1 + l + 1)) =
            ⟨1 + t.succ.val, by have := t.isLt; omega⟩ := by apply Fin.ext; simp; omega
        erw [hi, h2]
        simpa only [Fin.rev_castSucc, Fin.rev_succ] using hp.symm
    intro v w h
    rcases h.2 with h | h
    · exact hs v w h
    · exact (hs w v h).symm
  let geom : ChainGeometry G (AnchoredGraph.Complete q) 1 l := ⟨reserved, hfixed⟩
  refine ⟨⟨geom, huL, ?_⟩⟩
  intro e
  have hd := htail e 0
  simp only [Fin.val_zero, Nat.add_zero, Fin.rev_zero] at hd
  change reserved _ ∈ Y
  rw [hd]
  exact fan.terminal_mem G Y hY _ _

omit [Fintype A] [DecidableRel G.Adj] in
/-- The zero-tail version uses a star, not zero-length fan legs. -/
theorem endGeometry_of_star {q : ℕ} {b : A} {P : Finset (Fin 2 → A)}
    (star : DegreeStar G q b P) (u : Fin q ↪ A) (a : A) (L Y : Finset A)
    (hua : ∀ t, G.Adj a (u t))
    (huS : ∀ t, u t ∉ star.support G) (haS : a ∉ star.support G)
    (huL : ∀ t, u t ∈ L) (hY : star.leaves ⊆ Y) :
    Nonempty (EndGeometry G q 0 L Y) := by
  classical
  let w : Fin q ↪ A := enumerate star.leaves star.card_leaves
  have hw (t : Fin q) : w t ∈ star.leaves := enumerate_mem _ _ t
  have hwS (t : Fin q) : w t ∈ star.support G := Finset.mem_insert_of_mem (hw t)
  have hbS : b ∈ star.support G := Finset.mem_insert_self _ _
  let br : ((Fin q ⊕ Fin q) ⊕ Fin 2) ↪ A :=
    ⟨branchMap u w a b, branchMap_injective u w a b
      (fun t v he => huS t (he ▸ hwS v))
      (fun t => (hua t).ne.symm)
      (fun t he => huS t (he ▸ hbS))
      (fun t he => haS (he ▸ hwS t))
      (fun t => (star.adjacent _ (hw t)).ne.symm)
      (fun he => haS (he ▸ hbS))⟩
  let mid : (Edge (Complete q) × Fin (1 + 0 - 1)) ↪ A :=
    ⟨fun p => Fin.elim0 p.2, fun p => Fin.elim0 p.2⟩
  let f := roleEmbedding (Complete q) 1 br mid (fun p => Fin.elim0 p.2)
  have hf : ∀ {v w}, (Chain.fixedGraph (Complete q) 1 0).Adj v w →
      G.Adj (f v) (f w) := by
    have hs : ∀ v w, Chain.FixedStep (Complete q) 1 0 v w → G.Adj (f v) (f w) := by
      intro v w h
      rcases h with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨e, t, _⟩
      · exact hua t
      · exact star.adjacent _ (hw t)
      · exact Fin.elim0 t
    intro v w h
    rcases h.2 with h | h
    · exact hs v w h
    · exact (hs w v h).symm
  refine ⟨⟨⟨f, hf⟩, huL, ?_⟩⟩
  intro e
  change f (pathVertex (Complete q) 1 e (Fin.last 1)) ∈ Y
  rw [pathVertex_last _ (by omega)]
  exact hY (hw e.val.2)

end EndGeometry
section JointAllocation
variable {A : Type*} [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
/-- Choose labelled distinct vertices in a palette using only its cardinality. -/
theorem exists_embedding_mem (I : Type*) [Fintype I] (S : Finset A)
    (h : Fintype.card I ≤ S.card) : ∃ f : I ↪ A, ∀ t, f t ∈ S := by
  classical
  obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq h
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  exact ⟨e.toEmbedding.trans (enumerate T hc), fun t => hT (enumerate_mem T hc (e t))⟩

/-- Split the long skeleton into its selected end geometry and new joint slots. -/
def splitVertex {U W : Type*} (B : U → W → Prop) (r i : ℕ) :
    Vertex B (r + i) → Vertex B (1 + i) ⊕ (Edge B × Fin (r - 1))
  | .inl v => .inl (.inl v)
  | .inr (.inr a) => .inl (.inr (.inr a))
  | .inr (.inl (e, t)) =>
    if h : t.val < r - 1 then .inr (e, ⟨t.val, h⟩)
    else .inl (.inr (.inl (e, ⟨t.val - (r - 1), by have := t.isLt; omega⟩)))

theorem splitVertex_injective {U W : Type*} (B : U → W → Prop) (r i : ℕ) :
    Function.Injective (splitVertex B r i) := by
  rintro (u | (⟨e,t⟩ | a)) (v | (⟨e',t'⟩ | b)) h
  · simpa [splitVertex] using h
  · simp only [splitVertex] at h; split_ifs at h; simp at h
  · simp [splitVertex] at h
  · simp only [splitVertex] at h; split_ifs at h; simp at h
  · simp only [splitVertex] at h
    split_ifs at h with ht ht' ht'
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at h
      have hv := congrArg Fin.val h.2
      exact congrArg (fun p => Sum.inr (Sum.inl p)) (Prod.ext h.1 (Fin.ext hv))
    · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      have hv := congrArg Fin.val h.2
      have he : t = t' := by apply Fin.ext; dsimp at hv; omega
      exact congrArg (fun p => Sum.inr (Sum.inl p)) (Prod.ext h.1 he)
  · simp only [splitVertex] at h; split_ifs at h; simp at h
  · simp [splitVertex] at h
  · simp only [splitVertex] at h; split_ifs at h; simp at h
  · simpa [splitVertex] using h

theorem splitVertex_tail {U W : Type*} (B : U → W → Prop) (r i : ℕ) (hr : 0 < r)
    (e : Edge B) (t : Fin (i + 1)) :
    splitVertex B r i (pathVertex B (r + i) e ⟨r + t.val, by have := t.isLt; omega⟩) =
      .inl (pathVertex B (1 + i) e ⟨1 + t.val, by have := t.isLt; omega⟩) := by
  have h0 : r + t.val ≠ 0 := by omega
  have h1 : 1 + t.val ≠ 0 := by omega
  by_cases ht : t.val = i
  · simp [pathVertex, ht, show r ≠ 0 by omega, splitVertex, right]
  · have h2 : r + t.val ≠ r + i := by omega
    have h3 : 1 + t.val ≠ 1 + i := by omega
    have h4 : ¬ r + t.val - 1 < r - 1 := by omega
    simp only [pathVertex, h0, h1, h2, h3, ↓reduceDIte, inside, splitVertex, h4]
    congr 5; omega

theorem splitVertex_joint {U W : Type*} (B : U → W → Prop) (r i : ℕ)
    (e : Edge B) (t : ℕ) (ht : 0 < t) (htr : t < r) :
    splitVertex B r i (pathVertex B (r + i) e ⟨t, by omega⟩) =
      .inr (e, ⟨t - 1, by omega⟩) := by
  simp [pathVertex, show t ≠ 0 by omega, show t ≠ r + i by omega,
    inside, splitVertex, show t - 1 < r - 1 by omega]


variable (G : SimpleGraph A) [DecidableRel G.Adj]

omit [Fintype A] [DecidableRel G.Adj] in
/-- Finite alternating allocation. Both palettes need room for the end
geometry and all joint slots; unused slots in either palette are harmless. -/
theorem allocate_chain (q r i : ℕ) (hr : 0 < r) (X Y : Finset A)
    (hXY : Disjoint X Y)
    (c : EndGeometry G q i (if r % 2 = 1 then X else Y) Y)
    (hX : Fintype.card (Vertex (Complete q) (1 + i)) +
      Fintype.card (Edge (Complete q) × Fin (r - 1)) ≤ X.card)
    (hY : Fintype.card (Vertex (Complete q) (1 + i)) +
      Fintype.card (Edge (Complete q) × Fin (r - 1)) ≤ Y.card) :
    ∃ geom : ChainGeometry G (Complete q) r i,
      ∀ e : Chain.Link (Complete q) r,
        (geom.reserved (Chain.src (Complete q) r i e) ∈ X ∧
          geom.reserved (Chain.dst (Complete q) r i e) ∈ Y) ∨
        (geom.reserved (Chain.dst (Complete q) r i e) ∈ X ∧
          geom.reserved (Chain.src (Complete q) r i e) ∈ Y) := by
  classical
  let f := c.geometry.reserved
  let F : Finset A := Finset.univ.image f
  have hFc : F.card ≤ Fintype.card (Vertex (Complete q) (1 + i)) := by
    exact (Finset.card_image_le).trans (by simp)
  let J := Edge (Complete q) × Fin (r - 1)
  have hroom (Z : Finset A) (hZ : Fintype.card (Vertex (Complete q) (1 + i)) +
      Fintype.card J ≤ Z.card) : Fintype.card J ≤ (Z \ F).card := by
    have h := Finset.card_sdiff_add_card_inter Z F
    have hI : (Z ∩ F).card ≤ F.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨jx, hjx⟩ := exists_embedding_mem J (X \ F) (hroom X hX)
  obtain ⟨jy, hjy⟩ := exists_embedding_mem J (Y \ F) (hroom Y hY)
  let joint : J → A := fun t => if (t.2.val + 1) % 2 ≠ r % 2 then jx t else jy t
  have hjoint (t : J) : joint t ∉ F ∧
      joint t ∈ (if (t.2.val + 1) % 2 ≠ r % 2 then X else Y) := by
    by_cases h : (t.2.val + 1) % 2 = r % 2
    · simpa only [joint, h, ne_eq, not_true_eq_false, ite_false] using
        ⟨(Finset.mem_sdiff.mp (hjy t)).2, (Finset.mem_sdiff.mp (hjy t)).1⟩
    · simpa only [joint, h, ne_eq, not_false_eq_true, ite_true] using
        ⟨(Finset.mem_sdiff.mp (hjx t)).2, (Finset.mem_sdiff.mp (hjx t)).1⟩
  have hinj : Function.Injective joint := by
    intro t t' he
    by_cases ht : (t.2.val + 1) % 2 = r % 2 <;>
      by_cases ht' : (t'.2.val + 1) % 2 = r % 2 <;>
      simp only [joint, ne_eq, ht, ht', not_true_eq_false, not_false_eq_true,
        ite_true, ite_false] at he
    · exact jy.injective he
    · exact (Finset.disjoint_left.mp hXY (Finset.mem_sdiff.mp (hjx t')).1
        (he ▸ (Finset.mem_sdiff.mp (hjy t)).1)).elim
    · exact (Finset.disjoint_left.mp hXY (Finset.mem_sdiff.mp (hjx t)).1
        (he.symm ▸ (Finset.mem_sdiff.mp (hjy t')).1)).elim
    · exact jx.injective he
  let both : Vertex (Complete q) (1 + i) ⊕ J → A := Sum.elim f joint
  have hboth : Function.Injective both := by
    rintro (v | t) (w | t') he
    · exact congrArg Sum.inl (f.injective he)
    · change f v = joint t' at he
      exact ((hjoint t').1 (he ▸ Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)).elim
    · change joint t = f w at he
      exact ((hjoint t).1 (he.symm ▸ Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩)).elim
    · exact congrArg Sum.inr (hinj he)
  let reserved : Vertex (Complete q) (r + i) ↪ A :=
    ⟨both ∘ splitVertex (Complete q) r i, hboth.comp (splitVertex_injective _ _ _)⟩
  have htail (e : Edge (Complete q)) (t : Fin (Nat.succ i)) :
      reserved (pathVertex (Complete q) (r + i) e
        ⟨r + t.val, Nat.add_lt_add_left t.isLt r⟩) =
        f (pathVertex (Complete q) (1 + i) e
          ⟨1 + t.val, Nat.add_lt_add_left t.isLt 1⟩) := by
    change both (splitVertex _ _ _ _) = _
    rw [splitVertex_tail _ _ _ hr]
    rfl
  have hfixed : ∀ {v w}, (Chain.fixedGraph (Complete q) r i).Adj v w →
      G.Adj (reserved v) (reserved w) := by
    have hs : ∀ v w, Chain.FixedStep (Complete q) r i v w →
        G.Adj (reserved v) (reserved w) := by
      intro v w h
      rcases h with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨e, t, rfl, rfl⟩
      · apply c.geometry.fixed_adj
        exact ⟨by simp, Or.inl (Or.inl ⟨t, rfl, rfl⟩)⟩
      · apply c.geometry.fixed_adj
        exact ⟨by simp, Or.inl (Or.inr (Or.inl ⟨t, rfl, rfl⟩))⟩
      · have h1 := htail e t.castSucc
        have h2 := htail e t.succ
        have hpos : (⟨r + t.val + 1, by have := t.isLt; omega⟩ : Fin (r + i + 1)) =
            ⟨r + t.succ.val, by have := t.isLt; omega⟩ := by apply Fin.ext; simp; omega
        erw [h1, hpos, h2]
        apply c.geometry.fixed_adj
        refine ⟨?_, Or.inl (Or.inr (Or.inr ⟨e, t, rfl, ?_⟩))⟩
        · intro he
          have ht := pathVertex_injective (Complete q) (1 + i) e he
          have := congrArg Fin.val ht
          simp only [Fin.val_castSucc, Fin.val_succ] at this
          omega
        · congr 1
    intro v w h
    rcases h.2 with h | h
    · exact hs v w h
    · exact (hs w v h).symm
  let geom : ChainGeometry G (Complete q) r i := ⟨reserved, hfixed⟩
  have hrole (e : Edge (Complete q)) (t : ℕ) (ht : t ≤ r) :
      reserved (pathVertex (Complete q) (r + i) e ⟨t, by omega⟩) ∈
        (if t % 2 ≠ r % 2 then X else Y) := by
    by_cases ht0 : t = 0
    · subst t
      have hm := c.left_mem e.val.1
      have hr2 := Nat.mod_lt r (by omega : 0 < 2)
      by_cases ho : r % 2 = 1
      · simpa [pathVertex, left, reserved, splitVertex, both, f, ho] using hm
      · have he : r % 2 = 0 := by omega
        simpa [pathVertex, left, reserved, splitVertex, both, f, ho, he] using hm
    by_cases htr : t = r
    · subst t
      have hh := htail e 0
      simp only [Fin.val_zero, Nat.add_zero] at hh
      rw [hh]
      simpa using c.terminal_mem e
    · have htr' : t < r := by omega
      change both (splitVertex _ _ _ _) ∈ _
      rw [splitVertex_joint _ _ _ _ t (by omega) htr']
      change joint (e, ⟨t - 1, by omega⟩) ∈ _
      have hm := (hjoint (e, ⟨t - 1, by omega⟩)).2
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ t)] using hm
  refine ⟨geom, ?_⟩
  rintro ⟨e, t⟩
  have h1 := hrole e t.val (by have := t.isLt; omega)
  have h2 := hrole e (t.val + 1) (by have := t.isLt; omega)
  have hr2 := Nat.mod_lt r (by omega : 0 < 2)
  have ht2 := Nat.mod_lt t.val (by omega : 0 < 2)
  by_cases h : t.val % 2 ≠ r % 2
  · have hn : (t.val + 1) % 2 = r % 2 := by omega
    exact Or.inl ⟨by simpa [Chain.src, h] using h1, by simpa [Chain.dst, hn] using h2⟩
  · have hn : (t.val + 1) % 2 ≠ r % 2 := by omega
    exact Or.inr ⟨by simpa [Chain.dst, hn] using h2, by simpa [Chain.src, h] using h1⟩

end JointAllocation

section Selection
variable {A : Type*} [Fintype A] [DecidableEq A]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

/-- Select both end structures with the parity switch, with no geometry
hypotheses. The original complete reservoir remains available for allocation. -/
theorem exists_endGeometry (Δ : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (j q M H r i : ℕ) (hj : 2 ≤ j) (hi : i < j)
    (a x : A) (X Y : Finset A) (R : Input G j M a X Y) (hx : x ∈ X)
    (hX : q + 1 ≤ X.card) (hH : X.card + q + 2 ≤ H)
    (hmass : fanConstant j q * Δ ^ (j - 1) < (M - H) * (Y.card - H)) :
    Nonempty (EndGeometry G q i (if r % 2 = 1 then X else Y) Y) := by
  classical
  let F := insert a (X.erase x)
  have hxF : x ∉ F := by simp [F, (R.roots_adj x hx).ne.symm]
  have hFc : F.card ≤ X.card + 1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_erase_le (s := X) (a := x)) 1)
  have hFbudget : F.card + q + 1 ≤ H := by omega
  have haF : a ∈ F := Finset.mem_insert_self _ _
  have hqX : Fintype.card (Fin q) ≤ (X.erase x).card := by
    rw [Fintype.card_fin, Finset.card_erase_of_mem hx]; omega
  obtain ⟨u, hu⟩ := exists_embedding_mem (Fin q) (X.erase x) hqX
  have huF (t : Fin q) : u t ∈ F := Finset.mem_insert_of_mem (hu t)
  have huX (t : Fin q) : u t ∈ X := Finset.mem_of_mem_erase (hu t)
  have hstar : q * Δ ^ (j - 1) < (M - H) * (Y.card - H) :=
    (Nat.mul_le_mul_right _ (star_coefficient_le j q)).trans_lt hmass
  have hj1 : j - 1 + 1 = j := by omega
  by_cases hi0 : i = 0
  · subst i
    have hamp : ∀ y ∈ Y, Ample G (j - 1 + 1) M x y := by
      simpa only [hj1] using R.ample x hx
    by_cases ho : r % 2 = 1
    · rw [if_pos ho]
      obtain ⟨c, star, _, hd, hY⟩ := exists_protected_star G Δ hdeg
        (j - 1) q M H (by omega) x Y F hamp hxF (by omega) hstar
      apply endGeometry_of_star G star u a X Y (fun t => R.roots_adj _ (huX t))
      · intro t ht
        exact Finset.disjoint_left.mp hd ht (huF t)
      · intro ht
        exact Finset.disjoint_left.mp hd ht haF
      · exact huX
      · exact hY
    · rw [if_neg ho]
      obtain ⟨c₁, star₁, _, hY₁, c₂, star₂, hd, hY₂⟩ := exists_two_fresh_stars
        G Δ hdeg (j - 1) q M H (by omega) x Y F hamp hxF hFbudget hstar
      let v : Fin q ↪ A := enumerate star₁.leaves star₁.card_leaves
      have hv (t : Fin q) : v t ∈ star₁.leaves := enumerate_mem _ _ t
      have hvS (t : Fin q) : v t ∈ star₁.support G := Finset.mem_insert_of_mem (hv t)
      apply endGeometry_of_star G star₂ v (c₁.pre (Fin.last (j - 1))) Y Y
        (fun t => star₁.adjacent _ (hv t))
      · intro t ht
        exact Finset.disjoint_left.mp hd ht (hvS t)
      · intro ht
        exact Finset.disjoint_left.mp hd ht (Finset.mem_insert_self _ _)
      · exact fun t => hY₁ (hv t)
      · exact hY₂
  · let s := j - i - 1
    have hs : s + (i + 1) = j := by dsimp [s]; omega
    have hpow : s + i = j - 1 := by omega
    have hamp : ∀ y ∈ Y, Ample G (s + (i + 1)) M x y := by
      simpa only [hs] using R.ample x hx
    have hfan : (q - 1 + i * (q + i * q ^ 2)) * Δ ^ (s + i) <
        (M - H) * (Y.card - H) := by
      rw [hpow]
      exact (Nat.mul_le_mul_right _ (fan_coefficient_le (by omega : i ≤ j - 1))).trans_lt hmass
    by_cases ho : r % 2 = 1
    · rw [if_pos ho]
      obtain ⟨c, hc, ⟨fan⟩⟩ := exists_reservoir_fan G Δ hdeg s i q M H
        (by omega) x Y F hamp hxF (by omega) hfan
      apply endGeometry_of_fan G fan u a F X Y (fun t => R.roots_adj _ (huX t))
        huF haF
        (c.root_avoids G hc F (fun _ hp => ((mem_survivingPaths G).mp hp).2.2))
        (fun _ hp => c.avoids G F (fun _ hp => ((mem_survivingPaths G).mp hp).2.2) hp) huX
      exact fun _ hp => c.terminal_mem G Y (fun _ hp => ((mem_survivingPaths G).mp hp).2.1) hp
    · rw [if_neg ho]
      have hboth : max q (q - 1 + i * (q + i * q ^ 2)) * Δ ^ (s + i) <
          (M - H) * (Y.card - H) := by
        rw [hpow]
        apply (Nat.mul_le_mul_right _ (max_le (star_coefficient_le j q)
          (fan_coefficient_le (by omega : i ≤ j - 1)))).trans_lt hmass
      obtain ⟨c₁, star, _, _, hY₁, c₂, fan, hd⟩ := exists_fresh_star_and_fan
        G Δ hdeg s i q M H (by omega) x Y F hamp hxF hFbudget hboth
      let v : Fin q ↪ A := enumerate star.leaves star.card_leaves
      have hv (t : Fin q) : v t ∈ star.leaves := enumerate_mem _ _ t
      have hvS (t : Fin q) : v t ∈ star.support G := Finset.mem_insert_of_mem (hv t)
      apply endGeometry_of_fan G fan v (c₁.pre (Fin.last (s + i))) (star.support G) Y Y
        (fun t => star.adjacent _ (hv t)) hvS (Finset.mem_insert_self _ _)
      · intro hb
        exact Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _) hb
      · intro p hp
        exact (Finset.disjoint_union_right.mp (c₂.avoids G _
          (fun _ hp => ((mem_survivingPaths G).mp hp).2.2) hp)).2
      · exact fun t => hY₁ (hv t)
      · exact fun _ hp => c₂.terminal_mem G Y
          (fun _ hp => ((mem_survivingPaths G).mp hp).2.1) hp

end Selection


section AllBudgets

/-- The number of reserved end roles plus new joint slots is exactly the
number of vertices of the short skeleton. -/
theorem allocation_size (q r i : ℕ) (hr : 0 < r) :
    Fintype.card (Vertex (Complete q) (1 + i)) +
      Fintype.card (Edge (Complete q) × Fin (r - 1)) = targetSize (r + i) q := by
  have he : Fintype.card (Edge (Complete q)) = q ^ 2 := by
    simp [Edge, Complete, pow_two]
  rw [card_complete_vertex, Fintype.card_prod, Fintype.card_fin, he]
  have h1 : 1 + i - 1 = i := by omega
  have h2 : r + i - 1 = i + (r - 1) := by omega
  simp only [targetSize, h1, h2]
  ring

/-- For quotient at least two the audited tuple already has room for the
whole short skeleton, a deliberately coarse but uniform allocation bound. -/
theorem skeleton_le_tuple {q r j i : ℕ} (hq : 0 < q) (hr : 2 ≤ r) (hj : 2 ≤ j) :
    targetSize (r + i) q ≤ tupleSize (r * j + i) q := by
  have hk : r + i + 2 ≤ r * j + i := by nlinarith
  have hs : (r + i - 1) + 3 ≤ r * j + i := by omega
  have hm := Nat.mul_le_mul_right (q ^ 2) hs
  have hq2 : q ≤ q ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left q (show 1 ≤ q by omega)
  unfold targetSize tupleSize
  nlinarith

variable {A : Type*} [Fintype A] [DecidableEq A]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

/-- Full all-length finite reservoir lemma with the original audited constants
`S = 1+q+kq²`, `v = 2q+2+(k-1)q²`, `H = v+S+j+5`, and
`C = q+(j-1)(q+(j-1)q²)+1`. There is no supplied chain geometry.
The conclusion is an actual ordinary (not necessarily induced) anchored copy. -/
theorem exists_copy_budget (K d k j q M : ℕ)
    (hdeg : ∀ v, G.degree v ≤ K * d) (hj : 2 ≤ j) (hjk : j ≤ k)
    (a x : A) (X Y : Finset A) (R : Input G j M a X Y) (hx : x ∈ X)
    (hX : X.card = tupleSize k q) (hM : forbiddenBudget k j q < M)
    (hY : 2 * forbiddenBudget k j q ≤ Y.card)
    (hmass : 2 * fanConstant j q * (K * d) ^ (j - 1) <
      (M - forbiddenBudget k j q) * Y.card) :
    Nonempty ((Tk (fun (_ : Fin q) (_ : Fin q) => True) k).Copy G) := by
  classical
  by_cases hk : k < 2 * j
  · exact exists_copy_first_block_budget G K d k j q M hdeg (by omega) hjk hk
      a x X Y R hx hX hM hY hmass
  by_cases hq : q = 0
  · subst q
    let u : Fin 0 ↪ A := ⟨Fin.elim0, fun t => Fin.elim0 t⟩
    let br : ((Fin 0 ⊕ Fin 0) ⊕ Fin 2) ↪ A :=
      ⟨branchMap u u a x, branchMap_injective u u a x
        (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
        (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (R.roots_adj x hx).ne⟩
    apply exists_copy_of_ample G (Complete 0) k M br
      (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun e => Fin.elim0 e.val.1)
    have hm := (target_lt_budget k j 0).trans hM
    simpa [card_complete_vertex, targetSize] using hm
  obtain ⟨hr, hi, hlen⟩ := quotient_remainder (by omega : 0 < j) hjk
  let r := k / j
  let i := k % j
  change 0 < r at hr
  change i < j at hi
  change k = r * j + i at hlen
  have hr2 : 2 ≤ r := by
    by_contra hn
    have he : r = 1 := by omega
    rw [he, Nat.one_mul] at hlen
    omega
  have hXsmall : q + 1 ≤ X.card := by rw [hX]; unfold tupleSize; omega
  have hH : X.card + q + 2 ≤ forbiddenBudget k j q := by
    rw [hX]; exact two_structures_budget k j q
  obtain ⟨c⟩ := exists_endGeometry G (K * d) hdeg j q M (forbiddenBudget k j q) r i
    hj hi a x X Y R hx hXsmall hH (mass_after_deletion hY hmass)
  have hsize : Fintype.card (Vertex (Complete q) (1 + i)) +
      Fintype.card (Edge (Complete q) × Fin (r - 1)) ≤ X.card := by
    rw [allocation_size q r i hr, hX, hlen]
    exact skeleton_le_tuple (by omega) hr2 hj
  have hXYsize : X.card ≤ Y.card := by
    rw [hX]
    unfold forbiddenBudget at hY
    omega
  obtain ⟨geom, hroles⟩ := allocate_chain G q r i hr X Y R.disjoint_classes c
    hsize (hsize.trans hXYsize)
  have hcopy := complete_chain_from_reservoir G (Complete q) r i j M hr (by omega)
    a X Y R geom hroles (by
      rw [card_complete_vertex, ← hlen]
      exact (target_lt_budget k j q).trans hM)
  exact Eq.mp (congrArg (fun n => Nonempty ((Tk (Complete q) n).Copy G)) hlen.symm) hcopy

/-- The distinguished selector root can be chosen from the nonempty tuple. -/
theorem exists_copy_budget_of_input (K d k j q M : ℕ)
    (hdeg : ∀ v, G.degree v ≤ K * d) (hj : 2 ≤ j) (hjk : j ≤ k)
    (a : A) (X Y : Finset A) (R : Input G j M a X Y)
    (hX : X.card = tupleSize k q) (hM : forbiddenBudget k j q < M)
    (hY : 2 * forbiddenBudget k j q ≤ Y.card)
    (hmass : 2 * fanConstant j q * (K * d) ^ (j - 1) <
      (M - forbiddenBudget k j q) * Y.card) :
    Nonempty ((Tk (Complete q) k).Copy G) := by
  have hp : 0 < X.card := by rw [hX]; unfold tupleSize; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
  exact exists_copy_budget G K d k j q M hdeg hj hjk a x X Y R hx hX hM hY hmass

end AllBudgets


section CleaningBridge
variable {A : Type*} [Fintype A] [DecidableEq A]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

/-- The two interfaces describe exactly the same ordinary ampleness. -/
theorem pathCleaning_ample_iff (j M : ℕ) (x y : A) :
    PathCleaning.Ample G j M x y ↔ Ample G j M x y := by
  constructor
  · rintro ⟨W, hW, hM, hd⟩
    refine ⟨⟨W, hM, ?_, ?_⟩⟩
    · intro p hp
      exact Finset.mem_filter.mp (hW hp)
    · exact hd
  · rintro ⟨W⟩
    refine ⟨W.paths, ?_, W.card_paths, ?_⟩
    · intro p hp
      exact Finset.mem_filter.mpr (W.valid p hp)
    · exact W.disjoint_interiors

/-- Composition of the counting reservoir with the all-length scalar lemma.
The clean paths counted here only supply the relation; all completing paths
are ordinary ample witnesses. -/
theorem exists_copy_of_clean_mass (L : ℕ → ℕ) (K d k j q M : ℕ)
    (hj : 2 ≤ j) (hjk : j ≤ k) (hK : 0 < K) (hd : 0 < d)
    (η : ℝ) (hη : 0 < η) (hdeg : ∀ v, G.degree v ≤ K * d)
    (hM : forbiddenBudget k j q < M)
    (hlarge : 4 * (tupleSize k q : ℝ) * (K : ℝ) ^ (j - 1) ≤ η * d)
    (hpalette : (2 * forbiddenBudget k j q : ℕ) ≤
      PathCleaning.Rectangular.reservoirConstant (K : ℝ) η j (tupleSize k q) * (d : ℝ) ^ (j - 1))
    (hcoeff : 2 * (fanConstant j q : ℝ) * (K : ℝ) ^ (j - 1) <
      (M - forbiddenBudget k j q : ℕ) *
        PathCleaning.Rectangular.reservoirConstant (K : ℝ) η j (tupleSize k q))
    (hmass : (Fintype.card A : ℝ) *
      ((PathCleaning.cleanCapacity L (j - 1) : ℝ) * (η * (d : ℝ) ^ j)) <
      (PathCleaning.cleanAmplePaths G L j M).card) :
    Nonempty ((Tk (Complete q) k).Copy G) := by
  classical
  have hs : j - 1 + 1 = j := by omega
  obtain ⟨a, X, Y, hXa, hX, _, haY, hXY, hY, hamp⟩ :=
    PathCleaning.exists_ample_reservoir_of_clean_mass G L (j - 1) M (tupleSize k q)
      (K * d) d (by omega) hd (K : ℝ) η (by exact_mod_cast hK) hη hdeg
      (by simp) hlarge (by rw [hs]; exact hmass)
  simp only [hs] at hY hamp
  have R : Input G j M a X Y := ⟨(fun x hx => (G.mem_neighborFinset a x).mp (hXa hx)),
    hXY, haY, fun x hx y hy => (pathCleaning_ample_iff G j M x y).mp (hamp x hx y hy)⟩
  apply exists_copy_budget_of_input G K d k j q M hdeg hj hjk a X Y R hX hM
  · exact_mod_cast hpalette.trans hY
  · have hp : 0 < (d : ℝ) ^ (j - 1) := pow_pos (by exact_mod_cast hd) _
    have hc := mul_lt_mul_of_pos_right hcoeff hp
    have hy := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg (M - forbiddenBudget k j q) :
      (0 : ℝ) ≤ (M - forbiddenBudget k j q : ℕ))
    have ht : 2 * (fanConstant j q : ℝ) * (K * (d : ℝ)) ^ (j - 1) <
        (M - forbiddenBudget k j q : ℕ) * (Y.card : ℝ) := by
      rw [mul_pow]
      nlinarith [hc.trans_le (by simpa only [mul_assoc] using hy)]
    exact_mod_cast ht

end CleaningBridge


universe u

/-- Uniform clean-path estimate in hosts excluding the actual anchored target.
The thresholds are chosen before the host type, graph, or degree parameter. -/
theorem exists_clean_bound (L : ℕ → ℕ) (k j q K : ℕ)
    (hj : 2 ≤ j) (hjk : j ≤ k) (hK : 0 < K) (η : ℝ) (hη : 0 < η) :
    ∃ M d₀ : ℕ, 2 ≤ M ∧
      ∀ (A : Type u) [Fintype A] [DecidableEq A] (G : SimpleGraph A) [DecidableRel G.Adj]
        (d : ℕ), d₀ ≤ d → (∀ v, G.degree v ≤ K * d) →
        ¬ Nonempty ((Tk (Complete q) k).Copy G) →
        ((PathCleaning.cleanAmplePaths G L j M).card : ℝ) ≤
          (Fintype.card A : ℝ) *
            ((PathCleaning.cleanCapacity L (j - 1) : ℝ) * (η * (d : ℝ) ^ j)) := by
  let H := forbiddenBudget k j q
  let C := fanConstant j q
  let S := tupleSize k q
  let c : ℝ := PathCleaning.Rectangular.reservoirConstant (K : ℝ) η j S
  have hc : 0 < c := PathCleaning.Rectangular.reservoirConstant_pos _ _ _ _
    (by exact_mod_cast hK) hη
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (C : ℝ) * (K : ℝ) ^ (j - 1) / c)
  let M := H + N + 1
  have hMH : H < M := by dsimp [M]; omega
  have hM2 : 2 ≤ M := by dsimp [M, H, forbiddenBudget]; omega
  have hcoeff : 2 * (C : ℝ) * (K : ℝ) ^ (j - 1) < (M - H : ℕ) * c := by
    have hh := (div_lt_iff₀ hc).mp hN
    have hs : M - H = N + 1 := by dsimp [M]; omega
    rw [hs]
    push_cast
    nlinarith
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt
    (max (1 : ℝ) (max (4 * (S : ℝ) * (K : ℝ) ^ (j - 1) / η) ((2 * H : ℕ) / c)))
  refine ⟨M, d₀, hM2, ?_⟩
  intro A _ _ G _ d hd hdeg hfree
  have hdd : (d₀ : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 1 ≤ (d : ℝ) := ((le_max_left _ _).trans_lt hd₀).le.trans hdd
  have hdpos : 0 < d := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hd1)
  have hlarge : 4 * (S : ℝ) * (K : ℝ) ^ (j - 1) ≤ η * d := by
    have ht : 4 * (S : ℝ) * (K : ℝ) ^ (j - 1) / η ≤ (d : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hd₀.le.trans hdd)
    simpa only [mul_comm] using (div_le_iff₀ hη).mp ht
  have hpalette : (2 * H : ℕ) ≤ c * (d : ℝ) ^ (j - 1) := by
    have ht : (2 * H : ℕ) / c ≤ (d : ℝ) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hd₀.le.trans hdd)
    calc
      _ ≤ (d : ℝ) * c := (div_le_iff₀ hc).mp ht
      _ = c * d := mul_comm _ _
      _ ≤ c * (d : ℝ) ^ (j - 1) := mul_le_mul_of_nonneg_left
        (le_self_pow₀ hd1 (by omega : j - 1 ≠ 0)) hc.le
  by_contra hn
  exact hfree (exists_copy_of_clean_mass G L K d k j q M hj hjk hK hdpos η hη hdeg
    hMH hlarge hpalette hcoeff (lt_of_not_ge hn))

/-- A parameter-uniform ordinary ample-path tail estimate. -/
def PathTailEstimate (k q K j M d₀ : ℕ) (ε : ℝ) : Prop :=
  ∀ (A : Type u) [Fintype A] [DecidableEq A] (G : SimpleGraph A) [DecidableRel G.Adj]
    (d : ℕ), d₀ ≤ d → (∀ v, G.degree v ≤ K * d) →
    ¬ Nonempty ((Tk (Complete q) k).Copy G) →
    (PathCleaning.ampleCount G j M : ℝ) ≤ ε * (Fintype.card A : ℝ) * (d : ℝ) ^ j

section DirtyEstimate
variable {A : Type*} [Fintype A] [DecidableEq A]
variable (G : SimpleGraph A) [DecidableRel G.Adj]

/-- Summing the shorter-path bounds costs only a uniform polynomial factor.
This is the dirty-extension step of the length induction. -/
theorem dirty_mass_le (L : ℕ → ℕ) (j K d : ℕ) (hK : 0 < K)
    (δ : ℝ) (hδ : 0 ≤ δ) (hdeg : ∀ v, G.degree v ≤ K * d)
    (hshort : ∀ s ∈ Finset.Ico 2 j, (PathCleaning.ampleCount G s (L s) : ℝ) ≤
      δ * (Fintype.card A : ℝ) * (d : ℝ) ^ s) :
    ((PathCleaning.dirtyPaths G L j).card : ℝ) ≤
      δ * (j + 1 : ℕ) ^ 2 * (K : ℝ) ^ j * (Fintype.card A : ℝ) * (d : ℝ) ^ j := by
  have hnat := PathCleaning.card_dirtyPaths_le G L (K * d) hdeg j
  have hc : ((PathCleaning.dirtyPaths G L j).card : ℝ) ≤
      ∑ s ∈ Finset.Ico 2 j, ((j + 1 - s : ℕ) : ℝ) *
        ((K : ℝ) * d) ^ (j - s) * (PathCleaning.ampleCount G s (L s) : ℝ) := by
    exact_mod_cast hnat
  have heach (s : ℕ) (hs : s ∈ Finset.Ico 2 j) :
      ((j + 1 - s : ℕ) : ℝ) * ((K : ℝ) * d) ^ (j - s) *
        (PathCleaning.ampleCount G s (L s) : ℝ) ≤
      δ * (j + 1 : ℕ) * (K : ℝ) ^ j * (Fintype.card A : ℝ) * (d : ℝ) ^ j := by
    have hsj : s ≤ j := (Finset.mem_Ico.mp hs).2.le
    have hcoeff : ((j + 1 - s : ℕ) : ℝ) * ((K : ℝ) * d) ^ (j - s) ≤
        (j + 1 : ℕ) * (K : ℝ) ^ j * (d : ℝ) ^ (j - s) := by
      rw [mul_pow, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul (by exact_mod_cast Nat.sub_le (j + 1) s)
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ K by omega)) (Nat.sub_le j s))
        (by positivity) (by positivity)
    have hdp : (d : ℝ) ^ (j - s) * (d : ℝ) ^ s = (d : ℝ) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hsj]
    calc
      _ ≤ ((j + 1 : ℕ) * (K : ℝ) ^ j * (d : ℝ) ^ (j - s)) *
          (δ * (Fintype.card A : ℝ) * (d : ℝ) ^ s) :=
        mul_le_mul hcoeff (hshort s hs) (by positivity) (by positivity)
      _ = (δ * (j + 1 : ℕ) * (K : ℝ) ^ j * (Fintype.card A : ℝ)) *
          ((d : ℝ) ^ (j - s) * (d : ℝ) ^ s) := by ring
      _ = _ := by rw [hdp]
  have hcard : ((Finset.Ico 2 j).card : ℝ) ≤ (j + 1 : ℕ) := by
    exact_mod_cast (show (Finset.Ico 2 j).card ≤ j + 1 by simp; omega)
  calc
    _ ≤ ∑ s ∈ Finset.Ico 2 j, δ * (j + 1 : ℕ) * (K : ℝ) ^ j *
        (Fintype.card A : ℝ) * (d : ℝ) ^ j := hc.trans (Finset.sum_le_sum heach)
    _ = ((Finset.Ico 2 j).card : ℝ) *
        (δ * (j + 1 : ℕ) * (K : ℝ) ^ j * (Fintype.card A : ℝ) * (d : ℝ) ^ j) := by
      simp
    _ ≤ (j + 1 : ℕ) *
        (δ * (j + 1 : ℕ) * (K : ℝ) ^ j * (Fintype.card A : ℝ) * (d : ℝ) ^ j) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by push_cast; ring

end DirtyEstimate


/-- The all-length ordinary ample-path tail certificate. For each tolerance
all thresholds are uniform in the host and degree scale. Only exclusion of
`T_k(K_{q,q})` is assumed; no shorter subdivision is assumed absent, and no
cleanliness is imposed on the ampleness witnesses. -/
theorem exists_path_tail (k q K : ℕ) (hK : 0 < K) :
    ∀ j, 2 ≤ j → j ≤ k → ∀ ε : ℝ, 0 < ε →
      ∃ M d₀ : ℕ, 2 ≤ M ∧ PathTailEstimate.{u} k q K j M d₀ ε := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hjk ε hε
    let δ : ℝ := ε / (2 * (j + 1 : ℕ) ^ 2 * (K : ℝ) ^ j)
    have hKreal : 0 < (K : ℝ) := by exact_mod_cast hK
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hshort : ∀ s : ℕ, ∃ m D : ℕ, 2 ≤ m ∧
        (2 ≤ s → s < j → PathTailEstimate.{u} k q K s m D δ) := by
      intro s
      by_cases hs : 2 ≤ s ∧ s < j
      · obtain ⟨m, D, hm, htail⟩ := ih s hs.2 hs.1 (hs.2.le.trans hjk) δ hδ
        exact ⟨m, D, hm, fun _ _ => htail⟩
      · exact ⟨2, 0, le_rfl, fun h1 h2 => (hs ⟨h1, h2⟩).elim⟩
    choose L D hL hshort using hshort
    let B := PathCleaning.cleanCapacity L (j - 1)
    have hBnat : 0 < B := PathCleaning.cleanCapacity_pos L _ (fun t _ _ => hL t)
    have hB : 0 < (B : ℝ) := by exact_mod_cast hBnat
    let η : ℝ := ε / (2 * (B : ℝ))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨M, Dclean, hM, hclean⟩ := exists_clean_bound.{u} L k j q K hj hjk hK η hη
    let d₀ := max Dclean ((Finset.range j).sup D)
    refine ⟨M, d₀, hM, ?_⟩
    intro A _ _ G _ d hd hdeg hfree
    have hdc : Dclean ≤ d := (le_max_left _ _).trans hd
    have hc := hclean A G d hdc hdeg hfree
    have hdirt := dirty_mass_le G L j K d hK δ hδ.le hdeg (fun s hs => by
      have hs' := Finset.mem_Ico.mp hs
      have hDs : D s ≤ d := (Finset.le_sup (f := D) (Finset.mem_range.mpr hs'.2)).trans
        ((le_max_right _ _).trans hd)
      exact hshort s hs'.1 hs'.2 A G d hDs hdeg hfree)
    have hηeq : (B : ℝ) * η = ε / 2 := by
      dsimp [η]
      field_simp
    have hδeq : δ * (j + 1 : ℕ) ^ 2 * (K : ℝ) ^ j = ε / 2 := by
      dsimp [δ]
      have hp : (K : ℝ) ^ j ≠ 0 := ne_of_gt (pow_pos hKreal _)
      have hjp : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hc' : ((PathCleaning.cleanAmplePaths G L j M).card : ℝ) ≤
        (ε / 2) * (Fintype.card A : ℝ) * (d : ℝ) ^ j := by
      calc
        _ ≤ _ := hc
        _ = (ε / 2) * (Fintype.card A : ℝ) * (d : ℝ) ^ j := by
          change (Fintype.card A : ℝ) * ((B : ℝ) * (η * (d : ℝ) ^ j)) = _
          rw [← mul_assoc (B : ℝ), hηeq]
          ring
    rw [hδeq] at hdirt
    have hm : (PathCleaning.ampleCount G j M : ℝ) ≤
        ((PathCleaning.cleanAmplePaths G L j M).card : ℝ) +
          ((PathCleaning.dirtyPaths G L j).card : ℝ) := by
      exact_mod_cast PathCleaning.ampleCount_le_clean_add_dirty G L j M
    linarith


/-- The same certificate for any bipartite input embedded classwise in
`K_{q,q}`, and a real degree multiplier. Freeness is transported in the
correct direction, using the existing actual anchored copy map. -/
theorem exists_path_tail_of_input {U W : Type*} (B : U → W → Prop)
    (k j q : ℕ) (f : U ↪ Fin q) (g : W ↪ Fin q)
    (hj : 2 ≤ j) (hjk : j ≤ k) (K ε : ℝ) (hK : 0 < K) (hε : 0 < ε) :
    ∃ M d₀ : ℕ, 2 ≤ M ∧
      ∀ (A : Type u) [Fintype A] [DecidableEq A] (G : SimpleGraph A) [DecidableRel G.Adj]
        (d : ℕ), d₀ ≤ d → (∀ v, (G.degree v : ℝ) ≤ K * d) →
        ¬ Nonempty ((Tk B k).Copy G) →
        (PathCleaning.ampleCount G j M : ℝ) ≤ ε * (Fintype.card A : ℝ) * (d : ℝ) ^ j := by
  obtain ⟨N, hN⟩ := exists_nat_gt K
  have hNp : 0 < N := by exact_mod_cast hK.trans hN
  obtain ⟨M, d₀, hM, ht⟩ := exists_path_tail.{u} k q N hNp j hj hjk ε hε
  refine ⟨M, d₀, hM, ?_⟩
  intro A _ _ G _ d hd hdeg hfree
  apply ht A G d hd
  · intro v
    have hv := (hdeg v).trans
      (mul_le_mul_of_nonneg_right hN.le (Nat.cast_nonneg d))
    exact_mod_cast hv
  · rintro ⟨c⟩
    exact hfree ⟨c.comp (toCompleteCopy B q k f g)⟩

end Reservoir
