import FormalConjecturesUtil

/-! Balanced-density estimates for unions of overlapping rooted graph copies. -/

namespace Erdos571
namespace BalancedUnion

open Finset

variable {V : Type*} [DecidableEq V]

/-- Edges in a given finite set that have an endpoint in `S`. -/
def touching (E : Finset (Sym2 V)) (S : Finset V) : Finset (Sym2 V) :=
  E.filter (fun e => ∃ v ∈ S, v ∈ e)

@[simp] lemma mem_touching {E : Finset (Sym2 V)} {S : Finset V} {e : Sym2 V} :
    e ∈ touching E S ↔ e ∈ E ∧ ∃ v ∈ S, v ∈ e := by
  simp [touching]

/-- A rational lower bound on the edge density around all sets of nonroot vertices. -/
def HasDensity (a b : ℕ) (R S : Finset V) (E : Finset (Sym2 V)) : Prop :=
  ∀ X : Finset V, X ⊆ S \ R → b * X.card ≤ a * (touching E X).card

lemma union_step (a b : ℕ) (R S₀ S₁ : Finset V) (E₀ E₁ : Finset (Sym2 V))
    (hR : R ⊆ S₀)
    (hsupport : ∀ e ∈ E₀, ∀ v ∈ e, v ∈ S₀)
    (h₀ : b * (S₀ \ R).card ≤ a * E₀.card)
    (h₁ : HasDensity a b R S₁ E₁) :
    b * ((S₀ ∪ S₁) \ R).card ≤ a * (E₀ ∪ E₁).card := by
  have hnew : S₁ \ S₀ ⊆ S₁ \ R := by
    intro v hv
    simp only [mem_sdiff] at hv ⊢
    exact ⟨hv.1, fun hvr => hv.2 (hR hvr)⟩
  have hbalance := h₁ (S₁ \ S₀) hnew
  have hdis : Disjoint E₀ (touching E₁ (S₁ \ S₀)) := by
    rw [disjoint_left]
    intro e he₀ he₁
    obtain ⟨_, v, hv, hve⟩ := mem_touching.mp he₁
    exact (mem_sdiff.mp hv).2 (hsupport e he₀ v hve)
  have he_sub : E₀ ∪ touching E₁ (S₁ \ S₀) ⊆ E₀ ∪ E₁ := by
    intro e he
    rcases mem_union.mp he with he | he
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_touching.mp he).1
  have hedge : E₀.card + (touching E₁ (S₁ \ S₀)).card ≤ (E₀ ∪ E₁).card := by
    rw [← card_union_of_disjoint hdis]
    exact card_le_card he_sub
  have hset : ((S₀ ∪ S₁) \ R) = (S₀ \ R) ∪ (S₁ \ S₀) := by
    ext v
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hv | hv, hvr⟩
      · exact Or.inl ⟨hv, hvr⟩
      · by_cases hv₀ : v ∈ S₀
        · exact Or.inl ⟨hv₀, hvr⟩
        · exact Or.inr ⟨hv, hv₀⟩
    · rintro (⟨hv, hvr⟩ | ⟨hv, hv₀⟩)
      · exact ⟨Or.inl hv, hvr⟩
      · exact ⟨Or.inr hv, fun hvr => hv₀ (hR hvr)⟩
  have hset_dis : Disjoint (S₀ \ R) (S₁ \ S₀) := by
    rw [disjoint_left]
    intro v hv₀ hv₁
    exact (mem_sdiff.mp hv₁).2 (mem_sdiff.mp hv₀).1
  rw [hset, card_union_of_disjoint hset_dis, Nat.mul_add]
  calc
    b * (S₀ \ R).card + b * (S₁ \ S₀).card ≤
        a * E₀.card + a * (touching E₁ (S₁ \ S₀)).card :=
      Nat.add_le_add h₀ hbalance
    _ = a * (E₀.card + (touching E₁ (S₁ \ S₀)).card) := by ring
    _ ≤ a * (E₀ ∪ E₁).card := Nat.mul_le_mul_left a hedge

/-- A union of balanced rooted pieces has at least the same rational density.
The pieces may overlap arbitrarily, both in vertices and in edges. -/
lemma density_biUnion {ι : Type*} [DecidableEq ι]
    (a b : ℕ) (R : Finset V) (S : ι → Finset V) (E : ι → Finset (Sym2 V))
    (I : Finset ι)
    (hsupport : ∀ i ∈ I, ∀ e ∈ E i, ∀ v ∈ e, v ∈ S i)
    (hbalance : ∀ i ∈ I, HasDensity a b R (S i) (E i)) :
    b * ((I.biUnion S) \ R).card ≤ a * (I.biUnion E).card := by
  have h : b * ((R ∪ I.biUnion S) \ R).card ≤ a * (I.biUnion E).card := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      have hsupport' : ∀ j ∈ I, ∀ e ∈ E j, ∀ v ∈ e, v ∈ S j := by
        intro j hj
        exact hsupport j (mem_insert_of_mem hj)
      have hbalance' : ∀ j ∈ I, HasDensity a b R (S j) (E j) := by
        intro j hj
        exact hbalance j (mem_insert_of_mem hj)
      have hprev := ih hsupport' hbalance'
      have hgrow := union_step a b R (R ∪ I.biUnion S) (S i) (I.biUnion E) (E i)
        (subset_union_left) (by
          intro e he v hv
          obtain ⟨j, hj, hje⟩ := mem_biUnion.mp he
          exact mem_union_right R (mem_biUnion.mpr ⟨j, hj, hsupport' j hj e hje v hv⟩))
        hprev (hbalance i (mem_insert_self _ _))
      simpa only [biUnion_insert, union_assoc, union_left_comm, union_comm] using hgrow
  simpa only [union_sdiff_left] using h

lemma touching_map {W : Type*} [DecidableEq W] (f : V ↪ W)
    (E : Finset (Sym2 V)) (S : Finset V) :
    touching (E.map f.sym2Map) (S.map f) = (touching E S).map f.sym2Map := by
  ext e
  constructor
  · rintro h
    obtain ⟨he, v, hv, hve⟩ := mem_touching.mp h
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp he
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
    rw [Function.Embedding.sym2Map_apply, Sym2.mem_map] at hve
    obtain ⟨u, hue, huw⟩ := hve
    have hu : u = w := f.injective huw
    subst u
    exact mem_map.mpr ⟨e₀, mem_touching.mpr ⟨he₀, w, hw, hue⟩, rfl⟩
  · rintro h
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.mp h
    obtain ⟨he₀, w, hw, hwe⟩ := mem_touching.mp he₀
    refine mem_touching.mpr ⟨mem_map.mpr ⟨e₀, he₀, rfl⟩, f w,
      mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [Function.Embedding.sym2Map_apply, Sym2.mem_map]
    exact ⟨w, hwe, rfl⟩

lemma HasDensity.map {W : Type*} [DecidableEq W] {a b : ℕ}
    {R S : Finset V} {E : Finset (Sym2 V)} (h : HasDensity a b R S E)
    (f : V ↪ W) : HasDensity a b (R.map f) (S.map f) (E.map f.sym2Map) := by
  intro X hX
  obtain ⟨Y, hY, rfl⟩ := subset_map_iff.mp (hX.trans sdiff_subset)
  have hYR : Y ⊆ S \ R := by
    intro v hv
    refine mem_sdiff.mpr ⟨hY hv, ?_⟩
    intro hvr
    have hvX : f v ∈ Y.map f := mem_map.mpr ⟨v, hv, rfl⟩
    exact (mem_sdiff.mp (hX hvX)).2 (mem_map.mpr ⟨v, hvr, rfl⟩)
  simpa only [touching_map, card_map] using h Y hYR

/-- Applied to actual images of a fixed rooted graph, the union density bound does not
require copies to be disjoint outside their common roots. -/
lemma density_mapped_copies {U ι : Type*} [Fintype U] [DecidableEq U] [DecidableEq ι]
    (T : SimpleGraph U) [DecidableRel T.Adj] (a b : ℕ) (R : Finset U)
    (hT : HasDensity a b R univ T.edgeFinset)
    (I : Finset ι) (f : ι → U ↪ V) (R' : Finset V)
    (hR : ∀ i ∈ I, R.map (f i) = R') :
    b * ((I.biUnion (fun i => univ.map (f i))) \ R').card ≤
      a * (I.biUnion (fun i => T.edgeFinset.map (f i).sym2Map)).card := by
  apply density_biUnion
  · intro i hi e he v hve
    obtain ⟨e₀, _, rfl⟩ := mem_map.mp he
    rw [Function.Embedding.sym2Map_apply, Sym2.mem_map] at hve
    obtain ⟨w, _, hw⟩ := hve
    exact mem_map.mpr ⟨w, mem_univ _, hw⟩
  · intro i hi
    simpa only [hR i hi] using hT.map (f i)

/-- The moment/dimension form of the union estimate: vertex-coordinate freedom
is bounded by the edge-equation count plus the prescribed-root freedom. -/
lemma density_mapped_copies_budget {U ι : Type*} [Fintype U] [DecidableEq U] [DecidableEq ι]
    (T : SimpleGraph U) [DecidableRel T.Adj] (a b : ℕ) (R : Finset U)
    (hT : HasDensity a b R univ T.edgeFinset)
    (I : Finset ι) (f : ι → U ↪ V) (rootValue : U → V)
    (hR : ∀ i ∈ I, ∀ v ∈ R, f i v = rootValue v) :
    b * (I.biUnion (fun i => univ.map (f i))).card ≤
      a * (I.biUnion (fun i => T.edgeFinset.map (f i).sym2Map)).card + b * R.card := by
  classical
  let R' := R.image rootValue
  have hR' : ∀ i ∈ I, R.map (f i) = R' := by
    intro i hi
    ext v
    constructor
    · rintro hv
      obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
      exact mem_image.mpr ⟨w, hw, (hR i hi w hw).symm⟩
    · rintro hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      exact mem_map.mpr ⟨w, hw, hR i hi w hw⟩
  have h := density_mapped_copies T a b R hT I f R' hR'
  have hc := card_le_card_sdiff_add_card
    (s := I.biUnion (fun i => univ.map (f i))) (t := R')
  have hroot : R'.card ≤ R.card := card_image_le
  calc
    b * (I.biUnion (fun i => univ.map (f i))).card ≤
        b * (((I.biUnion (fun i => univ.map (f i))) \ R').card + R'.card) :=
      Nat.mul_le_mul_left b hc
    _ = b * (((I.biUnion (fun i => univ.map (f i))) \ R').card) + b * R'.card := by ring
    _ ≤ a * (I.biUnion (fun i => T.edgeFinset.map (f i).sym2Map)).card + b * R.card :=
      Nat.add_le_add h (Nat.mul_le_mul_left b hroot)

/-- Within-color injectivity is exactly what is needed for points in a bipartite
finite-field graph to define actual vertex embeddings. -/
def coloredEmbedding {U W : Type*} (side : U → Bool) (x : U → W)
    (hx : ∀ u v, side u = side v → x u = x v → u = v) : U ↪ Bool × W where
  toFun u := (side u, x u)
  inj' u v h := hx u v (congrArg Prod.fst h) (congrArg Prod.snd h)

end BalancedUnion
end Erdos571

