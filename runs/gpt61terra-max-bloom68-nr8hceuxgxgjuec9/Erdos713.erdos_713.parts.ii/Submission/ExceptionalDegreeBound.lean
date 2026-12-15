import Submission.ThreeSideUpper
import Submission.TropicalProfilesSpecialCases
import Submission.SixVertexThetaFull
import Submission.CounterexampleResearch
import Submission.LeafPeeling

/-!
# Exceptional degrees on one side of a bipartite graph

All copies are ordinary (not necessarily induced), and no declaration from
`Submission.Spec` is imported.  The universal envelope has `s` left vertices,
`k` universal vertices on the right, and `t` further right vertices for every
`k`-subset of the left side.

The general theorem is a known result: see Füredi--Simonovits,
arXiv:1306.5167, Section 9.3 (their graph `U^{+r}`).
-/

open SimpleGraph Filter Asymptotics
open scoped BigOperators

namespace Erdos713Exceptional

/-- The `k`-subsets of the `s` left labels. -/
abbrev KSubsets (s k : ℕ) := {A : Finset (Fin s) // A.card = k}

/-- Right vertices are universal, or indexed by a `k`-subset and a copy index. -/
def modelRightAdj {s k t : ℕ} (i : Fin s) : Fin k ⊕ (KSubsets s k × Fin t) → Prop
  | .inl _ => True
  | .inr (A, _) => i ∈ A.val

/-- The padded universal envelope used in the exceptional-degree theorem. -/
def model (s k t : ℕ) : SimpleGraph (Fin s ⊕ (Fin k ⊕ (KSubsets s k × Fin t))) where
  Adj p q := match p, q with
    | .inl i, .inr r => modelRightAdj i r
    | .inr r, .inl i => modelRightAdj i r
    | _, _ => False
  symm.symm := by
    intro p q h
    cases p <;> cases q <;> simp_all
  loopless.irrefl := by
    intro p
    cases p <;> simp

instance (s k t : ℕ) : DecidableRel (model s k t).Adj := by
  intro p q
  cases p with
  | inl i =>
    cases q with
    | inl j => exact isFalse id
    | inr r =>
      cases r with
      | inl j => exact isTrue trivial
      | inr p =>
        cases p
        dsimp [model, modelRightAdj]
        infer_instance
  | inr r =>
    cases q with
    | inl i =>
      cases r with
      | inl j => exact isTrue trivial
      | inr p =>
        cases p
        dsimp [model, modelRightAdj]
        infer_instance
    | inr r' => exact isFalse id

@[simp] theorem model_adj_universal (s k t : ℕ) (i : Fin s) (j : Fin k) :
    (model s k t).Adj (.inl i) (.inr (.inl j)) := by
  simp [model, modelRightAdj]

@[simp] theorem model_adj_subset (s k t : ℕ) (i : Fin s) (A : KSubsets s k) (j : Fin t) :
    (model s k t).Adj (.inl i) (.inr (.inr (A, j))) ↔ i ∈ A.val := Iff.rfl

/-- Common neighborhood, with the standard convention `N(∅)=V`. -/
noncomputable def common {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∀ a ∈ A, G.Adj a v)

@[simp] theorem mem_common {V : Type*} [Fintype V] (G : SimpleGraph V)
    {A : Finset V} {v : V} : v ∈ common G A ↔ ∀ a ∈ A, G.Adj a v := by
  classical
  simp [common]

/-- Common-neighborhood containment is symmetric for undirected graphs. -/
theorem subset_common_comm {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A B : Finset V) : A ⊆ common G B ↔ B ⊆ common G A := by
  constructor
  · intro h b hb
    apply (mem_common G).mpr
    intro a ha
    exact ((mem_common G).mp (h ha) b hb).symm
  · intro h a ha
    apply (mem_common G).mpr
    intro b hb
    exact ((mem_common G).mp (h hb) a ha).symm

/-- A deliberately generous threshold leaving room for all greedy choices. -/
noncomputable def threshold (s k t : ℕ) : ℕ :=
  s + k + Fintype.card (KSubsets s k) * t

/-- Three injective, mutually disjoint edge-preserving maps give an ordinary
copy of the universal model. -/
theorem model_contained_of_maps {V : Type*} (G : SimpleGraph V) (s k t : ℕ)
    (a : Fin s → V) (b : Fin k → V) (c : KSubsets s k × Fin t → V)
    (ha : Function.Injective a) (hb : Function.Injective b) (hc : Function.Injective c)
    (hab : ∀ i j, a i ≠ b j) (hac : ∀ i p, a i ≠ c p)
    (hbc : ∀ j p, b j ≠ c p)
    (huni : ∀ i j, G.Adj (a i) (b j))
    (hsub : ∀ i p, i ∈ p.1.val → G.Adj (a i) (c p)) :
    model s k t ⊑ G := by
  classical
  let f : Fin s ⊕ (Fin k ⊕ (KSubsets s k × Fin t)) → V :=
    Sum.elim a (Sum.elim b c)
  have hf : Function.Injective f := by
    intro x y hxy
    rcases x with i | j <;> rcases y with i' | j'
    · exact congrArg Sum.inl (ha hxy)
    · rcases j' with j' | p'
      · exact (hab i j' hxy).elim
      · exact (hac i p' hxy).elim
    · rcases j with j | p
      · exact (hab i' j hxy.symm).elim
      · exact (hac i' p hxy.symm).elim
    · rcases j with j | p <;> rcases j' with j' | p'
      · exact congrArg (fun z => Sum.inr (Sum.inl z)) (hb hxy)
      · exact (hbc j p' hxy).elim
      · exact (hbc j' p hxy.symm).elim
      · exact congrArg (fun z => Sum.inr (Sum.inr z)) (hc hxy)
  let hom : model s k t →g G := {
    toFun := f
    map_rel' := by
      intro x y hxy
      rcases x with i | j <;> rcases y with i' | j'
      · exact False.elim hxy
      · rcases j' with j' | p'
        · exact huni i j'
        · exact hsub i p' hxy
      · rcases j with j | p
        · exact (huni i' j).symm
        · exact (hsub i' p hxy).symm
      · exact False.elim hxy
  }
  exact ⟨⟨hom, hf⟩⟩

open scoped Classical in
/-- A rich set of `s` common neighbours of `k` distinct vertices contains
an ordinary copy of the model.  Every selected `k`-set has at least
`threshold s k t` common neighbours, so all remaining vertices can be
chosen distinctly and away from the two prescribed vertex sets. -/
theorem model_contained_of_heavy_configuration {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s k t : ℕ) (a : Fin s → V) (b : Fin k → V)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (huni : ∀ i j, G.Adj (a i) (b j))
    (hheavy : ∀ A : KSubsets s k,
      threshold s k t ≤ (common G (A.val.image a)).card) :
    model s k t ⊑ G := by
  classical
  let bad : Finset V := (Finset.univ.image a) ∪ (Finset.univ.image b)
  have hbad : bad.card ≤ s + k := by
    calc
      bad.card ≤ (Finset.univ.image a).card + (Finset.univ.image b).card :=
        Finset.card_union_le _ _
      _ ≤ s + k := by
        have h₁ := Finset.card_image_le (s := Finset.univ) (f := a)
        have h₂ := Finset.card_image_le (s := Finset.univ) (f := b)
        simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
        omega
  let cand : KSubsets s k × Fin t → Finset V := fun p =>
    common G (p.1.val.image a) \ bad
  have hlarge (p : KSubsets s k × Fin t) :
      Fintype.card (KSubsets s k × Fin t) ≤ (cand p).card := by
    have hh := hheavy p.1
    have hd := Finset.card_le_card_sdiff_add_card
      (s := common G (p.1.val.image a)) (t := bad)
    simp only [Fintype.card_prod, Fintype.card_fin]
    dsimp [cand, threshold] at *
    omega
  obtain ⟨c, hc, hcmem⟩ := Erdos713ThreeSide.greedy_selection cand hlarge
  have hcnot (p : KSubsets s k × Fin t) : c p ∉ bad :=
    (Finset.mem_sdiff.mp (hcmem p)).2
  have hac (i : Fin s) (p : KSubsets s k × Fin t) : a i ≠ c p := by
    intro heq
    apply hcnot p
    rw [← heq]
    simp [bad]
  have hbc (j : Fin k) (p : KSubsets s k × Fin t) : b j ≠ c p := by
    intro heq
    apply hcnot p
    rw [← heq]
    simp [bad]
  have hc_adj (i : Fin s) (p : KSubsets s k × Fin t) (hi : i ∈ p.1.val) :
      G.Adj (a i) (c p) := by
    apply (mem_common G).mp ((Finset.mem_sdiff.mp (hcmem p)).1)
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  exact model_contained_of_maps G s k t a b c ha hb hc
    (fun i j => (huni i j).ne) hac hbc huni hc_adj

open scoped Classical in
/-- The left neighbours of a right vertex. -/
noncomputable def leftNeighbors {L R : Type*} [Fintype L] [Fintype R]
    (H : SimpleGraph (L ⊕ R)) (r : R) : Finset L :=
  Finset.univ.filter (fun l => H.Adj (.inl l) (.inr r))

open scoped Classical in
/-- The left-neighbour count is bounded by the graph degree, even without
assuming bipartiteness. -/
theorem leftNeighbors_card_le_degree {L R : Type*} [Fintype L] [Fintype R]
    (H : SimpleGraph (L ⊕ R)) (r : R) :
    (leftNeighbors H r).card ≤ H.degree (.inr r) := by
  classical
  rw [← H.card_neighborFinset_eq_degree]
  apply Finset.card_le_card_of_injOn (Sum.inl : L → L ⊕ R)
  · intro l hl
    have hl' := (Finset.mem_filter.mp hl).2
    simpa using hl'.symm
  · intro a ha b hb hab
    exact Sum.inl.inj hab

open scoped Classical in
/-- Every bipartite graph with at most `k` degree-`>k` vertices on the right
embeds in a model, after padding the left side to size at least `k`.
Isolated vertices are included. -/
theorem contained_model_of_exceptional_degree {L R : Type*} [Fintype L] [Fintype R]
    (H : SimpleGraph (L ⊕ R)) (k : ℕ)
    (hbip : H ≤ completeBipartiteGraph L R)
    (hhigh : Nat.card {r : R // k < H.degree (.inr r)} ≤ k) :
    H ⊑ model (max (Fintype.card L) k) k (Fintype.card R) := by
  classical
  let s := max (Fintype.card L) k
  let eL : L ↪ Fin s := Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_fin]
    exact le_max_left _ _))
  let eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  let high (r : R) : Prop := k < H.degree (.inr r)
  have hhigh' : Fintype.card {r : R // high r} ≤ k := by
    rw [Fintype.card_eq_nat_card]
    exact hhigh
  let eU : {r : R // high r} ↪ Fin k := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa using hhigh'))
  have hext (r : R) (hr : ¬ high r) :
      ∃ A : Finset (Fin s), (leftNeighbors H r).image eL ⊆ A ∧ A.card = k := by
    apply Finset.exists_superset_card_eq
    · calc
        ((leftNeighbors H r).image eL).card ≤ (leftNeighbors H r).card := Finset.card_image_le
        _ ≤ H.degree (.inr r) := leftNeighbors_card_le_degree H r
        _ ≤ k := Nat.le_of_not_gt hr
    · simp only [Fintype.card_fin, s]
      exact le_max_right _ _
  let chosen (r : R) (hr : ¬ high r) : KSubsets s k :=
    ⟨Classical.choose (hext r hr), (Classical.choose_spec (hext r hr)).2⟩
  have hchosen (r : R) (hr : ¬ high r) :
      (leftNeighbors H r).image eL ⊆ (chosen r hr).val :=
    (Classical.choose_spec (hext r hr)).1
  let label (r : R) : Fin k ⊕ (KSubsets s k × Fin (Fintype.card R)) :=
    if hr : high r then Sum.inl (eU ⟨r, hr⟩)
    else Sum.inr (chosen r hr, eR r)
  have hlabel : Function.Injective label := by
    intro r r' heq
    by_cases hr : high r <;> by_cases hr' : high r'
    · simp only [label, dif_pos hr, dif_pos hr', Sum.inl.injEq] at heq
      exact congrArg Subtype.val (eU.injective heq)
    · simp [label, hr, hr'] at heq
    · simp [label, hr, hr'] at heq
    · simp only [label, dif_neg hr, dif_neg hr', Sum.inr.injEq, Prod.mk.injEq] at heq
      exact eR.injective heq.2
  have hcross (l : L) (r : R) (hadj : H.Adj (.inl l) (.inr r)) :
      (model s k (Fintype.card R)).Adj (.inl (eL l)) (.inr (label r)) := by
    by_cases hr : high r
    · simp [label, hr]
    · have hmem : l ∈ leftNeighbors H r := by simp [leftNeighbors, hadj]
      have himage : eL l ∈ (leftNeighbors H r).image eL :=
        Finset.mem_image.mpr ⟨l, hmem, rfl⟩
      simpa only [label, dif_neg hr, model_adj_subset] using hchosen r hr himage
  let f : L ⊕ R → Fin s ⊕ (Fin k ⊕ (KSubsets s k × Fin (Fintype.card R))) :=
    Sum.map eL label
  have hf : Function.Injective f := Sum.map_injective.mpr ⟨eL.injective, hlabel⟩
  let hom : H →g model s k (Fintype.card R) := {
    toFun := f
    map_rel' := by
      intro u v huv
      rcases u with l | r <;> rcases v with l' | r'
      · have hh := hbip huv
        simp [completeBipartiteGraph] at hh
      · exact hcross l r' huv
      · exact (hcross l' r huv.symm).symm
      · have hh := hbip huv
        simp [completeBipartiteGraph] at hh
  }
  exact ⟨⟨hom, hf⟩⟩

open scoped Classical in
/-- All `k`-element subsets of the host vertex set. -/
noncomputable def ksets {V : Type*} [Fintype V] (k : ℕ) : Finset (Finset V) :=
  Finset.univ.powersetCard k

open scoped Classical in
/-- The `k`-sets with fewer than `K` common neighbours. -/
noncomputable def lightSets {V : Type*} [Fintype V] (G : SimpleGraph V) (k K : ℕ) :
    Finset (Finset V) :=
  (ksets k).filter (fun A => (common G A).card < K)

open scoped Classical in
/-- The light `k`-sets contained in `N(T)`. -/
noncomputable def lightIn {V : Type*} [Fintype V] (G : SimpleGraph V) (k K : ℕ)
    (T : Finset V) : Finset (Finset V) :=
  (lightSets G k K).filter (fun A => A ⊆ common G T)

open scoped Classical in
/-- Dependent-choice deletion bound: in a model-free graph, deleting every
vertex lying in a light `k`-set of `N(T)` leaves fewer than `s` vertices.
The (slightly loose) factor `k` avoids a choice of one vertex per light set. -/
theorem common_card_le_light {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s k t : ℕ) (hk : 1 ≤ k)
    (hfree : (model s k t).Free G) (T : Finset V) (hT : T ∈ ksets k) :
    (common G T).card ≤ s + k * (lightIn G k (threshold s k t) T).card := by
  classical
  let U := common G T
  let bad := lightIn G k (threshold s k t) T
  let cover : Finset V := bad.biUnion id
  let good := U \ cover
  have hbadcard (A : Finset V) (hA : A ∈ bad) : A.card = k := by
    have hA' := (Finset.mem_filter.mp hA).1
    have hA'' := (Finset.mem_filter.mp hA').1
    exact (Finset.mem_powersetCard.mp hA'').2
  have hcover : cover.card ≤ bad.card * k := by
    apply Finset.card_biUnion_le_card_mul
    intro A hA
    exact (hbadcard A hA).le
  have hgood : good.card < s := by
    by_contra hn
    have hs : s ≤ Fintype.card good := by
      rw [Fintype.card_coe]
      exact Nat.le_of_not_gt hn
    let ea : Fin s ↪ good := Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simpa using hs))
    have hTk : T.card = k := (Finset.mem_powersetCard.mp hT).2
    let eb : Fin k ↪ T := Classical.choice (Function.Embedding.nonempty_of_card_le (by
      simp [hTk]))
    let a : Fin s → V := fun i => (ea i).val
    let b : Fin k → V := fun j => (eb j).val
    have ha : Function.Injective a := Subtype.val_injective.comp ea.injective
    have hb : Function.Injective b := Subtype.val_injective.comp eb.injective
    have huni (i : Fin s) (j : Fin k) : G.Adj (a i) (b j) := by
      have hai : a i ∈ U := (Finset.mem_sdiff.mp (ea i).property).1
      exact ((mem_common G).mp hai (b j) (eb j).property).symm
    have hheavy (A : KSubsets s k) :
        threshold s k t ≤ (common G (A.val.image a)).card := by
      by_contra hn'
      have hlt : (common G (A.val.image a)).card < threshold s k t := Nat.lt_of_not_ge hn'
      have hcard : (A.val.image a).card = k := by
        rw [Finset.card_image_of_injective _ ha, A.property]
      have hsub : A.val.image a ⊆ U := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_sdiff.mp (ea i).property).1
      have hlight : A.val.image a ∈ bad := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_filter.mpr ⟨?_, hlt⟩, hsub⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      have hnonempty : A.val.Nonempty := Finset.card_pos.mp (by rw [A.property]; omega)
      obtain ⟨i, hi⟩ := hnonempty
      have hcovermem : a i ∈ cover := Finset.mem_biUnion.mpr
        ⟨A.val.image a, hlight, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
      exact (Finset.mem_sdiff.mp (ea i).property).2 hcovermem
    exact hfree (model_contained_of_heavy_configuration G s k t a b ha hb huni hheavy)
  have hsplit : U.card ≤ good.card + cover.card :=
    Finset.card_le_card_sdiff_add_card
  calc
    (common G T).card = U.card := rfl
    _ ≤ good.card + cover.card := hsplit
    _ ≤ s + bad.card * k := Nat.add_le_add hgood.le hcover
    _ = s + k * (lightIn G k (threshold s k t) T).card := by simp [bad, Nat.mul_comm]

open scoped Classical in
/-- Reversing the incidence count between vertices and `k`-sets counts stars. -/
theorem sum_common_eq_sum_choose_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    (∑ T ∈ ksets k, (common G T).card) =
      ∑ v : V, (G.degree v).choose k := by
  classical
  let R : Finset V → V → Prop := fun T v => v ∈ common G T
  have habove (T : Finset V) : Finset.bipartiteAbove R Finset.univ T = common G T := by
    ext v
    simp [Finset.mem_bipartiteAbove, R]
  have hbelow (v : V) : Finset.bipartiteBelow R (ksets k) v =
      (G.neighborFinset v).powersetCard k := by
    ext T
    simp only [Finset.mem_bipartiteBelow, R, ksets, Finset.mem_powersetCard, mem_common,
      Finset.subset_iff, G.mem_neighborFinset]
    constructor
    · rintro ⟨⟨_, hcard⟩, h⟩
      exact ⟨fun a ha => (h a ha).symm, hcard⟩
    · rintro ⟨h, hcard⟩
      exact ⟨⟨fun _ _ => Finset.mem_univ _, hcard⟩, fun a ha => (h ha).symm⟩
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := ksets k) (t := (Finset.univ : Finset V)) R
  simpa only [habove, hbelow, Finset.card_powersetCard, G.card_neighborFinset_eq_degree]
    using hdouble

open scoped Classical in
/-- Every light set contributes at most `K^k` to the reverse count. -/
theorem sum_lightIn_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k K : ℕ) :
    (∑ T ∈ ksets k, (lightIn G k K T).card) ≤ K ^ k * (ksets (V := V) k).card := by
  classical
  let R : Finset V → Finset V → Prop := fun A T => A ⊆ common G T
  have habove (A : Finset V) : Finset.bipartiteAbove R (ksets k) A =
      (common G A).powersetCard k := by
    ext T
    simp only [Finset.mem_bipartiteAbove, R, ksets, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hc, hs⟩
      exact ⟨(subset_common_comm G A T).mp hs, hc⟩
    · rintro ⟨hs, hc⟩
      exact ⟨hc, (subset_common_comm G A T).mpr hs⟩
  have hbelow (T : Finset V) :
      Finset.bipartiteBelow R (lightSets G k K) T = lightIn G k K T := by
    rfl
  have hdouble := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := lightSets G k K) (t := ksets k) R
  have hcount : (∑ T ∈ ksets k, (lightIn G k K T).card) =
      ∑ A ∈ lightSets G k K, ((common G A).card).choose k := by
    simpa only [habove, hbelow, Finset.card_powersetCard] using hdouble.symm
  have hlight : (lightSets G k K).card ≤ (ksets (V := V) k).card :=
    Finset.card_filter_le _ _
  calc
    (∑ T ∈ ksets k, (lightIn G k K T).card) =
        ∑ A ∈ lightSets G k K, ((common G A).card).choose k := hcount
    _ ≤ ∑ _A ∈ lightSets G k K, K ^ k := by
      apply Finset.sum_le_sum
      intro A hA
      have hlt : (common G A).card < K := (Finset.mem_filter.mp hA).2
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hlt.le _)
    _ = (lightSets G k K).card * K ^ k := by simp
    _ ≤ (ksets (V := V) k).card * K ^ k := Nat.mul_le_mul_right _ hlight
    _ = K ^ k * (ksets (V := V) k).card := by ring

/-- A constant for the first dependent-choice moment bound. -/
noncomputable def momentConstant (s k t : ℕ) : ℕ := s + k * (threshold s k t) ^ k

open scoped Classical in
/-- In every model-free graph the total number of `k`-stars is `O(n^k)`,
with a completely explicit natural-number constant. -/
theorem sum_choose_degree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s k t : ℕ) (hk : 1 ≤ k)
    (hfree : (model s k t).Free G) :
    (∑ v : V, (G.degree v).choose k) ≤ momentConstant s k t * (Fintype.card V) ^ k := by
  classical
  let K := threshold s k t
  have hsum : (∑ T ∈ ksets k, (common G T).card) ≤
      (s + k * K ^ k) * (ksets (V := V) k).card := by
    calc
      (∑ T ∈ ksets k, (common G T).card) ≤
          ∑ T ∈ ksets k, (s + k * (lightIn G k K T).card) := by
        apply Finset.sum_le_sum
        intro T hT
        exact common_card_le_light G s k t hk hfree T hT
      _ = s * (ksets (V := V) k).card +
          k * ∑ T ∈ ksets k, (lightIn G k K T).card := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          Nat.cast_id]
        ring
      _ ≤ s * (ksets (V := V) k).card + k * (K ^ k * (ksets (V := V) k).card) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left k (sum_lightIn_le G k K)) _
      _ = (s + k * K ^ k) * (ksets (V := V) k).card := by ring
  have hcard : (ksets (V := V) k).card ≤ (Fintype.card V) ^ k := by
    simp only [ksets, Finset.card_powersetCard, Finset.card_univ]
    exact Nat.choose_le_pow _ _
  calc
    (∑ v : V, (G.degree v).choose k) = ∑ T ∈ ksets k, (common G T).card :=
      (sum_common_eq_sum_choose_degree G k).symm
    _ ≤ (s + k * K ^ k) * (ksets (V := V) k).card := hsum
    _ ≤ momentConstant s k t * (Fintype.card V) ^ k := by
      exact Nat.mul_le_mul_left _ hcard

/-- A convenient elementary power inequality, valid even at exponent zero. -/
theorem pow_add_le_two_pow_mul_sum (a b k : ℕ) :
    (a + b) ^ k ≤ 2 ^ k * (a ^ k + b ^ k) := by
  have hmax : a + b ≤ 2 * max a b := by
    have ha := le_max_left a b
    have hb := le_max_right a b
    omega
  have hpow : (max a b) ^ k ≤ a ^ k + b ^ k := by
    by_cases h : a ≤ b
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left (Nat.le_of_not_ge h)]
      omega
  calc
    (a + b) ^ k ≤ (2 * max a b) ^ k := Nat.pow_le_pow_left hmax k
    _ = 2 ^ k * (max a b) ^ k := by rw [mul_pow]
    _ ≤ 2 ^ k * (a ^ k + b ^ k) := Nat.mul_le_mul_left _ hpow

/-- Coefficient in the division-free edge bound. -/
noncomputable def edgeConstant (s k t : ℕ) : ℕ :=
  2 ^ k * (k.factorial * momentConstant s k t + k ^ k)

open scoped Classical in
/-- Finite, division-free exceptional-degree envelope bound. -/
theorem model_free_edge_pow_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s k t : ℕ) (hk : 1 ≤ k)
    (hfree : (model s k t).Free G) :
    (2 * G.edgeFinset.card) ^ k ≤ edgeConstant s k t * (Fintype.card V) ^ (2 * k - 1) := by
  classical
  let n := Fintype.card V
  let f : V → ℕ := fun v => G.degree v + 1 - k
  let z := ∑ v : V, f v
  have hpoint (v : V) : f v ^ k ≤ k.factorial * (G.degree v).choose k := by
    simpa only [f, Nat.descFactorial_eq_factorial_mul_choose] using
      Nat.pow_sub_le_descFactorial (G.degree v) k
  have hsum : (∑ v : V, f v ^ k) ≤ k.factorial * (momentConstant s k t * n ^ k) := by
    calc
      (∑ v : V, f v ^ k) ≤ ∑ v : V, k.factorial * (G.degree v).choose k :=
        Finset.sum_le_sum (fun v _ => hpoint v)
      _ = k.factorial * ∑ v : V, (G.degree v).choose k := by rw [Finset.mul_sum]
      _ ≤ k.factorial * (momentConstant s k t * n ^ k) :=
        Nat.mul_le_mul_left _ (sum_choose_degree_le G s k t hk hfree)
  have hkpred : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hjensen : z ^ k ≤ n ^ (k - 1) * ∑ v : V, f v ^ k := by
    have hj := pow_sum_le_card_mul_sum_pow
      (s := (Finset.univ : Finset V)) (f := f) (by intros; omega) (k - 1)
    simpa only [hkpred, Finset.card_univ, Nat.cast_id, n, z] using hj
  have hz : z ^ k ≤ (k.factorial * momentConstant s k t) * n ^ (2 * k - 1) := by
    calc
      z ^ k ≤ n ^ (k - 1) * ∑ v : V, f v ^ k := hjensen
      _ ≤ n ^ (k - 1) * (k.factorial * (momentConstant s k t * n ^ k)) :=
        Nat.mul_le_mul_left _ hsum
      _ = (k.factorial * momentConstant s k t) * n ^ (2 * k - 1) := by
        have he : k - 1 + k = 2 * k - 1 := by omega
        rw [← he, pow_add]
        ring
  have hdegree : (∑ v : V, G.degree v) ≤ z + k * n := by
    calc
      (∑ v : V, G.degree v) ≤ ∑ v : V, (f v + k) := by
        apply Finset.sum_le_sum
        intro v _
        dsimp [f]
        omega
      _ = z + k * n := by simp [z, n, Finset.sum_add_distrib, Nat.mul_comm]
  have hn_pow : n ^ k ≤ n ^ (2 * k - 1) := by
    by_cases hn : n = 0
    · rw [hn]
      simp [Nat.ne_of_gt (by omega : 0 < k), Nat.ne_of_gt (by omega : 0 < 2 * k - 1)]
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn) (by omega)
  have hkn : (k * n) ^ k ≤ k ^ k * n ^ (2 * k - 1) := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ hn_pow
  have hsum_pow : (z + k * n) ^ k ≤ edgeConstant s k t * n ^ (2 * k - 1) := by
    calc
      (z + k * n) ^ k ≤ 2 ^ k * (z ^ k + (k * n) ^ k) :=
        pow_add_le_two_pow_mul_sum z (k * n) k
      _ ≤ 2 ^ k * ((k.factorial * momentConstant s k t) * n ^ (2 * k - 1) +
          k ^ k * n ^ (2 * k - 1)) := Nat.mul_le_mul_left _ (Nat.add_le_add hz hkn)
      _ = edgeConstant s k t * n ^ (2 * k - 1) := by simp only [edgeConstant]; ring
  have hedge : (2 * G.edgeFinset.card) ≤ z + k * n := by
    simpa only [G.sum_degrees_eq_twice_card_edges] using hdegree
  exact (Nat.pow_le_pow_left hedge k).trans hsum_pow

open scoped Classical in
/-- The power bound also holds for the extremal number, including small `n`
and the empty-supremum case. -/
theorem extremal_model_pow_le (n s k t : ℕ) (hk : 1 ≤ k) :
    (2 * extremalNumber n (model s k t)) ^ k ≤ edgeConstant s k t * n ^ (2 * k - 1) := by
  classical
  have hmono : Monotone (fun m : ℕ => (2 * m) ^ k) := by
    intro a b hab
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hab) k
  have hkne : k ≠ 0 := by omega
  unfold extremalNumber
  change (fun m : ℕ => (2 * m) ^ k)
    (Finset.sup {G : SimpleGraph (Fin n) | (model s k t).Free G}
      (fun G => G.edgeFinset.card)) ≤ _
  calc
    _ = Finset.sup {G : SimpleGraph (Fin n) | (model s k t).Free G}
          (fun G => (2 * G.edgeFinset.card) ^ k) :=
      Finset.apply_sup_eq_sup_comp_of_linearOrder (fun m : ℕ => (2 * m) ^ k)
        hmono (by simp [hkne])
    _ ≤ _ := by
      apply Finset.sup_le
      intro G hG
      have hfree : (model s k t).Free G := by simpa using hG
      simpa only [Fintype.card_fin] using model_free_edge_pow_le G s k t hk hfree

open scoped Classical in
/-- Every ordinary subgraph of the model inherits the same edge-power bound. -/
theorem extremal_subgraph_pow_le {W : Type*} (H : SimpleGraph W) (n s k t : ℕ)
    (hk : 1 ≤ k) (hsub : H ⊑ model s k t) :
    (2 * extremalNumber n H) ^ k ≤ edgeConstant s k t * n ^ (2 * k - 1) := by
  have hmono : extremalNumber n H ≤ extremalNumber n (model s k t) := hsub.extremalNumber_le
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hmono) k).trans
    (extremal_model_pow_le n s k t hk)

open scoped Classical in
/-- The explicit bound for an arbitrary labelled bipartite graph with at most
`k` exceptional right vertices. -/
theorem extremal_exceptional_pow_le {L R : Type*} [Fintype L] [Fintype R]
    (H : SimpleGraph (L ⊕ R)) (n k : ℕ) (hk : 1 ≤ k)
    (hbip : H ≤ completeBipartiteGraph L R)
    (hhigh : Nat.card {r : R // k < H.degree (.inr r)} ≤ k) :
    (2 * extremalNumber n H) ^ k ≤
      edgeConstant (max (Fintype.card L) k) k (Fintype.card R) * n ^ (2 * k - 1) :=
  extremal_subgraph_pow_le H n (max (Fintype.card L) k) k (Fintype.card R) hk
    (contained_model_of_exceptional_degree H k hbip hhigh)

/-- Turn a division-free integer `k`th-power estimate into an explicit real
`n^(2-1/k)` estimate.  The constant is deliberately not optimized. -/
theorem rpow_bound_of_nat_pow_le (m n B k : ℕ) (hk : 1 ≤ k)
    (h : (2 * m) ^ k ≤ B * n ^ (2 * k - 1)) :
    (m : ℝ) ≤ ((B : ℝ) + 1) * (n : ℝ) ^ (2 - 1 / (k : ℝ)) := by
  have hkne : k ≠ 0 := by omega
  have hkreal : (k : ℝ) ≠ 0 := by exact_mod_cast hkne
  have hexponent : (2 - 1 / (k : ℝ)) * (k : ℝ) = ((2 * k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    field_simp
  let x : ℝ := (n : ℝ) ^ (2 - 1 / (k : ℝ))
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hxpow : x ^ k = (n : ℝ) ^ (2 * k - 1) := by
    calc
      x ^ k = ((n : ℝ) ^ (2 - 1 / (k : ℝ))) ^ (k : ℝ) :=
        (Real.rpow_natCast _ k).symm
      _ = (n : ℝ) ^ ((2 - 1 / (k : ℝ)) * (k : ℝ)) :=
        (Real.rpow_mul (by positivity) _ _).symm
      _ = (n : ℝ) ^ (2 * k - 1) := by rw [hexponent, Real.rpow_natCast]
  have hm : m ^ k ≤ B * n ^ (2 * k - 1) :=
    (Nat.pow_le_pow_left (by omega : m ≤ 2 * m) k).trans h
  have hconst : B ≤ (B + 1) ^ k := by
    calc
      B ≤ B + 1 := by omega
      _ = (B + 1) ^ 1 := by simp
      _ ≤ (B + 1) ^ k := Nat.pow_le_pow_right (by omega) hk
  have hreal : (m : ℝ) ^ k ≤ (B : ℝ) * (n : ℝ) ^ (2 * k - 1) := by
    exact_mod_cast hm
  have hconstreal : (B : ℝ) ≤ ((B : ℝ) + 1) ^ k := by exact_mod_cast hconst
  have hrhs : 0 ≤ ((B : ℝ) + 1) * x := mul_nonneg (by positivity) hx
  apply le_of_pow_le_pow_left₀ hkne hrhs
  calc
    (m : ℝ) ^ k ≤ (B : ℝ) * (n : ℝ) ^ (2 * k - 1) := hreal
    _ ≤ ((B : ℝ) + 1) ^ k * (n : ℝ) ^ (2 * k - 1) :=
      mul_le_mul_of_nonneg_right hconstreal (by positivity)
    _ = (((B : ℝ) + 1) * x) ^ k := by rw [mul_pow, hxpow]

open scoped Classical in
/-- General `O(n^(2-1/k))` bound for every ordinary subgraph of the model. -/
theorem extremal_subgraph_isBigO {W : Type*} (H : SimpleGraph W) (s k t : ℕ)
    (hk : 1 ≤ k) (hsub : H ⊑ model s k t) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (2 - 1 / (k : ℝ))) := by
  refine IsBigO.of_bound ((edgeConstant s k t : ℝ) + 1) (Eventually.of_forall ?_)
  intro n
  simpa only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using
      rpow_bound_of_nat_pow_le (extremalNumber n H) n (edgeConstant s k t) k hk
        (extremal_subgraph_pow_le H n s k t hk hsub)

open scoped Classical in
/-- The requested bound for every labelled bipartite graph with at most `k`
vertices of degree exceeding `k` on the right. -/
theorem extremal_exceptional_isBigO {L R : Type*} [Fintype L] [Fintype R]
    (H : SimpleGraph (L ⊕ R)) (k : ℕ) (hk : 1 ≤ k)
    (hbip : H ≤ completeBipartiteGraph L R)
    (hhigh : Nat.card {r : R // k < H.degree (.inr r)} ≤ k) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (2 - 1 / (k : ℝ))) :=
  extremal_subgraph_isBigO H (max (Fintype.card L) k) k (Fintype.card R) hk
    (contained_model_of_exceptional_degree H k hbip hhigh)

open scoped Classical in
/-- Unlabelled bipartition version.  Mathlib bipartitions need not cover
isolated vertices, so all vertices outside the indicated left side are
placed on the right. -/
theorem contained_model_of_bipartition {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V) (k : ℕ)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set V) // k < H.degree r.val} ≤ k) :
    H ⊑ model (max (Fintype.card left) k) k (Fintype.card (leftᶜ : Set V)) := by
  classical
  have hcomp : H.IsBipartiteWith left leftᶜ := by
    refine ⟨disjoint_compl_right, ?_⟩
    intro x y hxy
    rcases hbip.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hx, Set.disjoint_right.mp hbip.disjoint hy⟩
    · exact Or.inr ⟨Set.disjoint_right.mp hbip.disjoint hx, hy⟩
  let e : left ⊕ (leftᶜ : Set V) ≃ V := Equiv.Set.sumCompl left
  let H' : SimpleGraph (left ⊕ (leftᶜ : Set V)) := H.comap e
  have hbip' : H' ≤ completeBipartiteGraph left (leftᶜ : Set V) := by
    intro u v huv
    rcases u with l | r <;> rcases v with l' | r'
    · have hh : H.Adj l.val l'.val := by simpa [H', e] using huv
      rcases hcomp.mem_of_adj hh with ⟨_, hz⟩ | ⟨hz, _⟩
      · exact (hz l'.property).elim
      · exact (hz l.property).elim
    · simp [completeBipartiteGraph]
    · simp [completeBipartiteGraph]
    · have hh : H.Adj r.val r'.val := by simpa [H', e] using huv
      rcases hcomp.mem_of_adj hh with ⟨hz, _⟩ | ⟨_, hz⟩
      · exact (r.property hz).elim
      · exact (r'.property hz).elim
  have hdeg (r : (leftᶜ : Set V)) : H'.degree (.inr r) = H.degree r.val := by
    have h := (SimpleGraph.Iso.comap e H).degree_eq (Sum.inr r)
    change H.degree r.val = H'.degree (.inr r) at h
    exact h.symm
  have hhigh' : Nat.card {r : (leftᶜ : Set V) // k < H'.degree (.inr r)} ≤ k := by
    simpa only [hdeg] using hhigh
  have hcontained : H' ⊑ model (max (Fintype.card left) k) k
      (Fintype.card (leftᶜ : Set V)) :=
    contained_model_of_exceptional_degree H' k hbip' hhigh'
  exact (SimpleGraph.Iso.comap e H).symm.isContained.trans hcontained

open scoped Classical in
/-- **Exceptional-degree Turán bound.**  For any finite graph with the
indicated bipartition and at most `k` vertices of degree `> k` on one side,
`ex(n,H) = O(n^(2-1/k))`.  Includes `k=1`, isolated vertices, and empty sides. -/
theorem extremal_bipartition_isBigO {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V) (k : ℕ) (hk : 1 ≤ k)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set V) // k < H.degree r.val} ≤ k) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (2 - 1 / (k : ℝ))) :=
  extremal_subgraph_isBigO H (max (Fintype.card left) k) k
    (Fintype.card (leftᶜ : Set V)) hk
    (contained_model_of_bipartition H left other k hbip hhigh)

open scoped Classical in
/-- With a degree threshold `k` and an arbitrary exceptional budget `r`, the
same theorem gives the uniform bound with exponent `2-1/max(k,r)`. -/
theorem extremal_exception_budget_isBigO {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V) (k r : ℕ) (hk : 1 ≤ k)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {v : (leftᶜ : Set V) // k < H.degree v.val} ≤ r) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (2 - 1 / (max k r : ℝ))) := by
  let d := max k r
  have hdk : k ≤ d := le_max_left _ _
  have hdr : r ≤ d := le_max_right _ _
  let f : {v : (leftᶜ : Set V) // d < H.degree v.val} →
      {v : (leftᶜ : Set V) // k < H.degree v.val} :=
    fun v => ⟨v.val, lt_of_le_of_lt hdk v.property⟩
  have hinj : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    simpa [f] using congrArg
      (fun z : {v : (leftᶜ : Set V) // k < H.degree v.val} => z.val) h
  have hhigh' : Nat.card {v : (leftᶜ : Set V) // d < H.degree v.val} ≤ d :=
    (Nat.card_le_card_of_injective f hinj).trans (hhigh.trans hdr)
  simpa [d, Nat.cast_max] using
    extremal_bipartition_isBigO H left other d (hk.trans hdk) hbip hhigh'

open scoped Classical in
/-- Every finite forbidden graph with at least two edges has a linear lower
bound.  The underlying construction is a matching or a star. -/
theorem linear_isBigO_extremal_of_two_edges {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hedges : 2 ≤ H.edgeFinset.card) :
    IsBigO atTop (fun n : ℕ => (n : ℝ))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H' : SimpleGraph (Fin (Fintype.card V)) := H.map e
  let : DecidableRel H'.Adj := Classical.decRel _
  have hiso : H ≃g H' := SimpleGraph.Iso.map e H
  have hedges' : 2 ≤ H'.edgeFinset.card := by
    rw [← hiso.card_edgeFinset_eq]
    exact hedges
  have hlower (n : ℕ) : n / 2 ≤ extremalNumber n H := by
    have h := Erdos713Research.two_edges_extremal_linear_lower
      (Fintype.card V) n H' hedges'
    simpa only [← SimpleGraph.extremalNumber_congr_right hiso] using h
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnat : n ≤ 4 * extremalNumber n H := by
    have hh : n ≤ 4 * (n / 2) := by omega
    exact hh.trans (Nat.mul_le_mul_left 4 (hlower n))
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast hnat

open scoped Classical in
/-- The `k=1` exceptional family with at least two edges has `Θ(n)` growth. -/
theorem exceptional_one_isTheta {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set V) // 1 < H.degree r.val} ≤ 1)
    (hedges : 2 ≤ H.edgeFinset.card) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  refine ⟨?_, linear_isBigO_extremal_of_two_edges H hedges⟩
  have h := extremal_bipartition_isBigO H left other 1 (by omega) hbip hhigh
  norm_num at h
  exact h

open scoped Classical in
/-- A `3/2` upper bound plus a four-cycle yields full two-sided growth,
without assuming the existence of a leading constant. -/
theorem contains_C4_isTheta_of_upper {W : Type*} (H : SimpleGraph W)
    (hc4 : cycleGraph 4 ⊑ H)
    (hupper : IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ))) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine ⟨hupper, IsBigO.of_bound 64 ?_⟩
  filter_upwards [eventually_ge_atTop 8] with n hn
  have hlow := Erdos713SixVertex.extremal_contains_C4_lower_all_large H hc4 n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  linarith

open scoped Classical in
/-- A `5/3` upper bound plus `K₃,₃` yields full two-sided growth,
using the independently formalized norm-graph lower bound. -/
theorem contains_K33_isTheta_of_upper {W : Type*} (H : SimpleGraph W)
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ H)
    (hupper : IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ))) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  refine ⟨hupper, IsBigO.of_bound 1024 ?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hmono : (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) ≤
      (extremalNumber n H : ℝ) := by exact_mod_cast hK.extremalNumber_le (n := n)
  have hlow := (Erdos713SixVertexTheta.extremal_K33_lower_all_large n hn).trans hmono
  simp only [Real.norm_eq_abs, Nat.abs_cast,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  linarith

open scoped Classical in
/-- The exceptional `k=2` family containing `C₄` has `Θ(n^(3/2))` growth. -/
theorem exceptional_two_C4_isTheta {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set V) // 2 < H.degree r.val} ≤ 2)
    (hc4 : cycleGraph 4 ⊑ H) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply contains_C4_isTheta_of_upper H hc4
  have h := extremal_bipartition_isBigO H left other 2 (by omega) hbip hhigh
  norm_num at h
  exact h

open scoped Classical in
/-- The exceptional `k=3` family containing `K₃,₃` has `Θ(n^(5/3))` growth. -/
theorem exceptional_three_K33_isTheta {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set V) // 3 < H.degree r.val} ≤ 3)
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ H) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  apply contains_K33_isTheta_of_upper H hK
  have h := extremal_bipartition_isBigO H left other 3 (by omega) hbip hhigh
  norm_num at h
  exact h

/-- A positive sharp power asymptotic cannot have a larger exponent than a
power upper bound. -/
theorem equivalent_exponent_le_of_isBigO {W : Type*} (G : SimpleGraph W)
    {a b c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a))
    (hbig : IsBigO atTop (fun n : ℕ => (extremalNumber n G : ℝ))
      (fun n : ℕ => (n : ℝ) ^ b)) : a ≤ b := by
  by_contra hnot
  have hab : b < a := lt_of_not_ge hnot
  have hlittle : IsLittleO atTop (fun n : ℕ => (n : ℝ) ^ b)
      (fun n : ℕ => c * (n : ℝ) ^ a) :=
    (Erdos713C4Upper.natCast_rpow_isLittleO_of_lt hab).const_mul_right (ne_of_gt hc)
  have hreverse : IsBigO atTop (fun n : ℕ => c * (n : ℝ) ^ a)
      (fun n : ℕ => (n : ℝ) ^ b) := heq.isBigO_symm.trans hbig
  have hfreq : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ b ≠ 0 := by
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact ne_of_gt (Real.rpow_pos_of_pos hn' _)
  exact hlittle.not_isBigO hfreq hreverse

open scoped Classical in
/-- Consequence for the exponent in Erdős 713: the degree hypothesis alone
only gives an upper bound; it does not force rationality. -/
theorem exceptional_exponent_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V) (k : ℕ) (hk : 1 ≤ k)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set V) // k < H.degree r.val} ≤ k)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a ≤ 2 - 1 / (k : ℝ) :=
  equivalent_exponent_le_of_isBigO H hc heq
    (extremal_bipartition_isBigO H left other k hk hbip hhigh)

/-- The lower exponent restriction for a finite graph, independent of
bipartiteness. -/
theorem positive_power_exponent_at_least_one {V : Type*} [Fintype V]
    (H : SimpleGraph V) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : 1 ≤ a := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let H' : SimpleGraph (Fin (Fintype.card V)) := H.map e
  have hiso : H ≃g H' := SimpleGraph.Iso.map e H
  have heq' : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H' : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) := by
    simpa only [← SimpleGraph.extremalNumber_congr_right hiso] using heq
  exact Erdos713Research.positive_power_exponent_at_least_one
    (Fintype.card V) H' hc heq'

open scoped Classical in
/-- At `k=1`, any positive sharp power is exactly linear. -/
theorem exceptional_one_exponent_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set V) // 1 < H.degree r.val} ≤ 1)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = 1 := by
  have hupper := exceptional_exponent_le H left other 1 (by omega) hbip hhigh hc heq
  have hlower := positive_power_exponent_at_least_one H hc heq
  norm_num at hupper
  exact le_antisymm hupper hlower

open scoped Classical in
/-- At `k=2`, containing a four-cycle supplies the matching lower bound. -/
theorem exceptional_two_C4_exponent_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set V) // 2 < H.degree r.val} ≤ 2)
    (hc4 : cycleGraph 4 ⊑ H) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = (3 : ℝ) / 2 := by
  have hupper := exceptional_exponent_le H left other 2 (by omega) hbip hhigh hc heq
  have hlower := Erdos713TropicalSpecialCases.exponent_ge_three_halves_of_contains_cycle4 H hc4 heq
  norm_num at hupper
  exact le_antisymm hupper hlower

open scoped Classical in
/-- Thus such graphs cannot be irrational-exponent witnesses to Erdős 713. -/
theorem exceptional_two_C4_rationality {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set V) // 2 < H.degree r.val} ≤ 2)
    (hc4 : cycleGraph 4 ⊑ H) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  have ha := exceptional_two_C4_exponent_eq H left other hbip hhigh hc4 hc heq
  exact ⟨3 / 2, by norm_num [ha]⟩

open scoped Classical in
/-- At `k=3`, containing `K₃,₃` supplies the matching norm-graph lower bound. -/
theorem exceptional_three_K33_exponent_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set V) // 3 < H.degree r.val} ≤ 3)
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ H) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = (5 : ℝ) / 3 := by
  have hupper := exceptional_exponent_le H left other 3 (by omega) hbip hhigh hc heq
  have hmono : IsBigO atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
    apply isBigO_of_le atTop
    intro n
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (hK.extremalNumber_le (n := n))
  have hbig : IsBigO atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a) :=
    (hmono.trans heq.isBigO).trans (isBigO_const_mul_self c (fun n : ℕ => (n : ℝ) ^ a) atTop)
  have hlower := Erdos713SixVertexK33Lower.exponent_ge_five_thirds_of_isBigO a hbig
  norm_num at hupper
  exact le_antisymm hupper hlower

open scoped Classical in
/-- Matching `K₃,₃` makes the exponent rational, conditional on a sharp power. -/
theorem exceptional_three_K33_rationality {V : Type*} [Fintype V]
    (H : SimpleGraph V) (left other : Set V)
    (hbip : H.IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set V) // 3 < H.degree r.val} ≤ 3)
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ H) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ∈ Set.range ((↑) : ℚ → ℝ) := by
  have ha := exceptional_three_K33_exponent_eq H left other hbip hhigh hK hc heq
  exact ⟨5 / 3, by norm_num [ha]⟩

open scoped Classical in
/-- The exceptional-degree upper bound transfers from the 2-core to the
original graph, without assuming that a sharp power asymptotic exists. -/
theorem two_core_exceptional_isBigO {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore H S)
    (left other : Set S) (k : ℕ) (hk : 1 ≤ k)
    (hbip : (H.induce S).IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set S) // k < (H.induce S).degree r.val} ≤ k) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (2 - 1 / (k : ℝ))) := by
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hkR
  have hdiv : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one₀ hkpos).2 hkR
  have hexp : (1 : ℝ) ≤ 2 - 1 / (k : ℝ) := by linarith
  have hlin : IsBigO atTop (fun n : ℕ => (n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (2 - 1 / (k : ℝ))) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnle : (n : ℝ) ≤ (n : ℝ) ^ (2 - 1 / (k : ℝ)) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR hexp
    simpa only [Real.norm_eq_abs, Nat.abs_cast, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hnle
  let D : ℝ := ((Fintype.card V * (Fintype.card V - 2) : ℕ) : ℝ)
  have hupper := (extremal_bipartition_isBigO (H.induce S) left other k hk hbip hhigh).add
    (hlin.const_mul_left D)
  have hlinearGap : IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (extremalNumber n (H.induce S) : ℝ) + D * (n : ℝ)) := by
    apply isBigO_of_le atTop
    intro n
    have hn : (extremalNumber n H : ℝ) ≤
        (extremalNumber n (H.induce S) : ℝ) + D * (n : ℝ) := by
      dsimp [D]
      exact_mod_cast (LeafPeeling.two_core_extremal_bounds H S hS n).2
    have hnonneg : 0 ≤ (extremalNumber n (H.induce S) : ℝ) + D * (n : ℝ) := by
      dsimp [D]
      positivity
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg hnonneg] using hn
  exact hlinearGap.trans hupper

open scoped Classical in
/-- An exceptional `k=1` 2-core and at least two original edges give full
linear growth for the original graph. -/
theorem two_core_exceptional_one_isTheta {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore H S)
    (left other : Set S) (hbip : (H.induce S).IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set S) // 1 < (H.induce S).degree r.val} ≤ 1)
    (hedges : 2 ≤ H.edgeFinset.card) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  refine ⟨?_, linear_isBigO_extremal_of_two_edges H hedges⟩
  have h := two_core_exceptional_isBigO H S hS left other 1 (by omega) hbip hhigh
  norm_num at h
  exact h

open scoped Classical in
/-- If an exceptional `k=2` 2-core is present and the original graph contains
`C₄`, the original graph has full `Θ(n^(3/2))` growth. -/
theorem two_core_exceptional_two_C4_isTheta {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore H S)
    (left other : Set S) (hbip : (H.induce S).IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set S) // 2 < (H.induce S).degree r.val} ≤ 2)
    (hc4 : cycleGraph 4 ⊑ H) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply contains_C4_isTheta_of_upper H hc4
  have h := two_core_exceptional_isBigO H S hS left other 2 (by omega) hbip hhigh
  norm_num at h
  exact h

open scoped Classical in
/-- If an exceptional `k=3` 2-core is present and the original graph contains
`K₃,₃`, the original graph has full `Θ(n^(5/3))` growth. -/
theorem two_core_exceptional_three_K33_isTheta {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore H S)
    (left other : Set S) (hbip : (H.induce S).IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set S) // 3 < (H.induce S).degree r.val} ≤ 3)
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ H) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  apply contains_K33_isTheta_of_upper H hK
  have h := two_core_exceptional_isBigO H S hS left other 3 (by omega) hbip hhigh
  norm_num at h
  exact h

open scoped Classical in
/-- The same upper exponent applies if the exceptional-degree condition is
imposed only on the 2-core: leaf peeling preserves all superlinear sharp power
laws.  The exponent-one case is handled separately. -/
theorem two_core_exceptional_exponent_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore H S)
    (left other : Set S) (k : ℕ) (hk : 1 ≤ k)
    (hbip : (H.induce S).IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set S) // k < (H.induce S).degree r.val} ≤ k)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a ≤ 2 - 1 / (k : ℝ) := by
  by_cases hunit : a = 1
  · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hkR
    have hdiv : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one₀ hkpos).2 hkR
    linarith
  · have ha : 1 < a := lt_of_le_of_ne
      (positive_power_exponent_at_least_one H hc heq) (Ne.symm hunit)
    have hcore : IsEquivalent atTop
        (fun n : ℕ => (extremalNumber n (H.induce S) : ℝ))
        (fun n : ℕ => c * (n : ℝ) ^ a) :=
      (LeafPeeling.two_core_power_iff H S hS ha (ne_of_gt hc)).mp heq
    exact exceptional_exponent_le (H.induce S) left other k hk hbip hhigh hc hcore

open scoped Classical in
/-- If the 2-core satisfies the `k=2` exceptional-degree condition and
contains a four-cycle, any positive sharp exponent is `3/2`.  No restriction
on the number of vertices peeled from the original graph is needed. -/
theorem two_core_exceptional_two_C4_exponent_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore H S)
    (left other : Set S) (hbip : (H.induce S).IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set S) // 2 < (H.induce S).degree r.val} ≤ 2)
    (hc4 : cycleGraph 4 ⊑ H.induce S) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = (3 : ℝ) / 2 := by
  have hc4H : cycleGraph 4 ⊑ H :=
    hc4.trans (SimpleGraph.Embedding.induce (G := H) S).isContained
  have hlow := Erdos713TropicalSpecialCases.exponent_ge_three_halves_of_contains_cycle4 H hc4H heq
  have ha : 1 < a := by linarith
  have hcore : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (H.induce S) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) :=
    (LeafPeeling.two_core_power_iff H S hS ha (ne_of_gt hc)).mp heq
  exact exceptional_two_C4_exponent_eq (H.induce S) left other hbip hhigh hc4 hc hcore

open scoped Classical in
/-- Consequently, an irrational-power witness with such a 2-core must have
no four-cycle in that core. -/
theorem irrational_exceptional_two_core_C4_free {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore H S)
    (left other : Set S) (hbip : (H.induce S).IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set S) // 2 < (H.induce S).degree r.val} ≤ 2)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a))
    (hirr : a ∉ Set.range ((↑) : ℚ → ℝ)) : (cycleGraph 4).Free (H.induce S) := by
  intro hc4
  have ha := two_core_exceptional_two_C4_exponent_eq H S hS left other hbip hhigh hc4 hc heq
  exact hirr ⟨3 / 2, by norm_num [ha]⟩

open scoped Classical in
/-- The analogous reduction for a `k=3` exceptional 2-core containing `K₃,₃`:
the quadratic norm-graph lower bound forces exponent `5/3`. -/
theorem two_core_exceptional_three_K33_exponent_eq {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore H S)
    (left other : Set S) (hbip : (H.induce S).IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set S) // 3 < (H.induce S).degree r.val} ≤ 3)
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ H.induce S) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = (5 : ℝ) / 3 := by
  have hKH : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ H :=
    hK.trans (SimpleGraph.Embedding.induce (G := H) S).isContained
  have hmono : IsBigO atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => (extremalNumber n H : ℝ)) := by
    apply isBigO_of_le atTop
    intro n
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (hKH.extremalNumber_le (n := n))
  have hbig : IsBigO atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a) :=
    (hmono.trans heq.isBigO).trans (isBigO_const_mul_self c (fun n : ℕ => (n : ℝ) ^ a) atTop)
  have hlow := Erdos713SixVertexK33Lower.exponent_ge_five_thirds_of_isBigO a hbig
  have ha : 1 < a := by linarith
  have hcore : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n (H.induce S) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a) :=
    (LeafPeeling.two_core_power_iff H S hS ha (ne_of_gt hc)).mp heq
  exact exceptional_three_K33_exponent_eq (H.induce S) left other hbip hhigh hK hc hcore

open scoped Classical in
/-- An irrational-power witness with a `k=3` exceptional 2-core must have
no `K₃,₃` in that core. -/
theorem irrational_exceptional_three_core_K33_free {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Set V) (hS : LeafPeeling.IsTwoCore H S)
    (left other : Set S) (hbip : (H.induce S).IsBipartiteWith left other)
    (hhigh : Nat.card {r : (leftᶜ : Set S) // 3 < (H.induce S).degree r.val} ≤ 3)
    {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n H : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a))
    (hirr : a ∉ Set.range ((↑) : ℚ → ℝ)) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free (H.induce S) := by
  intro hK
  have ha := two_core_exceptional_three_K33_exponent_eq H S hS left other hbip hhigh hK hc heq
  exact hirr ⟨5 / 3, by norm_num [ha]⟩

/-- If `s ≥ k`, the `k` universal right vertices and any `k` left vertices
form a copy of `Kₖ,ₖ` inside the envelope. -/
theorem complete_kk_contained_model (s k t : ℕ) (hsk : k ≤ s) :
    completeBipartiteGraph (Fin k) (Fin k) ⊑ model s k t := by
  classical
  let e : Fin k ↪ Fin s := ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hsk⟩, by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun v : Fin s => v.val) hij⟩
  let f : Fin k ⊕ Fin k → Fin s ⊕ (Fin k ⊕ (KSubsets s k × Fin t)) :=
    Sum.map e Sum.inl
  have hinj : Function.Injective f := Sum.map_injective.mpr ⟨e.injective, Sum.inl_injective⟩
  let hom : completeBipartiteGraph (Fin k) (Fin k) →g model s k t := {
    toFun := f
    map_rel' := by
      intro x y hxy
      rcases x with i | j <;> rcases y with i' | j'
      · simp [completeBipartiteGraph] at hxy
      · exact model_adj_universal s k t (e i) j'
      · exact (model_adj_universal s k t (e i') j).symm
      · simp [completeBipartiteGraph] at hxy
  }
  exact ⟨⟨hom, hinj⟩⟩

/-- The natural left/right partition of the envelope. -/
theorem model_isBipartiteWith (s k t : ℕ) :
    (model s k t).IsBipartiteWith
      (Set.range (Sum.inl : Fin s → Fin s ⊕ (Fin k ⊕ (KSubsets s k × Fin t))))
      (Set.range (Sum.inr : (Fin k ⊕ (KSubsets s k × Fin t)) →
        Fin s ⊕ (Fin k ⊕ (KSubsets s k × Fin t)))) := by
  constructor
  · apply Set.disjoint_left.mpr
    intro v hvL hvR
    rcases hvL with ⟨i, rfl⟩
    rcases hvR with ⟨j, hj⟩
    cases hj
  · intro p q hpq
    cases p <;> cases q <;> simp_all [model]

/-- Every two-exception envelope on at least two left vertices has any
positive sharp power exponent equal to `3/2`. -/
theorem model_two_exponent_eq (s t : ℕ) (hs : 2 ≤ s) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n (model s 2 t) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = (3 : ℝ) / 2 := by
  have hbig := extremal_subgraph_isBigO (model s 2 t) s 2 t (by omega)
    (SimpleGraph.IsContained.refl _)
  have hupper := equivalent_exponent_le_of_isBigO (model s 2 t) hc heq hbig
  have hc4 : cycleGraph 4 ⊑ model s 2 t :=
    Erdos713C4Upper.K22_iso_cycle4.symm.isContained.trans (complete_kk_contained_model s 2 t hs)
  have hlower := Erdos713TropicalSpecialCases.exponent_ge_three_halves_of_contains_cycle4
    (model s 2 t) hc4 heq
  norm_num at hupper
  exact le_antisymm hupper hlower

/-- Every three-exception envelope on at least three left vertices has any
positive sharp power exponent equal to `5/3`. -/
theorem model_three_exponent_eq (s t : ℕ) (hs : 3 ≤ s) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n (model s 3 t) : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a)) : a = (5 : ℝ) / 3 := by
  have hbig := extremal_subgraph_isBigO (model s 3 t) s 3 t (by omega)
    (SimpleGraph.IsContained.refl _)
  have hupper := equivalent_exponent_le_of_isBigO (model s 3 t) hc heq hbig
  have hK := complete_kk_contained_model s 3 t hs
  have hmono : IsBigO atTop
      (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
      (fun n : ℕ => (extremalNumber n (model s 3 t) : ℝ)) := by
    apply isBigO_of_le atTop
    intro n
    simp only [Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast (hK.extremalNumber_le (n := n))
  have hlower := Erdos713SixVertexK33Lower.exponent_ge_five_thirds_of_isBigO a
    ((hmono.trans heq.isBigO).trans (isBigO_const_mul_self c (fun n : ℕ => (n : ℝ) ^ a) atTop))
  norm_num at hupper
  exact le_antisymm hupper hlower

end Erdos713Exceptional

/-! The principal declarations rely only on Lean's standard axioms. -/
#print axioms Erdos713Exceptional.model_contained_of_heavy_configuration
#print axioms Erdos713Exceptional.contained_model_of_exceptional_degree
#print axioms Erdos713Exceptional.common_card_le_light
#print axioms Erdos713Exceptional.sum_choose_degree_le
#print axioms Erdos713Exceptional.model_free_edge_pow_le
#print axioms Erdos713Exceptional.extremal_bipartition_isBigO
#print axioms Erdos713Exceptional.extremal_exception_budget_isBigO
#print axioms Erdos713Exceptional.exceptional_one_isTheta
#print axioms Erdos713Exceptional.exceptional_two_C4_isTheta
#print axioms Erdos713Exceptional.exceptional_three_K33_isTheta
#print axioms Erdos713Exceptional.exceptional_two_C4_rationality
#print axioms Erdos713Exceptional.exceptional_three_K33_rationality
#print axioms Erdos713Exceptional.two_core_exceptional_isBigO
#print axioms Erdos713Exceptional.two_core_exceptional_one_isTheta
#print axioms Erdos713Exceptional.two_core_exceptional_two_C4_isTheta
#print axioms Erdos713Exceptional.two_core_exceptional_three_K33_isTheta
#print axioms Erdos713Exceptional.two_core_exceptional_exponent_le
#print axioms Erdos713Exceptional.irrational_exceptional_two_core_C4_free
#print axioms Erdos713Exceptional.irrational_exceptional_three_core_K33_free
