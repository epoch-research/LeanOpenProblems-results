import Submission.PerfectBoundary

/-!
# The small-cover case of the Erdős matching bound

An `r`-uniform family on `Fin n` with no `k` disjoint edges, covered by exactly
`k` vertices, has at most `n.choose r - (n - k + 1).choose r` edges when
`r, k > 0` and `r * k ≤ n`. The main theorem is `SmallCover.ncard_le_of_cover`.

We first prove the result on `Fin k ⊕ Fin m`. The exact-one-cover-vertex
slice is `Fin k × Set.powersetCard (Fin m) (r - 1)`. Independent permutations
of the two parts act transitively on this slice. Averaging a tuple of `k`
disjoint edges shows that at least `m.choose (r - 1)` slice edges are absent.
Subtracting these from the full `k`-vertex cover family, and using Pascal's
identity, gives the `(k - 1)`-vertex-cover bound. An equivalence carrying the
left summand to an arbitrary cover gives the result on `Fin n`.

The cover hypothesis is essential to the scope of this result. This file
neither asserts full EMC nor imports `Submission.Spec`.
-/

namespace ErdosMatching.SmallCover
open scoped BigOperators

/-- Parameters for an edge meeting the distinguished cover exactly once. -/
abbrev Slice (k m t : ℕ) := Fin k × Set.powersetCard (Fin m) t
/-- Independent permutations of the cover and its complement. -/
abbrev SliceGroup (k m : ℕ) := Equiv.Perm (Fin k) × Equiv.Perm (Fin m)

local instance sliceAction {k m t : ℕ} : MulAction (SliceGroup k m) (Slice k m t) where
  smul g x := (g.1 x.1, g.2 • x.2)
  one_smul x := by apply Prod.ext; rfl; exact one_smul _ x.2
  mul_smul g h x := by apply Prod.ext; rfl; exact mul_smul g.2 h.2 x.2

local instance sliceTransitive {k m t : ℕ} :
    MulAction.IsPretransitive (SliceGroup k m) (Slice k m t) where
  exists_smul_eq x y := by
    let : MulAction.IsPretransitive (Equiv.Perm (Fin m))
        (Set.powersetCard (Fin m) t) := Set.powersetCard.isPretransitive
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin k)) x.1 y.1
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin m)) x.2 y.2
    exact ⟨(g, h), Prod.ext hg hh⟩

/-- The edge with one cover vertex and a tail outside the cover. -/
def edge {k m t : ℕ} (x : Slice k m t) : Set (Fin k ⊕ Fin m) :=
  insert (Sum.inl x.1) (Sum.inr '' (x.2 : Set (Fin m)))

@[simp] lemma inl_mem_edge {k m t : ℕ} (x : Slice k m t) (i : Fin k) :
    Sum.inl i ∈ edge x ↔ i = x.1 := by simp [edge]

@[simp] lemma inr_mem_edge {k m t : ℕ} (x : Slice k m t) (i : Fin m) :
    Sum.inr i ∈ edge x ↔ i ∈ (x.2 : Set (Fin m)) := by simp [edge]

lemma edge_injective {k m t : ℕ} : Function.Injective (@edge k m t) := by
  intro x y h
  apply Prod.ext
  · have : Sum.inl x.1 ∈ edge y := by rw [← h]; simp
    exact (inl_mem_edge y x.1).mp this
  · apply Subtype.ext
    apply Finset.coe_injective
    ext i
    simpa using Set.ext_iff.mp h (Sum.inr i)

lemma edge_ncard {k m t : ℕ} (x : Slice k m t) : (edge x).ncard = t + 1 := by
  rw [edge, Set.ncard_insert_of_notMem (by simp),
    Set.ncard_image_of_injective _ Sum.inr_injective, Set.powersetCard.ncard_eq]

lemma edge_disjoint {k m t : ℕ} {x y : Slice k m t} (h : x.1 ≠ y.1)
    (hd : Disjoint (x.2 : Set (Fin m)) (y.2 : Set (Fin m))) :
    Disjoint (edge x) (edge y) := by
  apply Set.disjoint_left.mpr
  intro z hx hy
  cases z with
  | inl i => exact h ((inl_mem_edge x i).mp hx |>.symm.trans ((inl_mem_edge y i).mp hy))
  | inr i => exact Set.disjoint_left.mp hd ((inr_mem_edge x i).mp hx) ((inr_mem_edge y i).mp hy)

/-- Disjoint tails supplied by the grid, embedded into the outside vertices. -/
def tuple {k m t : ℕ} (hm : t * k ≤ m) (i : Fin k) : Slice k m t :=
  (i, Set.powersetCard.map t ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
    (PerfectBoundary.column (r := t) i))

lemma tail_smul_coe {m t : ℕ} (g : Equiv.Perm (Fin m))
    (x : Set.powersetCard (Fin m) t) :
    ((g • x : Set.powersetCard (Fin m) t) : Set (Fin m)) = g '' (x : Set (Fin m)) := by
  change (((g • x : Set.powersetCard (Fin m) t) : Finset (Fin m)) : Set (Fin m)) = _
  rw [Set.powersetCard.coe_smul, Finset.smul_finset_def, Finset.coe_image]
  rfl

lemma translated_disjoint {k m t : ℕ} (hm : t * k ≤ m) (g : SliceGroup k m)
    {i j : Fin k} (hij : i ≠ j) :
    Disjoint (edge (g • tuple hm i)) (edge (g • tuple hm j)) := by
  apply edge_disjoint
  · exact fun h => hij (g.1.injective h)
  · change Disjoint ((g.2 • (tuple hm i).2 : Set.powersetCard (Fin m) t) : Set (Fin m))
      ((g.2 • (tuple hm j).2 : Set.powersetCard (Fin m) t) : Set (Fin m))
    rw [tail_smul_coe, tail_smul_coe, Set.disjoint_image_iff g.2.injective]
    dsimp only [tuple]
    rw [Set.powersetCard.coe_map, Set.powersetCard.coe_map]
    exact (Set.disjoint_image_iff (Fin.castLE_injective hm)).mpr
      (PerfectBoundary.column_disjoint hij)

lemma translated_not_all {k m t : ℕ} {F : Set (Set (Fin k ⊕ Fin m))}
    (hM : MatchingFree F k) (hm : t * k ≤ m) (g : SliceGroup k m) :
    ¬ ∀ i : Fin k, edge (g • tuple hm i) ∈ F := by
  intro h
  let f : Fin k → Set (Fin k ⊕ Fin m) := fun i => edge (g • tuple hm i)
  have hf : Function.Injective f := by
    intro i j hij
    exact g.1.injective (congrArg Prod.fst (edge_injective hij))
  apply hM
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · rintro e ⟨i, rfl⟩; exact h i
  · rw [Set.ncard_range_of_injective hf, Nat.card_fin]
  · apply Set.pairwiseDisjoint_range_iff.mpr
    intro i j hij
    exact translated_disjoint hm g (fun heq => hij (congrArg f heq))

/-- Averaging the singleton-cover slice. -/
theorem slice_sum_le {k m t : ℕ} {F : Set (Set (Fin k ⊕ Fin m))}
    [DecidablePred (· ∈ F)] (hM : MatchingFree F k) (hk : 0 < k) (hm : t * k ≤ m) :
    (∑ x : Slice k m t, if edge x ∈ F then 1 else 0) ≤ (k - 1) * m.choose t := by
  classical
  let : Nonempty (Slice k m t) := ⟨tuple hm ⟨0, hk⟩⟩
  let w : Slice k m t → ℕ := fun x => if edge x ∈ F then 1 else 0
  have hrow (g : SliceGroup k m) : (∑ i : Fin k, w (g • tuple hm i)) ≤ k - 1 := by
    obtain ⟨i, hi⟩ := not_forall.mp (translated_not_all hM hm g)
    have hlt : (∑ j : Fin k, w (g • tuple hm j)) < ∑ _j : Fin k, (1 : ℕ) := by
      apply Finset.sum_lt_sum
      · intro j _; dsimp only [w]; split_ifs <;> omega
      · exact ⟨i, Finset.mem_univ i, by simp [w, hi]⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at hlt
    omega
  have havg := PerfectBoundary.transitive_sum_le (tuple hm) w hrow
  have hc : Fintype.card (Slice k m t) = k * m.choose t := by
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Set.powersetCard.card, Nat.card_fin]
  rw [Fintype.card_fin, hc] at havg
  apply (Nat.mul_le_mul_left_iff hk).mp
  simpa only [Nat.mul_left_comm] using havg

/-- The distinguished cover in the canonical sum model. -/
def cover (k m : ℕ) : Set (Fin k ⊕ Fin m) := Set.range Sum.inl

@[simp] lemma cover_ncard (k m : ℕ) : (cover k m).ncard = k := by
  rw [cover, Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin]

/-- A matching-free family covered by the `k` left vertices satisfies the
`(k - 1)`-vertex-cover bound. No restriction on the tail size is needed. -/
theorem canonical_succ {k m t : ℕ} {F : Set (Set (Fin k ⊕ Fin m))}
    (hU : Uniform F (t + 1)) (hM : MatchingFree F k)
    (hk : 0 < k) (hm : t * k ≤ m)
    (hcover : ∀ e ∈ F, (e ∩ cover k m).Nonempty) :
    F.ncard ≤ (k + m).choose (t + 1) - (m + 1).choose (t + 1) := by
  classical
  let A : Finset (Slice k m t) := Finset.univ.filter (fun x => edge x ∉ F)
  have hc : Fintype.card (Slice k m t) = k * m.choose t := by
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Set.powersetCard.card, Nat.card_fin]
  have hsum := slice_sum_le hM hk hm
  have hpartition :
      (∑ x : Slice k m t, if edge x ∈ F then 1 else 0) + A.card = k * m.choose t := by
    rw [← Finset.card_filter]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x : Slice k m t => edge x ∈ F)).trans (by simpa using hc)
  have hmissing : m.choose t ≤ A.card := by
    have heq : k * m.choose t = (k - 1) * m.choose t + m.choose t := by
      calc
        _ = ((k - 1) + 1) * m.choose t := by rw [Nat.sub_add_cancel hk]
        _ = _ := by ring
    omega
  let C := Constructions.meetingFamily (cover k m) (t + 1)
  have hFC : F ⊆ C := fun e he => ⟨hU e he, hcover e he⟩
  have hAC : edge '' (A : Set (Slice k m t)) ⊆ C \ F := by
    rintro e ⟨x, hx, rfl⟩
    refine ⟨⟨edge_ncard x, ?_⟩, (Finset.mem_filter.mp hx).2⟩
    exact ⟨Sum.inl x.1, by simp, ⟨x.1, rfl⟩⟩
  have hbound : m.choose t ≤ (C \ F).ncard := by
    calc
      m.choose t ≤ A.card := hmissing
      _ = (edge '' (A : Set (Slice k m t))).ncard := by
        rw [Set.ncard_image_of_injective _ edge_injective, Set.ncard_coe_finset]
      _ ≤ (C \ F).ncard := Set.ncard_le_ncard hAC
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hFC
  have hC : C.ncard = (k + m).choose (t + 1) - m.choose (t + 1) := by
    dsimp only [C]
    rw [Constructions.meetingFamily_ncard, cover_ncard,
      Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Nat.add_sub_cancel_left]
  have hmono : m.choose (t + 1) ≤ (k + m).choose (t + 1) :=
    Nat.choose_le_choose (t + 1) (by omega)
  have hpascal := Nat.choose_succ_succ' m t
  omega

/-- Canonical small-cover EMC bound, with uniformity `r` and the usual
outside-vertex threshold `k * (r - 1) ≤ m`. -/
theorem canonical {r k m : ℕ} {F : Set (Set (Fin k ⊕ Fin m))}
    (hU : Uniform F r) (hM : MatchingFree F k)
    (hr : 0 < r) (hk : 0 < k) (hm : k * (r - 1) ≤ m)
    (hcover : ∀ e ∈ F, (e ∩ cover k m).Nonempty) :
    F.ncard ≤ (k + m).choose r - (m + 1).choose r := by
  have hr' : r - 1 + 1 = r := Nat.sub_add_cancel hr
  have hU' : Uniform F (r - 1 + 1) := by rwa [hr']
  simpa only [hr'] using canonical_succ hU' hM hk (by simpa [Nat.mul_comm] using hm) hcover

/-- Small-cover EMC on `Fin n`: a matching-free uniform family with a
`k`-vertex cover has at most the number of edges meeting `k - 1` vertices. -/
theorem ncard_le_of_cover {n r k : ℕ} {F : Set (Set (Fin n))} {P : Set (Fin n)}
    (hU : Uniform F r) (hM : MatchingFree F k)
    (hr : 0 < r) (hk : 0 < k) (hn : r * k ≤ n) (hP : P.ncard = k)
    (hcover : ∀ e ∈ F, (e ∩ P).Nonempty) :
    F.ncard ≤ n.choose r - (n - k + 1).choose r := by
  classical
  have hkn : k ≤ n := by simpa [hP] using Set.ncard_le_card P
  have hm : k * (r - 1) ≤ n - k := by
    have heq : k * (r - 1) + k = r * k := by
      calc
        _ = k * ((r - 1) + 1) := by ring
        _ = r * k := by rw [Nat.sub_add_cancel hr, Nat.mul_comm]
    omega
  let a : Fin k ≃ P := (Fintype.equivFinOfCardEq (show Fintype.card P = k by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hP])).symm
  let b : Fin (n - k) ≃ (Pᶜ : Set (Fin n)) :=
    (Fintype.equivFinOfCardEq (show Fintype.card (Pᶜ : Set (Fin n)) = n - k by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_compl, hP,
        Nat.card_fin])).symm
  let e : (Fin k ⊕ Fin (n - k)) ≃ Fin n :=
    (Equiv.sumCongr a b).trans (Equiv.Set.sumCompl P)
  let F' : Set (Set (Fin k ⊕ Fin (n - k))) := (Set.image e) ⁻¹' F
  have hU' : Uniform F' r := by
    intro s hs
    have h := hU (e '' s) hs
    rwa [Set.ncard_image_of_injective _ e.injective] at h
  have hM' : MatchingFree F' k := by
    rintro ⟨M, hMF, hMk, hD⟩
    apply hM
    refine ⟨Set.image e '' M, ?_, ?_, ?_⟩
    · rintro s ⟨s, hs, rfl⟩; exact hMF hs
    · rw [Set.ncard_image_of_injective _ e.injective.image_injective, hMk]
    · rintro s ⟨u, hu, rfl⟩ t ⟨v, hv, rfl⟩ hne
      exact (Set.disjoint_image_iff e.injective).mpr
        (hD hu hv (fun heq => hne (congrArg (Set.image e) heq)))
  have hcover' : ∀ s ∈ F', (s ∩ cover k (n - k)).Nonempty := by
    intro s hs
    obtain ⟨x, ⟨y, hy, hyx⟩, hxP⟩ := hcover (e '' s) hs
    refine ⟨y, hy, ?_⟩
    cases y with
    | inl i => exact ⟨i, rfl⟩
    | inr j =>
      have hj : e (Sum.inr j) ∉ P := (b j).property
      exact False.elim (hj (hyx ▸ hxP))
  have hcard : F'.ncard = F.ncard := by
    apply Set.ncard_preimage_of_injective_subset_range e.injective.image_injective
    rw [e.surjective.image_surjective.range_eq]
    exact Set.subset_univ _
  have h := canonical hU' hM' hr hk hm hcover'
  rwa [hcard, Nat.add_sub_of_le hkn] at h

/-- Any strict violation of the conjectured bound in the nontrivial ambient
range has no cover consisting of exactly `k` vertices. This is a restriction
on possible counterexamples, not an existence assertion. -/
theorem no_cover_of_exceeds_conjectured_bound {n r k : ℕ}
    {F : Set (Set (Fin n))} (hU : Uniform F r) (hM : MatchingFree F k)
    (hr : 0 < r) (hk : 0 < k) (hn : r * k ≤ n)
    (hbad : max ((r * k - 1).choose r)
      (n.choose r - (n - k + 1).choose r) < F.ncard) :
    ¬ ∃ P : Set (Fin n), P.ncard = k ∧ ∀ e ∈ F, (e ∩ P).Nonempty := by
  rintro ⟨P, hP, hcover⟩
  have h := ncard_le_of_cover hU hM hr hk hn hP hcover
  exact (not_lt_of_ge (h.trans (le_max_right _ _))) hbad

end ErdosMatching.SmallCover
