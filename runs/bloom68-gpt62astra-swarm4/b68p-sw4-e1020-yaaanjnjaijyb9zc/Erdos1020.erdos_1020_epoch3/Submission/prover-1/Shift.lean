import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Basic

/-!
# Shifting and splitting a uniform family with bounded matching number

`Erdos1020.Shift.exists_decomposition` is the family form of the recurrence
`f (n + 1) r k ≤ f n r k + f n (r - 1) k`, for `0 < r` and `r * k ≤ n + 1`.
It does not import the file defining `f`.

The matching predicate is the one in the definition of `Erdos1020.f`: the edges of a
matching form a *set*, so even an empty edge can occur at most once.
-/

namespace Erdos1020.Shift

open Set

variable {α β : Type*}

/-- Every edge has cardinality `r`. -/
abbrev Uniform (E : Set (Set α)) (r : ℕ) : Prop := ∀ e ∈ E, e.ncard = r

/-- `E` contains `k` distinct, pairwise disjoint edges. -/
abbrev HasMatching (E : Set (Set α)) (k : ℕ) : Prop :=
  ∃ M ⊆ E, M.ncard = k ∧ M.PairwiseDisjoint id

private lemma matching_image {M : Set (Set α)} {E : Set (Set β)} {f : α → β} {k : ℕ}
    (hf : Function.Injective f) (hc : M.ncard = k) (hd : M.PairwiseDisjoint id)
    (hE : ∀ e ∈ M, f '' e ∈ E) : HasMatching E k := by
  refine ⟨image f '' M, image_subset_iff.mpr hE,
    (ncard_image_of_injective M hf.image_injective).trans hc, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  exact disjoint_image_of_injective hf (hd ha hb (fun h ↦ hne (congrArg (image f) h)))

section Compression

/-- Shift edges from `y` toward `x`, keeping the old edge if its target already exists. -/
noncomputable def shift [Finite α] (x y : α) (E : Set (Set α)) : Set (Set α) := by
  classical
  exact ↑(UV.compression ({x} : Set α) {y} E.toFinite.toFinset)

open Classical in
private lemma compress_one (x y : α) (e : Set α) :
    UV.compress {x} {y} e = if x ∉ e ∧ y ∈ e then insert x e \ {y} else e := by
  unfold UV.compress
  change (if Disjoint {x} e ∧ {y} ⊆ e then (e ∪ {x}) \ {y} else e) = _
  simp only [disjoint_singleton_left, singleton_subset_iff, union_singleton]

open Classical in
private lemma compress_eq_swap_of_notMem {x y : α} {e : Set α} (hx : x ∉ e) :
    UV.compress {x} {y} e = Equiv.swap x y '' e := by
  by_cases hy : y ∈ e
  · rw [Equiv.swap_comm x y, Equiv.image_swap_of_mem_of_notMem hy hx]
    simp [compress_one, hx, hy]
  · have heq : EqOn (Equiv.swap x y) id e := fun _ hz ↦
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hz hx) (ne_of_mem_of_not_mem hz hy)
    simp [compress_one, hy, heq.image_eq_self]

variable [Finite α]

open Classical in
private lemma mem_shift {x y : α} {E : Set (Set α)} {e : Set α} :
    e ∈ shift x y E ↔ (e ∈ E ∧ UV.compress {x} {y} e ∈ E) ∨
      (e ∉ E ∧ ∃ b ∈ E, UV.compress {x} {y} b = e) := by
  simp only [shift, Finset.mem_coe, UV.mem_compression, Finite.mem_toFinset]

@[simp] lemma ncard_shift (x y : α) (E : Set (Set α)) : (shift x y E).ncard = E.ncard := by
  classical
  rw [shift, ncard_coe_finset, UV.card_compression, ← ncard_eq_toFinset_card]

lemma uniform_shift {E : Set (Set α)} {r : ℕ} (hu : Uniform E r) (x y : α) :
    Uniform (shift x y E) r := by
  classical
  intro e he
  rcases mem_shift.mp he with ⟨he, -⟩ | ⟨-, b, hb, rfl⟩
  · exact hu e he
  · by_cases hx : x ∈ b
    · simpa [compress_one, hx] using hu b hb
    · rw [compress_eq_swap_of_notMem hx, ncard_image_of_injective _ (Equiv.swap x y).injective]
      exact hu b hb

open Classical in
/-- A genuinely new edge contains `x`, misses `y`, and is the transposition of an old edge. -/
private lemma new_edge {x y : α} {E : Set (Set α)} {e : Set α} (he : e ∈ shift x y E)
    (hn : e ∉ E) : x ∈ e ∧ y ∉ e ∧ Equiv.swap x y '' e ∈ E := by
  change e ∈ UV.compression ({x} : Set α) {y} E.toFinite.toFinset at he
  have hn' : e ∉ E.toFinite.toFinset := fun h ↦ hn (E.toFinite.mem_toFinset.mp h)
  have hx := singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem he hn')
  have hy := disjoint_singleton_left.mp (UV.disjoint_of_mem_compression_of_notMem he hn')
  refine ⟨hx, hy, ?_⟩
  rw [Equiv.image_swap_of_mem_of_notMem hx hy]
  simpa only [Set.sup_eq_union, union_singleton, Finite.mem_toFinset] using
    UV.sup_sdiff_mem_of_mem_compression_of_notMem he hn'

/-- Singleton UV-compression cannot create a matching of any given cardinality. -/
lemma hasMatching_of_shift {x y : α} {E : Set (Set α)} {k : ℕ} :
    HasMatching (shift x y E) k → HasMatching E k := by
  classical
  rintro ⟨M, hM, hc, hd⟩
  by_cases hME : M ⊆ E
  · exact ⟨M, hME, hc, hd⟩
  obtain ⟨a, ha, hnew⟩ := Set.not_subset.mp hME
  obtain ⟨hxa, -, hsa⟩ := new_edge (hM ha) hnew
  -- Transpose the *whole* matching. Only `a` contains `x`; an edge of the matching
  -- containing `y` survived the shift precisely because its target was already present.
  apply matching_image (Equiv.swap x y).injective hc hd
  intro b hb
  by_cases hab : a = b
  · rwa [← hab]
  have hxb : x ∉ b := disjoint_left.mp (hd ha hb hab) hxa
  rw [← compress_eq_swap_of_notMem hxb]
  rcases mem_shift.mp (hM hb) with h | h
  · exact h.2
  · exact (hxb (new_edge (hM hb) h.1).1).elim

/-- There is an equally large admissible family fixed by *all* singleton shifts away from
`y` simultaneously. Minimize the number of edges containing `y` among admissible families. -/
theorem exists_shifted (y : α) {E : Set (Set α)} {r k : ℕ} (hu : Uniform E r)
    (hm : ¬ HasMatching E k) :
    ∃ F : Set (Set α), F.ncard = E.ncard ∧ Uniform F r ∧ ¬ HasMatching F k ∧
      ∀ x, shift x y F = F := by
  let C := {F : Set (Set α) | F.ncard = E.ncard ∧ Uniform F r ∧ ¬ HasMatching F k}
  let star (F : Set (Set α)) := {e ∈ F | y ∈ e}
  obtain ⟨F, hF, hmin⟩ := Set.exists_min_image C (fun F ↦ (star F).ncard) C.toFinite
    ⟨E, rfl, hu, hm⟩
  refine ⟨F, hF.1, hF.2.1, hF.2.2, fun x ↦ ?_⟩
  have hxC : shift x y F ∈ C := ⟨(ncard_shift ..).trans hF.1, uniform_shift hF.2.1 x y,
    fun h ↦ hF.2.2 (hasMatching_of_shift h)⟩
  have hsub : star (shift x y F) ⊆ star F := by
    rintro e ⟨he, hy⟩
    refine ⟨?_, hy⟩
    by_contra hn
    exact (new_edge he hn).2.1 hy
  have heq : star (shift x y F) = star F := eq_of_subset_of_ncard_le hsub (hmin _ hxC)
  refine (eq_of_subset_of_ncard_le (s := F) (t := shift x y F) ?_ (ncard_shift ..).le).symm
  intro e he
  by_cases hy : y ∈ e
  · exact (show e ∈ star (shift x y F) from heq.ge ⟨he, hy⟩).1
  · exact mem_shift.mpr (.inl ⟨he, by simpa [compress_one, hy] using he⟩)

/-- In a fixed family the distinguished vertex can be replaced by any unused vertex. -/
lemma insert_mem_of_shift_eq {x y : α} {F : Set (Set α)} {s : Set α} (h : shift x y F = F)
    (hy : y ∉ s) (hx : x ∉ s) (he : insert y s ∈ F) : insert x s ∈ F := by
  classical
  by_cases hxy : x = y
  · rwa [hxy]
  have hcomp : UV.compress {x} {y} (insert y s) ∈ shift x y F :=
    UV.compress_mem_compression (F.toFinite.mem_toFinset.mpr he)
  have hx' : x ∉ insert y s := by simp [hxy, hx]
  rwa [h, compress_one, if_pos ⟨hx', mem_insert _ _⟩, ← insert_sdiff_singleton_comm hxy,
    insert_sdiff_of_mem _ (mem_singleton y), sdiff_singleton_eq_self hy] at hcomp

end Compression

section Split

variable {n : ℕ}

private abbrev up : Set (Fin n) → Set (Fin (n + 1)) := image Fin.castSucc

private abbrev withLast (s : Set (Fin n)) := insert (Fin.last n) (up s)

private lemma last_notMem_up (s : Set (Fin n)) : Fin.last n ∉ up s :=
  fun ⟨i, _, hi⟩ ↦ i.castSucc_ne_last hi

/-- Edges avoiding the last vertex, regarded as sets on `Fin n`. -/
def deletion (F : Set (Set (Fin (n + 1)))) : Set (Set (Fin n)) := up ⁻¹' F

/-- Edges containing the last vertex, with that vertex removed. -/
def link (F : Set (Set (Fin (n + 1)))) : Set (Set (Fin n)) := withLast ⁻¹' F

lemma ncard_deletion_add_ncard_link (F : Set (Set (Fin (n + 1)))) :
    (deletion F).ncard + (link F).ncard = F.ncard := by
  have hdis : Disjoint (up '' deletion F) (withLast '' link F) := by
    apply disjoint_left.mpr
    rintro _ ⟨s, _, rfl⟩ ⟨t, _, ht⟩
    apply last_notMem_up s
    rw [← ht]
    exact mem_insert _ _
  have hpart : up '' deletion F ∪ withLast '' link F = F := by
    refine subset_antisymm (union_subset (image_preimage_subset ..) (image_preimage_subset ..)) ?_
    have repr (e : Set (Fin (n + 1))) (hy : Fin.last n ∉ e) : ∃ s, up s = e :=
      ⟨Fin.castSucc ⁻¹' e, image_preimage_eq_of_subset fun _ hz ↦
        Fin.eq_castSucc_of_ne_last (ne_of_mem_of_not_mem hz hy)⟩
    intro e he
    by_cases hy : Fin.last n ∈ e
    · obtain ⟨s, hs⟩ := repr (e \ {Fin.last n}) (by simp)
      have h : withLast s = e := by
        rw [withLast, hs, insert_sdiff_singleton, insert_eq_of_mem hy]
      exact Or.inr ⟨s, show withLast s ∈ F from h.symm ▸ he, h⟩
    · obtain ⟨s, rfl⟩ := repr e hy
      exact Or.inl ⟨s, he, rfl⟩
  have hup : Function.Injective (up (n := n)) := (Fin.castSucc_injective n).image_injective
  have hins : Function.Injective (withLast (n := n)) := by
    intro s t h
    exact hup (subset_antisymm ((insert_subset_insert_iff (last_notMem_up s)).mp h.le)
      ((insert_subset_insert_iff (last_notMem_up t)).mp h.ge))
  calc
    (deletion F).ncard + (link F).ncard = (up '' deletion F).ncard +
        (withLast '' link F).ncard := by rw [ncard_image_of_injective _ hup,
          ncard_image_of_injective _ hins]
    _ = _ := (ncard_union_eq hdis).symm.trans (congrArg ncard hpart)

lemma uniform_deletion {F : Set (Set (Fin (n + 1)))} {r : ℕ} (hu : Uniform F r) :
    Uniform (deletion F) r := by
  intro s hs
  exact (ncard_image_of_injective s (Fin.castSucc_injective n)).symm.trans (hu (up s) hs)

lemma uniform_link {F : Set (Set (Fin (n + 1)))} {r : ℕ} (hu : Uniform F r) :
    Uniform (link F) (r - 1) := by
  intro s hs
  have h := hu (withLast s) hs
  rw [withLast, ncard_insert_of_notMem (last_notMem_up s), up,
    ncard_image_of_injective _ (Fin.castSucc_injective n)] at h
  omega

lemma hasMatching_of_deletion {F : Set (Set (Fin (n + 1)))} {k : ℕ} :
    HasMatching (deletion F) k → HasMatching F k := by
  rintro ⟨M, hM, hc, hd⟩
  exact matching_image (Fin.castSucc_injective n) hc hd (fun e he ↦ hM he)

/-- A matching in the link of a shifted family lifts to a matching of the same size if
there is room. Give each link edge a distinct vertex outside their union, allowing the
last vertex itself as one of these choices. -/
lemma hasMatching_of_link {F : Set (Set (Fin (n + 1)))} {r k : ℕ} (hr : 0 < r)
    (hroom : r * k ≤ n + 1) (hu : Uniform F r) (hs : ∀ x, shift x (Fin.last n) F = F) :
    HasMatching (link F) k → HasMatching F k := by
  classical
  rintro ⟨M, hM, hc, hd⟩
  let b (i : M) := up i.val
  let U := ⋃ i, b i
  have hbc (i : M) : (b i).ncard = r - 1 :=
    (ncard_image_of_injective _ (Fin.castSucc_injective n)).trans
      (uniform_link hu i.val (hM i.property))
  have hU : U.ncard ≤ (r - 1) * k := calc
    U.ncard ≤ ∑ i : M, (b i).ncard := ncard_iUnion_le_of_fintype _
    _ = (r - 1) * k := by
      simp only [hbc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, fintypeCard_eq_ncard, hc,
        Nat.cast_id, Nat.mul_comm]
  -- At the boundary there may be only `k - 1` free *earlier* vertices. The complement
  -- in `Fin (n + 1)` also contains the last vertex, giving the full `k`.
  have hfreeCard : k ≤ Uᶜ.ncard := by
    have hsum := U.ncard_add_ncard_compl
    rw [Nat.card_fin] at hsum
    have hmul : r * k = (r - 1) * k + k := by
      conv_lhs => rw [show r = r - 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨v⟩ : Nonempty (M ↪ ↥(Uᶜ)) := Function.Embedding.nonempty_of_card_le (by
    simpa only [fintypeCard_eq_ncard, hc] using hfreeCard)
  let p (i : M) := (v i).val
  have hp : Function.Injective p := Subtype.val_injective.comp v.injective
  have hfree (i j : M) : p i ∉ b j := fun hj ↦ (v i).property (mem_iUnion_of_mem j hj)
  let e (i : M) := insert (p i) (b i)
  have hinj : Function.Injective e := by
    intro i j hij
    have hi : p i ∈ e j := hij ▸ (show p i ∈ e i from mem_insert ..)
    exact hp ((mem_insert_iff.mp hi).resolve_right (hfree i j))
  have hmem (i : M) : e i ∈ F := insert_mem_of_shift_eq (hs _) (last_notMem_up _)
    (hfree i i) (hM i.property)
  refine ⟨range e, range_subset_iff.mpr hmem, (ncard_range_of_injective hinj).trans hc,
    pairwiseDisjoint_range_iff.mpr ?_⟩
  intro i j hij
  have hne : i ≠ j := fun h ↦ hij (congrArg e h)
  have hdis : Disjoint (b i) (b j) := disjoint_image_of_injective (Fin.castSucc_injective n)
    (hd i.property j.property (fun h ↦ hne (Subtype.ext h)))
  change Disjoint (insert (p i) (b i)) (insert (p j) (b j))
  rw [disjoint_insert_left, disjoint_insert_right, mem_insert_iff, not_or]
  exact ⟨⟨hp.ne hne, hfree i j⟩, hfree j i, hdis⟩

/-- Family form of the matching-number deletion/link recurrence. The output families have
exactly the original total cardinality, not merely an upper bound. This includes `r = 1`:
the matching in the link is a set of distinct edges, just as in the original family. -/
theorem exists_decomposition (E : Set (Set (Fin (n + 1)))) {r k : ℕ} (hr : 0 < r)
    (hroom : r * k ≤ n + 1) (hu : Uniform E r) (hm : ¬ HasMatching E k) :
    ∃ A B : Set (Set (Fin n)), Uniform A r ∧ ¬ HasMatching A k ∧
      Uniform B (r - 1) ∧ ¬ HasMatching B k ∧ A.ncard + B.ncard = E.ncard := by
  obtain ⟨F, hc, hF, hFM, hs⟩ := exists_shifted (Fin.last n) hu hm
  exact ⟨deletion F, link F, uniform_deletion hF, fun h ↦ hFM (hasMatching_of_deletion h),
    uniform_link hF, fun h ↦ hFM (hasMatching_of_link hr hroom hF hs h),
    (ncard_deletion_add_ncard_link F).trans hc⟩

end Split

end Erdos1020.Shift
