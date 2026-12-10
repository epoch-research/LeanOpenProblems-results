import Submission.EarDefs

/-! # Conflict-free batches of bounded size

`EG.EarColor.partition` is the partition theorem for arbitrary finite supports.
The proof colors greedily, avoiding both the colors of conflicting old items
and colors already at capacity. In particular an empty support is allowed.
`EG.EarColor.partition_segments` specializes the bound to `2 * D + M` closed
conflicts for short segments, by taking the union of their vertex fibers.
-/

namespace EG.EarColor

variable {α V : Type*} [DecidableEq V]

/-- Closed conflict neighborhood, counting the item itself iff its support
is nonempty and the item is in `I`. -/
def conflicts (I : Finset α) (U : α → Finset V) (i : α) : Finset α :=
  I.filter fun j => ¬Disjoint (U i) (U j)

@[simp] theorem mem_conflicts {I : Finset α} {U : α → Finset V} {i j : α} :
    j ∈ conflicts I U i ↔ j ∈ I ∧ ¬Disjoint (U i) (U j) := Finset.mem_filter

/-- Each batch is within capacity and has pairwise disjoint supports. As `P`
is a `Finpartition`, the batches are nonempty and partition `I` exactly. -/
def Batched [DecidableEq α] {I : Finset α} (P : Finpartition I) (U : α → Finset V) (R : ℕ) : Prop :=
  ∀ b ∈ P.parts, b.card ≤ R ∧ (b : Set α).Pairwise (fun i j => Disjoint (U i) (U j))

private theorem fresh_conflicts_lt [DecidableEq α] {I T : Finset α} {U : α → Finset V} {i : α} {F : ℕ}
    (hF : 0 < F) (hiI : i ∈ I) (hiT : i ∉ T) (hTI : T ⊆ I)
    (h : (conflicts I U i).card ≤ F) : (conflicts T U i).card < F := by
  by_cases hu : U i = ∅
  · simpa [conflicts, hu] using hF
  · have hself : i ∈ conflicts I U i :=
      mem_conflicts.mpr ⟨hiI, fun hd => hu ((Finset.disjoint_self_iff_empty _).mp hd)⟩
    have hsub : conflicts T U i ⊆ (conflicts I U i).erase i := by
      intro j hj
      obtain ⟨hjT, hc⟩ := mem_conflicts.mp hj
      exact Finset.mem_erase.mpr
        ⟨fun e => hiT (e ▸ hjT), mem_conflicts.mpr ⟨hTI hjT, hc⟩⟩
    exact (Finset.card_le_card hsub).trans_lt ((Finset.card_erase_lt_of_mem hself).trans_le h)

/-- The full colors alone can account for at most `T.card / R` colors. -/
private theorem card_full_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : Finset α) (c : α → κ) {R : ℕ} (hR : 0 < R) :
    (Finset.univ.filter fun k => R ≤ (T.filter fun i => c i = k).card).card ≤ T.card / R := by
  let full := Finset.univ.filter fun k => R ≤ (T.filter fun i => c i = k).card
  apply (Nat.le_div_iff_mul_le hR).mpr
  calc
    full.card * R = ∑ _k ∈ full, R := by simp
    _ ≤ ∑ k ∈ full, (T.filter fun i => c i = k).card :=
      Finset.sum_le_sum fun _ hk => (Finset.mem_filter.mp hk).2
    _ ≤ T.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      exact Finset.card_filter_le ..

variable [DecidableEq α]

/-- A coloring with bounded color-class sizes, using closed conflict degrees.
No finiteness or nonemptiness assumption on the ambient types is needed. -/
theorem coloring (I : Finset α) (U : α → Finset V) {F R : ℕ}
    (hF : 0 < F) (hR : 0 < R) (h : ∀ i ∈ I, (conflicts I U i).card ≤ F) :
    ∃ c : α → Fin (F + I.card / R),
      (∀ k, (I.filter fun i => c i = k).card ≤ R) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i = c j → Disjoint (U i) (U j) := by
  let K := F + I.card / R
  have go (T : Finset α) (hTI : T ⊆ I) : ∃ c : α → Fin K,
      (∀ k, (T.filter fun i => c i = k).card ≤ R) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → c i = c j → Disjoint (U i) (U j) := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, Nat.add_pos_left hF _⟩, by simp, by simp⟩
    | @insert i T hiT ih =>
      obtain ⟨hiI, hTI'⟩ := Finset.insert_subset_iff.mp hTI
      obtain ⟨c, hcap, hdisj⟩ := ih hTI'
      let forbidden := (conflicts T U i).image c
      let full := Finset.univ.filter fun k => R ≤ (T.filter fun j => c j = k).card
      have hforb : forbidden.card < F := Finset.card_image_le.trans_lt
        (fresh_conflicts_lt hF hiI hiT hTI' (h i hiI))
      have hfull : full.card ≤ I.card / R :=
        (card_full_le T c hR).trans (Nat.div_le_div_right (Finset.card_le_card hTI'))
      have hroom : (forbidden ∪ full).card < (Finset.univ : Finset (Fin K)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Finset.card_union_le ..).trans_lt (Nat.add_lt_add_of_lt_of_le hforb hfull)
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hroom
      have hkR : (T.filter fun j => c j = k).card < R := by
        apply lt_of_not_ge
        intro hn
        exact hk (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
      have safe (j : α) (hj : j ∈ T) (hc : c j = k) : Disjoint (U i) (U j) := by
        by_contra hbad
        exact hk (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨j, mem_conflicts.mpr ⟨hj, hbad⟩, hc⟩))
      let c' (j : α) := if j = i then k else c j
      have hci : c' i = k := if_pos rfl
      have hcsame {j : α} (hj : j ∈ T) : c' j = c j := if_neg (fun e : j = i => hiT (e ▸ hj))
      refine ⟨c', ?_, ?_⟩
      · intro l
        have hfil : T.filter (fun j => c' j = l) = T.filter (fun j => c j = l) :=
          Finset.filter_congr fun j hj => by rw [hcsame hj]
        rw [Finset.filter_insert, hci, hfil]
        split_ifs with heq
        · subst l
          rw [Finset.card_insert_of_notMem (fun hj => hiT (Finset.mem_filter.mp hj).1)]
          omega
        · exact hcap _
      · intro a ha b hb hab e
        rcases Finset.mem_insert.mp ha with hai | haT
        · subst a
          have hbT := Finset.mem_of_mem_insert_of_ne hb hab.symm
          exact safe _ hbT (by rw [← hcsame hbT, ← e, hci])
        · rcases Finset.mem_insert.mp hb with hbi | hbT
          · subst b
            exact (safe _ haT (by rw [← hcsame haT, e, hci])).symm
          · exact hdisj _ haT _ hbT hab (by simpa only [hcsame haT, hcsame hbT] using e)
  exact go I (Finset.Subset.refl _)

omit [DecidableEq V] in
/-- Drop all unused colors and take the remaining fibers as a `Finpartition`.
No finiteness assumption on the color type is required. -/
theorem partition_of_coloring {κ : Type*} [DecidableEq κ] (I : Finset α)
    (U : α → Finset V) (c : α → κ) {R : ℕ}
    (hcap : ∀ k, (I.filter fun i => c i = k).card ≤ R)
    (hc : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i = c j → Disjoint (U i) (U j)) :
    ∃ P : Finpartition I, Batched P U R ∧ P.parts.card ≤ (I.image c).card := by
  let : DecidableRel (Setoid.ker c).r := fun a b => inferInstanceAs (Decidable (c a = c b))
  let fib (k : κ) := I.filter fun j => k = c j
  let P := Finpartition.ofSetSetoid (Setoid.ker c) I
  have hparts : P.parts = (I.image c).image fib := by rw [Finset.image_image]; rfl
  refine ⟨P, ?_, hparts ▸ Finset.card_image_le⟩
  intro b hb
  rw [hparts] at hb
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
  constructor
  · have ef : fib k = I.filter (fun j => c j = k) := Finset.filter_congr fun _ _ => eq_comm
    exact ef ▸ hcap k
  · intro i hi j hj hij
    obtain ⟨hiI, hki⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjI, hkj⟩ := Finset.mem_filter.mp hj
    exact hc i hiI j hjI hij (hki.symm.trans hkj)

/-- Partition `I` into at most `F + I.card / R` nonempty batches, each with
at most `R` items and pairwise disjoint supports. `P.existsUnique_mem` gives
exact membership once; `P.sum_card_parts` gives the corresponding size sum. -/
theorem partition (I : Finset α) (U : α → Finset V) {F R : ℕ}
    (hF : 0 < F) (hR : 0 < R) (h : ∀ i ∈ I, (conflicts I U i).card ≤ F) :
    ∃ P : Finpartition I, Batched P U R ∧ P.parts.card ≤ F + I.card / R := by
  obtain ⟨c, hcap, hc⟩ := coloring I U hF hR h
  obtain ⟨P, hP, hcard⟩ := partition_of_coloring I U c hcap hc
  exact ⟨P, hP, hcard.trans (by simpa only [Fintype.card_fin] using (I.image c).card_le_univ)⟩

/-- Version with a literal integer conflict budget. The batch capacity and its
floor-quotient contribution are natural numbers. -/
theorem partition_int (I : Finset α) (U : α → Finset V) {F : ℤ} {R : ℕ}
    (hF : 1 ≤ F) (hR : 0 < R) (h : ∀ i ∈ I, ((conflicts I U i).card : ℤ) ≤ F) :
    ∃ P : Finpartition I, Batched P U R ∧ (P.parts.card : ℤ) ≤ F + (I.card / R : ℕ) := by
  have he : (F.toNat : ℤ) = F := Int.toNat_of_nonneg (by omega)
  have hh (i) (hi : i ∈ I) : (conflicts I U i).card ≤ F.toNat := by
    have := h i hi
    omega
  obtain ⟨P, hP, hn⟩ := partition I U (show 0 < F.toNat by omega) hR hh
  exact ⟨P, hP, by rw [← he]; exact_mod_cast hn⟩

end EG.EarColor

namespace EG.Segment

variable {V : Type*} [DecidableEq V]

/-- All vertices used by an ear, including both endpoints. -/
def support (a : Segment V) : Finset V := a.word.toFinset

@[simp] theorem mem_support {x : V} {a : Segment V} :
    x ∈ a.support ↔ x = a.src ∨ x = a.dst ∨ x ∈ a.mid := by
  simp [support, word]

theorem support_eq (a : Segment V) : a.support = insert a.src (insert a.dst a.mid.toFinset) := by
  ext x
  simp

end EG.Segment

namespace EG.EarColor

variable {α V : Type*} [DecidableEq V]

/-- Indices of supports containing `v`. -/
def fiber (I : Finset α) (U : α → Finset V) (v : V) : Finset α :=
  I.filter fun j => v ∈ U j

@[simp] theorem mem_fiber {I : Finset α} {U : α → Finset V} {v : V} {j : α} :
    j ∈ fiber I U v ↔ j ∈ I ∧ v ∈ U j := Finset.mem_filter

/-- Total support load (unoriented incidence count) at `v`. -/
def load (I : Finset α) (U : α → Finset V) (v : V) : ℕ := (fiber I U v).card

variable [DecidableEq α]

/-- The closed conflict neighborhood is the union of the support fibers. -/
theorem conflicts_eq_biUnion (I : Finset α) (U : α → Finset V) (i : α) :
    conflicts I U i = (U i).biUnion (fiber I U) := by
  ext j
  simp only [mem_conflicts, Finset.not_disjoint_iff, Finset.mem_biUnion, mem_fiber]
  constructor
  · rintro ⟨hj, v, hvi, hvj⟩
    exact ⟨v, hvi, hj, hvj⟩
  · rintro ⟨v, hvi, hj, hvj⟩
    exact ⟨hj, v, hvi, hvj⟩

/-- A conflict is charged at least once to a vertex in `U i`. -/
theorem card_conflicts_le_sum_load (I : Finset α) (U : α → Finset V) (i : α) :
    (conflicts I U i).card ≤ ∑ v ∈ U i, load I U v := by
  rw [conflicts_eq_biUnion]
  exact Finset.card_biUnion_le

private theorem sum_insert_nat_le (f : V → ℕ) (v : V) (s : Finset V) :
    (∑ x ∈ insert v s, f x) ≤ f v + ∑ x ∈ s, f x := by
  by_cases hv : v ∈ s
  · simp [Finset.insert_eq_of_mem hv]
  · rw [Finset.sum_insert hv]

/-- `D` bounds the total support load at each endpoint, `M` the load at each
interior vertex. Only the tested segment needs to have at most one interior
vertex; repeated vertices in it cause no problem. -/
theorem segment_conflicts_le (I : Finset α) (A : α → Segment V) (i : α) {D M : ℕ}
    (hlen : (A i).mid.length ≤ 1)
    (hs : load I (fun j => (A j).support) (A i).src ≤ D)
    (hd : load I (fun j => (A j).support) (A i).dst ≤ D)
    (hm : ∀ v ∈ (A i).mid, load I (fun j => (A j).support) v ≤ M) :
    (conflicts I (fun j => (A j).support) i).card ≤ 2 * D + M := by
  let L := load I (fun j => (A j).support)
  let t := (A i).mid.toFinset
  have ht : t.card ≤ 1 := (List.toFinset_card_le _).trans hlen
  have hm' : (∑ v ∈ t, L v) ≤ M := calc
    _ ≤ ∑ _v ∈ t, M := Finset.sum_le_sum fun _ hv => hm _ (List.mem_toFinset.mp hv)
    _ = t.card * M := by simp
    _ ≤ 1 * M := Nat.mul_le_mul_right M ht
    _ = M := one_mul M
  apply (card_conflicts_le_sum_load I (fun j => (A j).support) i).trans
  change (∑ v ∈ (A i).support, L v) ≤ _
  rw [Segment.support_eq]
  apply (sum_insert_nat_le L _ _).trans
  have hd' := sum_insert_nat_le L (A i).dst t
  change L (A i).src + (∑ v ∈ insert (A i).dst t, L v) ≤ _
  change L (A i).src ≤ D at hs
  change L (A i).dst ≤ D at hd
  omega

/-- Batching short ears with endpoint loads `D` and midpoint loads `M`.
The empty family is covered even when both load bounds are zero. -/
theorem partition_segments (I : Finset α) (A : α → Segment V) {D M R : ℕ}
    (hR : 0 < R) (hlen : ∀ i ∈ I, (A i).mid.length ≤ 1)
    (hs : ∀ i ∈ I, load I (fun j => (A j).support) (A i).src ≤ D)
    (hd : ∀ i ∈ I, load I (fun j => (A j).support) (A i).dst ≤ D)
    (hm : ∀ i ∈ I, ∀ v ∈ (A i).mid, load I (fun j => (A j).support) v ≤ M) :
    ∃ P : Finpartition I, Batched P (fun i => (A i).support) R ∧
      P.parts.card ≤ 2 * D + M + I.card / R := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨Finpartition.empty _, by simp [Batched], by simp⟩
  · have hpos : 0 < load I (fun j => (A j).support) (A i).src :=
      Finset.card_pos.mpr ⟨i, mem_fiber.mpr ⟨hi, by simp⟩⟩
    have hD := hpos.trans_le (hs i hi)
    exact partition I _ (by omega) hR fun j hj =>
      segment_conflicts_le I A j (hlen j hj) (hs j hj) (hd j hj) (hm j hj)

/-- Number of ears with `v` as either endpoint (one count per ear). -/
def endLoad (I : Finset α) (A : α → Segment V) (v : V) : ℕ :=
  (I.filter fun i => v = (A i).src ∨ v = (A i).dst).card

/-- Number of ears whose interior contains `v`. -/
def midLoad (I : Finset α) (A : α → Segment V) (v : V) : ℕ :=
  (I.filter fun i => v ∈ (A i).mid).card

omit [DecidableEq α] in
/-- At a vertex never used in an interior, the support load is the endpoint load. -/
theorem load_eq_endLoad (I : Finset α) (A : α → Segment V) {v : V}
    (h : ∀ j ∈ I, v ∉ (A j).mid) : load I (fun j => (A j).support) v = endLoad I A v := by
  apply congrArg Finset.card
  exact Finset.filter_congr fun j hj => by simp [h j hj]

omit [DecidableEq α] in
/-- At a vertex never used as an endpoint, the support load is the interior load. -/
theorem load_eq_midLoad (I : Finset α) (A : α → Segment V) {v : V}
    (h : ∀ j ∈ I, v ≠ (A j).src ∧ v ≠ (A j).dst) :
    load I (fun j => (A j).support) v = midLoad I A v := by
  apply congrArg Finset.card
  exact Finset.filter_congr fun j hj => by simp [(h j hj).1, (h j hj).2]

/-- Version for ears between low endpoints with a possible high midpoint.
The separation hypothesis is important: a role-specific count alone may
undercount support load if a vertex is both an endpoint and a midpoint. -/
theorem partition_segments_of_separated_roles (I : Finset α) (A : α → Segment V) {D M R : ℕ}
    (hR : 0 < R) (hlen : ∀ i ∈ I, (A i).mid.length ≤ 1)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, (A i).src ∉ (A j).mid ∧ (A i).dst ∉ (A j).mid)
    (he : ∀ v, endLoad I A v ≤ D) (hm : ∀ v, midLoad I A v ≤ M) :
    ∃ P : Finpartition I, Batched P (fun i => (A i).support) R ∧
      P.parts.card ≤ 2 * D + M + I.card / R := by
  apply partition_segments I A hR hlen
  · intro i hi
    rw [load_eq_endLoad I A fun j hj => (hsep i hi j hj).1]
    exact he _
  · intro i hi
    rw [load_eq_endLoad I A fun j hj => (hsep i hi j hj).2]
    exact he _
  · intro i hi v hv
    rw [load_eq_midLoad I A fun j hj =>
      ⟨fun e => (hsep j hj i hi).1 (e ▸ hv), fun e => (hsep j hj i hi).2 (e ▸ hv)⟩]
    exact hm _

end EG.EarColor
