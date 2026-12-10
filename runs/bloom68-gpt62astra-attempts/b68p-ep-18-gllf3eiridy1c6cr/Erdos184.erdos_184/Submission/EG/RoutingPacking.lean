import Submission.EG.RoutingPaths

/-! # Maximal short-path packings of indexed demands in one lane -/

namespace EG.Routing
open Finset
variable {ι : Type*}

/-- A packing keeps the actual lists, so unions of used edges can be deleted. -/
structure Packing (V : Vs) (E : Ed) (I : Finset ι) (x y : ι → ℕ) (t : ℕ)
    (p : ι → List ℕ) : Prop where
  path : ∀ i ∈ I, IsPath V E (x i) (y i) (p i) ∧ (p i).length ≤ t+1
  disjoint : (I : Set ι).PairwiseDisjoint (fun i => pedges (p i))

abbrev used (J : Finset ι) (p : ι → List ℕ) : Ed := J.biUnion fun i => pedges (p i)

theorem Packing.routes {V E I x y t} {p : ι → List ℕ} (h : Packing V E I x y t p) :
    Routes V E I x y := ⟨p, fun i hi => (h.path i hi).1, h.disjoint⟩

theorem Packing.empty (V E x y t) (p : ι → List ℕ) : Packing V E ∅ x y t p :=
  ⟨by simp, by simp⟩

theorem isPath_mono {V V' : Vs} {E E' : Ed} {x y : ℕ} {p : List ℕ}
    (hv : V ⊆ V') (he : E ⊆ E') (h : IsPath V E x y p) : IsPath V' E' x y p :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.trans hv,h.2.2.2.2.trans he⟩

theorem card_pedges_le : ∀ l : List ℕ, (pedges l).card ≤ l.length - 1
  | [] => by simp [pedges]
  | [_] => by simp [pedges]
  | x::y::l => by
    have h := card_pedges_le (y::l)
    have he := card_insert_le s(x,y) (pedges (y::l))
    change (insert s(x,y) (pedges (y::l))).card ≤ _
    simp only [List.length_cons] at h ⊢; omega

theorem Packing.used_le {V E J x y t} {p : ι → List ℕ} (h : Packing V E J x y t p) :
    (used J p).card ≤ t*J.card := by
  rw [Nat.mul_comm]
  apply card_biUnion_le_card_mul
  intro i hi
  have hlen := (h.path i hi).2
  exact (card_pedges_le _).trans (by omega)

/-- Combine packings, assigning demands in the intersection (if any) to the
first witness. The cross-disjointness hypothesis is only about the used edges. -/
theorem Packing.merge [DecidableEq ι] {V : Vs} {E F G : Ed} {J K : Finset ι} {x y t}
    {p q : ι → List ℕ} (hp : Packing V E J x y t p) (hq : Packing V F K x y t q)
    (he : E ⊆ G) (hf : F ⊆ G)
    (hc : ∀ i ∈ J, ∀ j ∈ K, Disjoint (pedges (p i)) (pedges (q j))) :
    ∃ l, Packing V G (J ∪ K) x y t l := by
  let l (i : ι) := if i ∈ J then p i else q i
  refine ⟨l,⟨?_,?_⟩⟩
  · intro i hi
    by_cases hj : i ∈ J
    · obtain ⟨h,ht⟩ := hp.path i hj
      simpa [l,hj] using And.intro (isPath_mono (Subset.rfl) he h) ht
    · obtain ⟨h,ht⟩ := hq.path i ((mem_union.mp hi).resolve_left hj)
      simpa [l,hj] using And.intro (isPath_mono (Subset.rfl) hf h) ht
  · intro i hi j hj hne
    change Disjoint (pedges (l i)) (pedges (l j))
    by_cases hiJ : i ∈ J <;> by_cases hjJ : j ∈ J
    · simpa only [l,if_pos hiJ,if_pos hjJ] using hp.disjoint hiJ hjJ hne
    · simpa only [l,if_pos hiJ,if_neg hjJ] using hc i hiJ j ((mem_union.mp hj).resolve_left hjJ)
    · simpa only [l,if_neg hiJ,if_pos hjJ] using (hc j hjJ i ((mem_union.mp hi).resolve_left hiJ)).symm
    · simpa only [l,if_neg hiJ,if_neg hjJ] using hq.disjoint
        ((mem_union.mp hi).resolve_left hiJ) ((mem_union.mp hj).resolve_left hjJ) hne

/-- No unserved index admits a short path avoiding the entire final packing. -/
def NoAugment [DecidableEq ι] (V : Vs) (E : Ed) (I J : Finset ι) (x y : ι → ℕ)
    (t : ℕ) (p : ι → List ℕ) : Prop := ∀ i ∈ I \ J,
    ¬ ∃ l, IsPath V (E \ used J p) (x i) (y i) l ∧ l.length ≤ t+1

/-- A maximum-cardinality packable subset is in particular maximal against
adding any single remaining demand. No enumeration of lists is needed. -/
theorem maximal_packing [DecidableEq ι] (V : Vs) (E : Ed) (I : Finset ι) (x y : ι → ℕ) (t : ℕ) :
    ∃ J ⊆ I, ∃ p, Packing V E J x y t p ∧ NoAugment V E I J x y t p := by
  obtain ⟨J,hJ,⟨p,hp⟩,hmax⟩ := exists_max_subset I (fun K => ∃ l, Packing V E K x y t l)
    ⟨_, Packing.empty _ _ _ _ _ (fun _ => [])⟩
  refine ⟨J,hJ,p,hp,?_⟩
  intro i hi hmore
  obtain ⟨q,hq,hlen⟩ := hmore
  obtain ⟨hiI,hiJ⟩ := mem_sdiff.mp hi
  have hsing : Packing V (E \ used J p) {i} x y t (fun _ => q) := by
    refine ⟨?_,by simp⟩
    intro a ha; obtain rfl := mem_singleton.mp ha; exact ⟨hq,hlen⟩
  obtain ⟨l,hl⟩ := hp.merge hsing Subset.rfl sdiff_subset (by
    intro a ha _ _
    exact disjoint_left.mpr fun e he he' =>
      (mem_sdiff.mp (hq.2.2.2.2 he')).2 (mem_biUnion.mpr ⟨a,ha,he⟩))
  have hle := hmax (J ∪ {i}) (union_subset hJ (singleton_subset_iff.mpr hiI)) ⟨l,hl⟩
  rw [union_singleton,card_insert_of_notMem hiJ] at hle; omega

/-- Count indexed demands meeting `U` by charging one of their ends to `U`.
Equal ends and repeated demands require no special treatment. -/
theorem card_le_of_touch {I J : Finset ι} {x y : ι → ℕ} {D : ℕ} {U : Vs}
    (hJ : J ⊆ I) (htouch : ∀ i ∈ J, x i ∈ U ∨ y i ∈ U)
    (hload : ∀ v ∈ U, Load I x y v ≤ D) : J.card ≤ D*U.card := by
  classical
  let a (i : ι) := if x i ∈ U then x i else y i
  have maps (i) (hi : i ∈ J) : a i ∈ U := by
    by_cases h : x i ∈ U
    · simp [a,h]
    · simpa [a,h] using (htouch i hi).resolve_left h
  apply card_le_mul_card_image_of_maps_to maps D
  intro v hv
  have hs : (J.filter fun i => a i = v) ⊆
      (I.filter fun i => x i = v) ∪ (I.filter fun i => y i = v) := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    by_cases h : x i ∈ U
    · exact mem_union_left _ (mem_filter.mpr ⟨hJ hi,by simpa [a,h] using he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hJ hi,by simpa [a,h] using he⟩)
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (hload v hv)

theorem load_mono {I J : Finset ι} (hJ : J ⊆ I) (x y : ι → ℕ) (v : ℕ) :
    Load J x y v ≤ Load I x y v := by
  classical
  unfold Load
  apply Nat.add_le_add <;> apply card_le_card <;> intro i hi <;>
    exact mem_filter.mpr ⟨hJ (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩

/-- **One-lane progress for *any* maximal packing.** The length bound `t` may
be chosen by the caller. At most one index is skipped per sixteen served. -/
theorem maximal_packing_progress [DecidableEq ι] {V : Vs} {E : Ed} {I J : Finset ι}
    {x y : ι → ℕ} {p : ι → List ℕ} {b w D n t : ℕ} (hr : Robust V E b w)
    (hb : 0 < b) (hwp : 0 < w) (hn : V.card ≤ n) (ht : 8*b*lg n ≤ t) (hw : 16*D*t ≤ w)
    (hxy : ∀ i ∈ I, x i ∈ V ∧ y i ∈ V) (hload : ∀ v ∈ V, Load I x y v ≤ D)
    (hJ : J ⊆ I) (hp : Packing V E J x y t p) (hm : NoAugment V E I J x y t p) :
    16*(I \ J).card ≤ J.card := by
  have hj := card_le_of_touch hJ (fun i hi => Or.inl (hxy i (hJ hi)).1) hload
  have hf : 16*(used J p).card ≤ w*V.card := calc
    _ ≤ 16*(t*(D*V.card)) := Nat.mul_le_mul_left _ (hp.used_le.trans (Nat.mul_le_mul_left _ hj))
    _ = (16*D*t)*V.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hw
  obtain ⟨U,hU,hcost,hex⟩ := prune hr hb hwp hf
  have hres : (V \ U).card ≤ n := (card_le_card sdiff_subset).trans hn
  have htouch (i) (hi : i ∈ I \ J) : x i ∈ U ∨ y i ∈ U := by
    by_contra! h
    obtain ⟨hx,hy⟩ := hxy i (mem_sdiff.mp hi).1
    obtain ⟨q,hq,hlen⟩ := short_path hex (by positivity) hres
      (mem_sdiff.mpr ⟨hx,h.1⟩) (mem_sdiff.mpr ⟨hy,h.2⟩)
    have ht' : 2*(4*b)*lg n ≤ t := by simpa [← Nat.mul_assoc] using ht
    exact hm i hi ⟨q,isPath_mono sdiff_subset Subset.rfl hq,hlen.trans (Nat.succ_le_succ ht')⟩
  have hskip := card_le_of_touch sdiff_subset htouch (fun v hv => hload v (hU hv))
  apply Nat.le_of_mul_le_mul_left _ hwp
  calc
    w*(16*(I \ J).card) ≤ w*(16*(D*U.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hskip)
    _ = (16*D)*(w*U.card) := by ring
    _ ≤ (16*D)*(t*J.card) := Nat.mul_le_mul_left _ (hcost.trans hp.used_le)
    _ = (16*D*t)*J.card := by ring
    _ ≤ w*J.card := Nat.mul_le_mul_right _ hw

/-- A single fresh robust lane routes at least half of the current demands by
paths of at most `8*b*lg n` edges. -/
theorem one_lane [DecidableEq ι] {V : Vs} {E : Ed} {I : Finset ι} {x y : ι → ℕ} {b w D n : ℕ}
    (hr : Robust V E b w) (hb : 0 < b) (hn : V.card ≤ n) (hw : 128*D*b*lg n ≤ w)
    (hxy : ∀ i ∈ I, x i ∈ V ∧ y i ∈ V) (hload : ∀ v ∈ V, Load I x y v ≤ D) :
    ∃ J ⊆ I, ∃ p, Packing V E J x y (8*b*lg n) p ∧ 2*(I \ J).card ≤ I.card := by
  rcases Nat.eq_zero_or_pos D with rfl|hD
  · have hI := card_le_of_touch (J := I) Subset.rfl (fun i hi => Or.inl (hxy i hi).1) hload
    simp only [Nat.zero_mul, Nat.le_zero, card_eq_zero] at hI
    subst I
    exact ⟨∅,Subset.rfl,_,Packing.empty _ _ _ _ _ (fun _ => []),by simp⟩
  · obtain ⟨J,hJ,p,hp,hm⟩ := maximal_packing V E I x y (8*b*lg n)
    have hlg : 0 < lg n := Nat.succ_pos _
    have hwp : 0 < w := lt_of_lt_of_le (by positivity) hw
    have hwidth : 16*D*(8*b*lg n) ≤ w := by convert hw using 1; ring
    have hs := maximal_packing_progress hr hb hwp hn le_rfl hwidth hxy hload hJ hp hm
    have hsize := card_sdiff_add_card_eq_card hJ
    exact ⟨J,hJ,p,hp,by omega⟩

end EG.Routing
