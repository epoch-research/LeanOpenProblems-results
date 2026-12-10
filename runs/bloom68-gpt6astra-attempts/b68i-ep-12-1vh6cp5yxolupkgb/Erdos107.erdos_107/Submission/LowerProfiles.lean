import Submission.LowerGeometry

/-! Finite geometric profiles used by the separated-join lower construction. -/

open EuclideanGeometry
namespace ESLower

/-- All triples in increasing horizontal order turn positively. -/
def Cup (S : Finset ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a 0 < b 0 → b 0 < c 0 → 0 < orient a b c

/-- All triples in increasing horizontal order turn negatively. -/
def Cap (S : Finset ℝ²) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a 0 < b 0 → b 0 < c 0 → orient a b c < 0

/-- Upper bounds on cups, caps, and convex-independent subsets, respectively. -/
structure Profile (S : Finset ℝ²) (a b r : ℕ) : Prop where
  x_inj : Set.InjOn (fun p : ℝ² => p 0) S
  general : ∀ p ∈ S, ∀ q ∈ S, ∀ t ∈ S,
    p 0 < q 0 → q 0 < t 0 → orient p q t ≠ 0
  cup : ∀ T ⊆ S, Cup T → T.card ≤ a
  cap : ∀ T ⊆ S, Cap T → T.card ≤ b
  convex : ∀ T ⊆ S, ConvexIndep (T : Set ℝ²) → T.card ≤ r

lemma Cup.mono {S T : Finset ℝ²} (h : S ⊆ T) (hT : Cup T) : Cup S := by
  intro a ha b hb c hc hab hbc
  exact hT a (h ha) b (h hb) c (h hc) hab hbc

lemma Cap.mono {S T : Finset ℝ²} (h : S ⊆ T) (hT : Cap T) : Cap S := by
  intro a ha b hb c hc hab hbc
  exact hT a (h ha) b (h hb) c (h hc) hab hbc

lemma Profile.mono {S : Finset ℝ²} {a b r a' b' r' : ℕ}
    (h : Profile S a b r) (ha : a ≤ a') (hb : b ≤ b') (hr : r ≤ r') :
    Profile S a' b' r' :=
  ⟨h.x_inj, h.general, fun T hT hC => (h.cup T hT hC).trans ha,
    fun T hT hC => (h.cap T hT hC).trans hb,
    fun T hT hC => (h.convex T hT hC).trans hr⟩

lemma profile_singleton (p : ℝ²) : Profile {p} 1 1 1 := by
  classical
  have hcard : ∀ T : Finset ℝ², T ⊆ {p} → T.card ≤ 1 := by
    intro T hT
    simpa using Finset.card_le_card hT
  refine ⟨?_, ?_, fun T hT _ => hcard T hT, fun T hT _ => hcard T hT,
    fun T hT _ => hcard T hT⟩
  · intro a ha b hb _
    simp only [Finset.mem_coe, Finset.mem_singleton] at ha hb
    exact ha.trans hb.symm
  · intro a ha b hb c hc hab _
    simp only [Finset.mem_singleton] at ha hb hc
    subst a; subst b
    exact (lt_irrefl _ hab).elim

lemma convexIndep_of_affine_image (f : ℝ² ≃ᵃ[ℝ] ℝ²) {S : Set ℝ²}
    (h : ConvexIndep (f '' S)) : ConvexIndep S := by
  intro p hp hm
  apply h (f p) (Set.mem_image_of_mem f hp)
  rw [← Set.image_singleton, ← Set.image_sdiff f.injective]
  have hf : f '' convexHull ℝ (S \ {p}) = convexHull ℝ (f '' (S \ {p})) := by
    simpa only [AffineEquiv.coe_toAffineMap] using f.toAffineMap.image_convexHull (S \ {p})
  rw [← hf]
  exact Set.mem_image_of_mem f hm

lemma Profile.translate {S : Finset ℝ²} {a b r : ℕ} (h : Profile S a b r) (v : ℝ²) :
    Profile (S.image (fun p => v + p)) a b r := by
  classical
  have hinj : Function.Injective (fun p : ℝ² => v + p) := add_right_injective v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ hp _ hq he
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hq
    apply congrArg (fun p => v + p)
    apply h.x_inj hpS hqS
    simpa only [PiLp.add_apply, add_right_inj] using he
  · rintro _ hp _ hq _ ht hpq hqt
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp ht
    rw [orient_translate]
    apply h.general p hpS q hqS t htS
    · simpa only [PiLp.add_apply, add_lt_add_iff_left] using hpq
    · simpa only [PiLp.add_apply, add_lt_add_iff_left] using hqt
  · intro T hT hC
    obtain ⟨U, hU, rfl⟩ := Finset.subset_image_iff.mp hT
    rw [Finset.card_image_of_injective _ hinj]
    apply h.cup U hU
    intro p hp q hq t ht hpq hqt
    rw [← orient_translate v]
    apply hC _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
      _ (Finset.mem_image_of_mem _ ht)
    · simpa only [PiLp.add_apply, add_lt_add_iff_left] using hpq
    · simpa only [PiLp.add_apply, add_lt_add_iff_left] using hqt
  · intro T hT hC
    obtain ⟨U, hU, rfl⟩ := Finset.subset_image_iff.mp hT
    rw [Finset.card_image_of_injective _ hinj]
    apply h.cap U hU
    intro p hp q hq t ht hpq hqt
    rw [← orient_translate v]
    apply hC _ (Finset.mem_image_of_mem _ hp) _ (Finset.mem_image_of_mem _ hq)
      _ (Finset.mem_image_of_mem _ ht)
    · simpa only [PiLp.add_apply, add_lt_add_iff_left] using hpq
    · simpa only [PiLp.add_apply, add_lt_add_iff_left] using hqt
  · intro T hT hC
    obtain ⟨U, hU, rfl⟩ := Finset.subset_image_iff.mp hT
    rw [Finset.card_image_of_injective _ hinj]
    apply h.convex U hU
    apply convexIndep_of_affine_image (AffineEquiv.constVAdd ℝ ℝ² v)
    change ConvexIndep ((fun p => v + p) '' (U : Set ℝ²))
    simpa only [Finset.coe_image] using hC

lemma Profile.nonTrilinear {S : Finset ℝ²} {a b r : ℕ} (h : Profile S a b r) :
    NonTrilinear (S : Set ℝ²) := by
  intro p hp q hq t ht hpq hqt hpt hcol
  have hpq' := h.x_inj.ne hp hq hpq
  have hqt' := h.x_inj.ne hq ht hqt
  have hpt' := h.x_inj.ne hp ht hpt
  have hz := orient_eq_zero_of_collinear hcol
  have hzero (u v w : ℝ²) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
      (huv : u 0 < v 0) (hvw : v 0 < w 0) (he : orient u v w = 0) : False :=
    h.general u hu v hv w hw huv hvw he
  rcases lt_or_gt_of_ne hpq' with hpq' | hpq'
  · rcases lt_or_gt_of_ne hqt' with hqt' | hqt'
    · exact hzero p q t hp hq ht hpq' hqt' hz
    · rcases lt_or_gt_of_ne hpt' with hpt' | hpt'
      · apply hzero p t q hp ht hq hpt' hqt'
        rw [orient_swap, hz, neg_zero]
      · apply hzero t p q ht hp hq hpt' hpq'
        rw [orient_cyclic, hz]
  · rcases lt_or_gt_of_ne hpt' with hpt' | hpt'
    · apply hzero q p t hq hp ht hpq' hpt'
      rw [orient_swap, ← orient_cyclic p q t, hz, neg_zero]
    · rcases lt_or_gt_of_ne hqt' with hqt' | hqt'
      · apply hzero q t p hq ht hp hqt' hpt'
        rw [← orient_cyclic p q t, hz]
      · apply hzero t q p ht hq hp hqt' hpq'
        rw [orient_swap, orient_cyclic, hz, neg_zero]

/-- A high join: the right set lies to the right and above all left secants,
while the left set lies below all right secants. -/
structure HighJoin (L R : Finset ℝ²) : Prop where
  left_right : ∀ p ∈ L, ∀ q ∈ R, p 0 < q 0
  llr : ∀ p ∈ L, ∀ q ∈ L, ∀ t ∈ R, p 0 < q 0 → 0 < orient p q t
  lrr : ∀ p ∈ L, ∀ q ∈ R, ∀ t ∈ R, q 0 < t 0 → orient p q t < 0

lemma HighJoin.disjoint {L R : Finset ℝ²} (h : HighJoin L R) : Disjoint L R := by
  apply Finset.disjoint_left.mpr
  intro p hp hq
  exact lt_irrefl _ (h.left_right p hp p hq)

lemma HighJoin.split_card {L R T : Finset ℝ²} (h : HighJoin L R) (hT : T ⊆ L ∪ R) :
    (T ∩ L).card + (T ∩ R).card = T.card := by
  classical
  rw [← Finset.card_union_of_disjoint (h.disjoint.mono Finset.inter_subset_right
    Finset.inter_subset_right), ← Finset.inter_union_distrib_left,
    Finset.inter_eq_left.mpr hT]

end ESLower
