import Submission.Bounds.LowerGeometry

/-!
# Translation of finite planar profiles

Translation preserves horizontal order, orientation, convex independence, and
cardinality. Consequently it preserves each of the subset-size bounds in a
realizable profile. Any configuration can be translated high above and to the
right of another configuration.

Adapted from prover-31's shared lower-bound development.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos107.LowerGeometry

/-- Translation preserves the number of points in a finite configuration. -/
@[simp] theorem card_image_shift (X Y : ℝ) (S : Finset ℝ²) :
    (S.image (shift X Y)).card = S.card :=
  Finset.card_image_of_injective S (shift_injective X Y)

/-- Translation preserves distinct horizontal coordinates in both directions. -/
@[simp] theorem xDistinct_image_shift_iff (X Y : ℝ) (S : Finset ℝ²) :
    XDistinct (S.image (shift X Y)) ↔ XDistinct S := by
  classical
  constructor
  · intro h a ha b hb hab
    apply shift_injective X Y
    apply h (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb)
    simpa using hab
  · intro h p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    apply congrArg (shift X Y)
    apply h ha hb
    simpa using hpq

/-- Translation preserves general position on horizontally ordered triples. -/
@[simp] theorem orderedGeneral_image_shift_iff (X Y : ℝ) (S : Finset ℝ²) :
    OrderedGeneral (S.image (shift X Y)) ↔ OrderedGeneral S := by
  classical
  simp only [OrderedGeneral, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, shift_apply_zero, add_lt_add_iff_right, orient_shift]

/-- Translation preserves cups in both directions. -/
@[simp] theorem cup_image_shift_iff (X Y : ℝ) (S : Finset ℝ²) :
    Cup (S.image (shift X Y)) ↔ Cup S := by
  classical
  simp only [Cup, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, shift_apply_zero, add_lt_add_iff_right, orient_shift]

/-- Translation preserves caps in both directions. -/
@[simp] theorem cap_image_shift_iff (X Y : ℝ) (S : Finset ℝ²) :
    Cap (S.image (shift X Y)) ↔ Cap S := by
  classical
  simp only [Cap, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, shift_apply_zero, add_lt_add_iff_right, orient_shift]

/-- An injective affine map preserves convex independence in both directions. -/
theorem convexIndep_image_affine_iff (f : ℝ² →ᵃ[ℝ] ℝ²)
    (hf : Function.Injective f) (S : Set ℝ²) :
    ConvexIndep (f '' S) ↔ ConvexIndep S := by
  have hdiff (a : ℝ²) : f '' (S \ {a}) = f '' S \ {f a} := by
    rw [Set.image_sdiff hf, Set.image_singleton]
  constructor
  · intro h a ha hHull
    apply h (f a) ⟨a, ha, rfl⟩
    rw [← hdiff a, ← f.image_convexHull]
    exact ⟨a, hHull, rfl⟩
  · intro h p hp hHull
    obtain ⟨a, ha, rfl⟩ := hp
    rw [← hdiff a, ← f.image_convexHull] at hHull
    obtain ⟨b, hb, hba⟩ := hHull
    exact h a ha (hf hba ▸ hb)

/-- Translation preserves convex-independent finite sets in both directions. -/
@[simp] theorem convexSet_image_shift_iff (X Y : ℝ) (S : Finset ℝ²) :
    ConvexSet (S.image (shift X Y)) ↔ ConvexSet S := by
  classical
  simp only [ConvexSet, Finset.coe_image]
  exact convexIndep_image_affine_iff
    (AffineEquiv.vaddConst ℝ (!₂[X, Y] : ℝ²)).toAffineMap
    (shift_injective X Y) (S : Set ℝ²)

lemma XDistinct.image_shift {S : Finset ℝ²} (h : XDistinct S) (X Y : ℝ) :
    XDistinct (S.image (shift X Y)) :=
  (xDistinct_image_shift_iff X Y S).2 h

lemma OrderedGeneral.image_shift {S : Finset ℝ²} (h : OrderedGeneral S) (X Y : ℝ) :
    OrderedGeneral (S.image (shift X Y)) :=
  (orderedGeneral_image_shift_iff X Y S).2 h

lemma Cup.image_shift {S : Finset ℝ²} (h : Cup S) (X Y : ℝ) :
    Cup (S.image (shift X Y)) :=
  (cup_image_shift_iff X Y S).2 h

lemma Cap.image_shift {S : Finset ℝ²} (h : Cap S) (X Y : ℝ) :
    Cap (S.image (shift X Y)) :=
  (cap_image_shift_iff X Y S).2 h

lemma ConvexSet.image_shift {S : Finset ℝ²} (h : ConvexSet S) (X Y : ℝ) :
    ConvexSet (S.image (shift X Y)) :=
  (convexSet_image_shift_iff X Y S).2 h

/-- Subset-size bounds are invariant under an injective map preserving the
subset property in both directions. -/
theorem sizeBound_image_iff (f : ℝ² → ℝ²) (hf : Function.Injective f)
    {P : Finset ℝ² → Prop} {m : ℕ} {S : Finset ℝ²}
    (hP : ∀ T : Finset ℝ², P (T.image f) ↔ P T) :
    SizeBound P m (S.image f) ↔ SizeBound P m S := by
  classical
  constructor
  · intro h T hTS hPT
    rw [← Finset.card_image_of_injective T hf]
    exact h (T.image f) (Finset.image_subset_image hTS) ((hP T).2 hPT)
  · intro h T hTS hPT
    obtain ⟨T', hT'S, rfl⟩ := Finset.subset_image_iff.mp hTS
    rw [Finset.card_image_of_injective T' hf]
    exact h T' hT'S ((hP T').1 hPT)

/-- Translation preserves bounds on cup sizes. -/
@[simp] theorem sizeBound_cup_image_shift_iff (X Y : ℝ) (a : ℕ) (S : Finset ℝ²) :
    SizeBound Cup a (S.image (shift X Y)) ↔ SizeBound Cup a S :=
  sizeBound_image_iff (shift X Y) (shift_injective X Y) (cup_image_shift_iff X Y)

/-- Translation preserves bounds on cap sizes. -/
@[simp] theorem sizeBound_cap_image_shift_iff (X Y : ℝ) (b : ℕ) (S : Finset ℝ²) :
    SizeBound Cap b (S.image (shift X Y)) ↔ SizeBound Cap b S :=
  sizeBound_image_iff (shift X Y) (shift_injective X Y) (cap_image_shift_iff X Y)

/-- Translation preserves bounds on convex-independent subset sizes. -/
@[simp] theorem sizeBound_convexSet_image_shift_iff (X Y : ℝ) (c : ℕ)
    (S : Finset ℝ²) :
    SizeBound ConvexSet c (S.image (shift X Y)) ↔ SizeBound ConvexSet c S :=
  sizeBound_image_iff (shift X Y) (shift_injective X Y) (convexSet_image_shift_iff X Y)

/-- A translation preserves cardinality and every property of a finite profile. -/
theorem shift_profile (X Y : ℝ) {S : Finset ℝ²} {a b c : ℕ}
    (hX : XDistinct S) (hG : OrderedGeneral S)
    (hA : SizeBound Cup a S) (hB : SizeBound Cap b S)
    (hC : SizeBound ConvexSet c S) :
    (S.image (shift X Y)).card = S.card ∧
    XDistinct (S.image (shift X Y)) ∧ OrderedGeneral (S.image (shift X Y)) ∧
    SizeBound Cup a (S.image (shift X Y)) ∧
    SizeBound Cap b (S.image (shift X Y)) ∧
    SizeBound ConvexSet c (S.image (shift X Y)) := by
  exact ⟨card_image_shift X Y S, hX.image_shift X Y, hG.image_shift X Y,
    (sizeBound_cup_image_shift_iff X Y a S).2 hA,
    (sizeBound_cap_image_shift_iff X Y b S).2 hB,
    (sizeBound_convexSet_image_shift_iff X Y c S).2 hC⟩

/-- A finite configuration can be translated high above and to the right of
another finite configuration. -/
theorem exists_highSeparated_shift (A B : Finset ℝ²) :
    ∃ X Y : ℝ, HighSeparated A (B.image (shift X Y)) := by
  classical
  obtain ⟨X, Y, hleft, hleft_turn, hright_turn⟩ := exists_high_shift A B
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    exact hleft a ha q hq
  · intro a₁ ha₁ a₂ ha₂ b hb haa
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
    exact hleft_turn a₁ ha₁ a₂ ha₂ q hq haa
  · intro a ha b₁ hb₁ b₂ hb₂ hbb
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hb₂
    exact hright_turn a ha q₁ hq₁ q₂ hq₂ (by simpa using hbb)

end Erdos107.LowerGeometry
