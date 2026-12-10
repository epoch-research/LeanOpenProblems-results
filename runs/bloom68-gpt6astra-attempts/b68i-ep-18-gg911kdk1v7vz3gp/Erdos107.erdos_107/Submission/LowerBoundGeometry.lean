import FormalConjecturesUtil
import Submission.GeometryCertificate

/-!
# Geometry for the classical Erdős–Szekeres lower construction

Only the lower construction is treated. The predicates for polygons and general
position are the predicates from `FormalConjecturesUtil`.
-/

open EuclideanGeometry GeometryCertificate
open scoped BigOperators

namespace LowerBound

/-- A cup is specified by the signs of all x-ordered triples. -/
def Cup (s : Finset ℝ²) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a 0 < b 0 → b 0 < c 0 → 0 < det a b c

/-- A cap is specified by the opposite signs. -/
def Cap (s : Finset ℝ²) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a 0 < b 0 → b 0 < c 0 → det a b c < 0

/-- No member is certified to lie inside a triangle of other members by three
strictly positive edge determinants. The negative case follows by permutation. -/
def TriangleFree (s : Finset ℝ²) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s,
    ¬ (0 < det a b d ∧ 0 < det b c d ∧ 0 < det c a d)

/-- Quantitative invariants used in the recursive construction. -/
structure Profile (s : Finset ℝ²) (u h c : ℕ) : Prop where
  x_inj : Set.InjOn (fun p : ℝ² => p 0) (s : Set ℝ²)
  general : ∀ a ∈ s, ∀ b ∈ s, ∀ d ∈ s, a 0 < b 0 → b 0 < d 0 → det a b d ≠ 0
  cup_bound : ∀ t ⊆ s, Cup t → t.card ≤ u
  cap_bound : ∀ t ⊆ s, Cap t → t.card ≤ h
  triangle_bound : ∀ t ⊆ s, TriangleFree t → t.card ≤ c

theorem det_cycle (a b c : ℝ²) : det b c a = det a b c := by
  unfold det
  ring

theorem det_swap_last (a b c : ℝ²) : det a c b = -det a b c := by
  unfold det
  ring

theorem Cup.mono {s t : Finset ℝ²} (hs : Cup s) (ht : t ⊆ s) : Cup t := by
  intro a ha b hb c hc
  exact hs a (ht ha) b (ht hb) c (ht hc)

theorem Cap.mono {s t : Finset ℝ²} (hs : Cap s) (ht : t ⊆ s) : Cap t := by
  intro a ha b hb c hc
  exact hs a (ht ha) b (ht hb) c (ht hc)

theorem TriangleFree.mono {s t : Finset ℝ²} (hs : TriangleFree s) (ht : t ⊆ s) :
    TriangleFree t := by
  intro a ha b hb c hc d hd
  exact hs a (ht ha) b (ht hb) c (ht hc) d (ht hd)

/-- The determinant-only obstruction is necessary for actual convex independence. -/
theorem triangleFree_of_convexIndep {s : Finset ℝ²} (hs : ConvexIndep (s : Set ℝ²)) :
    TriangleFree s := by
  intro a ha b hb c hc d hd h
  have had : a ≠ d := by
    intro e
    subst a
    simpa [det, mul_comm] using h.1
  have hbd : b ≠ d := by
    intro e
    subst b
    simpa [det, mul_comm] using h.1
  have hcd : c ≠ d := by
    intro e
    subst c
    simpa [det, mul_comm] using h.2.1
  exact not_convexIndep_of_triangle ha hb hc hd had hbd hcd
    (mem_convexHull_of_det_pos h.1 h.2.1 h.2.2) hs

theorem TriangleFree.not_neg {s : Finset ℝ²} (hs : TriangleFree s)
    {a b c d : ℝ²} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (hab : det a b d < 0) (hbc : det b c d < 0) (hca : det c a d < 0) : False := by
  apply hs a ha c hc b hb d hd
  rw [det_swap a c d] at hca
  rw [det_swap c b d] at hbc
  rw [det_swap b a d] at hab
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Ordered nonzero determinants and distinct x coordinates imply general position. -/
theorem Profile.nonTrilinear {s : Finset ℝ²} {u h k : ℕ} (hs : Profile s u h k) :
    NonTrilinear (s : Set ℝ²) := by
  intro a ha b hb c hc hab hbc hac
  apply not_collinear_of_det_ne_zero
  have hx : a 0 ≠ b 0 := fun he => hab (hs.x_inj ha hb he)
  have hy : b 0 ≠ c 0 := fun he => hbc (hs.x_inj hb hc he)
  have hz : a 0 ≠ c 0 := fun he => hac (hs.x_inj ha hc he)
  rcases lt_or_gt_of_ne hx with hab' | hba'
  · rcases lt_or_gt_of_ne hy with hbc' | hcb'
    · exact hs.general a ha b hb c hc hab' hbc'
    · rcases lt_or_gt_of_ne hz with hac' | hca'
      · have hh := hs.general a ha c hc b hb hac' hcb'
        rwa [det_swap_last, neg_ne_zero] at hh
      · have hh := hs.general c hc a ha b hb hca' hab'
        rwa [det_cycle, det_cycle] at hh
  · rcases lt_or_gt_of_ne hz with hac' | hca'
    · have hh := hs.general b hb a ha c hc hba' hac'
      rwa [det_swap, neg_ne_zero] at hh
    · rcases lt_or_gt_of_ne hy with hbc' | hcb'
      · have hh := hs.general b hb c hc a ha hbc' hca'
        rwa [det_cycle] at hh
      · have hh := hs.general c hc b hb a ha hcb' hba'
        rw [det_swap, det_cycle, neg_ne_zero] at hh
        exact hh

theorem Profile.not_hasConvexNGon {s : Finset ℝ²} {u h c n : ℕ}
    (hs : Profile s u h c) (hn : c < n) : ¬ HasConvexNGon n (s : Set ℝ²) := by
  rintro ⟨t, hcard, hsub, hind⟩
  have hh := hs.triangle_bound t hsub (triangleFree_of_convexIndep hind)
  omega

theorem Profile.mono {s : Finset ℝ²} {u h c u' h' c' : ℕ} (hs : Profile s u h c)
    (hu : u ≤ u') (hh : h ≤ h') (hc : c ≤ c') : Profile s u' h' c' := by
  refine ⟨hs.x_inj, hs.general, ?_, ?_, ?_⟩
  · intro t ht hcup
    exact (hs.cup_bound t ht hcup).trans hu
  · intro t ht hcap
    exact (hs.cap_bound t ht hcap).trans hh
  · intro t ht htri
    exact (hs.triangle_bound t ht htri).trans hc

theorem profile_singleton (p : ℝ²) : Profile {p} 1 1 1 := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb _
    simp only [Finset.mem_coe, Finset.mem_singleton] at ha hb
    exact ha.trans hb.symm
  · intro a ha b hb c hc hab _
    simp only [Finset.mem_singleton] at ha hb hc
    subst a
    subst b
    exact (lt_irrefl _ hab).elim
  all_goals
    intro t ht _
    simpa using Finset.card_le_card ht

/-- Translate without imposing rational or integer coordinates. -/
def shift (x y : ℝ) (p : ℝ²) : ℝ² := WithLp.toLp 2 ![p 0 + x, p 1 + y]

@[simp] theorem shift_zero (x y : ℝ) (p : ℝ²) : shift x y p 0 = p 0 + x := rfl
@[simp] theorem shift_one (x y : ℝ) (p : ℝ²) : shift x y p 1 = p 1 + y := rfl

@[simp] theorem det_shift (x y : ℝ) (a b c : ℝ²) :
    det (shift x y a) (shift x y b) (shift x y c) = det a b c := by
  simp [det]

theorem shift_injective (x y : ℝ) : Function.Injective (shift x y) := by
  intro a b he
  apply PiLp.ext
  intro i
  fin_cases i
  · have hh := congrArg (fun p : ℝ² => p 0) he
    simpa using hh
  · have hh := congrArg (fun p : ℝ² => p 1) he
    simpa using hh

theorem cup_image_shift {s : Finset ℝ²} {x y : ℝ}
    (hs : Cup (s.image (shift x y))) : Cup s := by
  classical
  intro a ha b hb c hc hab hbc
  have hh := hs _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
    _ (Finset.mem_image_of_mem _ hc) (by simpa using hab) (by simpa using hbc)
  simpa using hh

theorem cap_image_shift {s : Finset ℝ²} {x y : ℝ}
    (hs : Cap (s.image (shift x y))) : Cap s := by
  classical
  intro a ha b hb c hc hab hbc
  have hh := hs _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
    _ (Finset.mem_image_of_mem _ hc) (by simpa using hab) (by simpa using hbc)
  simpa using hh

theorem triangleFree_image_shift {s : Finset ℝ²} {x y : ℝ}
    (hs : TriangleFree (s.image (shift x y))) : TriangleFree s := by
  classical
  intro a ha b hb c hc d hd
  simpa only [det_shift] using hs _ (Finset.mem_image_of_mem _ ha)
    _ (Finset.mem_image_of_mem _ hb) _ (Finset.mem_image_of_mem _ hc)
    _ (Finset.mem_image_of_mem _ hd)

theorem Profile.shift {s : Finset ℝ²} {u h c : ℕ} (hs : Profile s u h c) (x y : ℝ) :
    Profile (s.image (shift x y)) u h c := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb he
    obtain ⟨a, ha0, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb0, rfl⟩ := Finset.mem_image.mp hb
    exact congrArg _ (hs.x_inj ha0 hb0 (by simpa using he))
  · intro a ha b hb d hd hab hbd
    obtain ⟨a, ha0, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hb0, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨d, hd0, rfl⟩ := Finset.mem_image.mp hd
    simpa using hs.general a ha0 b hb0 d hd0 (by simpa using hab) (by simpa using hbd)
  · intro t ht hcup
    obtain ⟨v, hv, rfl⟩ := Finset.subset_image_iff.mp ht
    rw [Finset.card_image_of_injective _ (shift_injective x y)]
    exact hs.cup_bound v hv (cup_image_shift hcup)
  · intro t ht hcap
    obtain ⟨v, hv, rfl⟩ := Finset.subset_image_iff.mp ht
    rw [Finset.card_image_of_injective _ (shift_injective x y)]
    exact hs.cap_bound v hv (cap_image_shift hcap)
  · intro t ht htri
    obtain ⟨v, hv, rfl⟩ := Finset.subset_image_iff.mp ht
    rw [Finset.card_image_of_injective _ (shift_injective x y)]
    exact hs.triangle_bound v hv (triangleFree_image_shift htri)

end LowerBound
