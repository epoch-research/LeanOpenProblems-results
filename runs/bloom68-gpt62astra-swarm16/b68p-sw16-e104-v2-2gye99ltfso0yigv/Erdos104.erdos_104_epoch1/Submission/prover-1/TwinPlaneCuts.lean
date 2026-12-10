import Submission.TwinPlaneComponents
import Submission.TwinPlaneWall

/-! # Plane partition: TwinPlaneCuts -/
noncomputable section
open Set MvPolynomial
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
namespace Erdos104.TwinPlane
variable {X J L : Type*} [TopologicalSpace X]
theorem clip_between {U : Set X} (hU : IsPreconnected U) {p : X → ℝ} (hp : ContinuousOn p U)
    (hi : U.InjOn p) {a b : X} (ha : a ∈ U) (hb : b ∈ U) (hab : p a ≤ p b) :
    ∃ V : Set X, V ⊆ U ∧ IsPreconnected V ∧ a ∈ V ∧ b ∈ V ∧ ∀ z ∈ V, p z ∈ Icc (p a) (p b) := by
  classical
  let upper := fun z : U => if p z ≤ p b then (z : X) else b
  let both := fun z : U => if p z ≤ p a then a else upper z
  have hpc : Continuous (fun z : U => p z) := hp.domRestrict
  have huc : Continuous upper := Continuous.if_le continuous_subtype_val continuous_const hpc
    continuous_const (fun z hz => hi z.prop hb hz)
  have hc : Continuous both := Continuous.if_le continuous_const huc hpc continuous_const (by
    intro z hz
    have hh : (z : X) = a := hi z.prop ha hz
    simp [upper, hh, hab])
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  refine ⟨range both, ?_, isPreconnected_range hc, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩; dsimp [both, upper]; split <;> first | assumption | split <;> first | exact z.prop | assumption
  · exact ⟨⟨a,ha⟩, by simp [both]⟩
  · refine ⟨⟨b,hb⟩, ?_⟩
    by_cases hba : p b ≤ p a
    · simpa [both, hba] using hi ha hb (hab.antisymm hba)
    · simp [both, upper, hba]
  · rintro _ ⟨z,rfl⟩
    dsimp [both, upper]
    split <;> rename_i hz
    · exact ⟨le_rfl,hab⟩
    · split <;> rename_i hz'
      · exact ⟨(lt_of_not_ge hz).le,hz'⟩
      · exact ⟨hab,le_rfl⟩
omit [TopologicalSpace X] in
private theorem rank_increase (D : Finset X) (p : X → ℝ) {a b z : X} (hz : z ∈ D)
    (ha : p a < p z) (hb : p z < p b) :
    (D.filter (fun t => p t < p a)).card < (D.filter (fun t => p t < p b)).card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (fun _ h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp h).1, ((Finset.mem_filter.mp h).2).trans (ha.trans hb)⟩)).mpr
  exact ⟨z,Finset.mem_filter.mpr ⟨hz,hb⟩,fun h => ha.not_gt (Finset.mem_filter.mp h).2⟩
theorem single_cut_count (U : Set X) (Z T : Finset X) (p : X → ℝ)
    (hU : IsPreconnected U) (hp : ContinuousOn p U) (hi : U.InjOn p) (hz : (Z : Set X) ⊆ U)
    (hs : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ∀ V : Set X, V ⊆ U → IsPreconnected V →
      (∀ z ∈ V, z ∉ T) → a ∈ V → b ∉ V) :
    Z.card ≤ 1 + 2 * (T.filter (fun z => z ∈ U)).card := by
  classical
  let D := T.filter (fun z => z ∈ U)
  let N := Z \ T
  let rank a := (D.filter (fun z => p z < p a)).card
  have sep {a b : X} (ha : a ∈ N) (hb : b ∈ N) (hne : a ≠ b) (hab : p a ≤ p b)
      (heq : rank a = rank b) : False := by
    obtain ⟨haZ,han⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbZ,hbn⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨V,hVU,hpc,haV,hbV,ht⟩ := clip_between hU hp hi (hz haZ) (hz hbZ) hab
    apply hs a haZ b hbZ hne V hVU hpc _ haV hbV
    intro z hzV hzT
    have h := ht z hzV
    have hza : p a ≠ p z := fun e => han (hi (hz haZ) (hVU hzV) e ▸ hzT)
    have hzb : p z ≠ p b := fun e => hbn ((hi (hVU hzV) (hz hbZ) e) ▸ hzT)
    exact (rank_increase D p (Finset.mem_filter.mpr ⟨hzT,hVU hzV⟩) (lt_of_le_of_ne h.1 hza)
      (lt_of_le_of_ne h.2 hzb)).ne heq
  have inj : (N : Set X).InjOn rank := by
    intro a ha b hb heq
    by_contra hne
    rcases le_total (p a) (p b) with hab|hba
    · exact sep ha hb hne hab heq
    · exact sep hb ha (Ne.symm hne) hba heq.symm
  have hN : N.card ≤ D.card+1 := by
    have h := Finset.card_le_card_of_injOn (t := Finset.range (D.card+1)) rank
      (fun a _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le ..))) inj
    simpa using h
  have hZD : Z ⊆ N ∪ D := by
    intro z hm
    by_cases he : z ∈ T
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hz hm⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm,he⟩)
  have h₁ := (Finset.card_le_card hZD).trans (Finset.card_union_le ..)
  change Z.card ≤ 1 + 2 * D.card
  omega
theorem cut_reps (f : J → X → ℝ) (Z T : Finset X) (p : X → ℝ) (hp : Continuous p)
    (hi : ∀ a ∈ Z, (cell f a).InjOn p)
    (hs : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ∀ V : Set X, V ⊆ cell f a → IsPreconnected V →
      (∀ z ∈ V, z ∉ T) → a ∈ V → b ∉ V) :
    Z.card ≤ (Z.image (cell f)).card + 2 * T.card := by
  classical
  let I := Z.image (cell f)
  have hU (U) (h : U ∈ I) : (Z.filter (fun z => cell f z = U)).card ≤
      1 + 2 * (T.filter (fun z => cell f z = U)).card := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    have hm (z : X) : z ∈ cell f a ↔ cell f z = cell f a :=
      ⟨fun e => (cell_eq_of_mem e).symm, fun e => e ▸ mem_cell f z⟩
    have hh := single_cut_count (cell f a) (Z.filter (fun z => cell f z = cell f a)) T p
      isPreconnected_connectedComponentIn hp.continuousOn (hi a ha)
      (fun _ hz => (hm _).mpr (Finset.mem_filter.mp hz).2) (by
        intro u hu v hv hne V hV hpc ht huv
        exact hs _ (Finset.mem_filter.mp hu).1 _ (Finset.mem_filter.mp hv).1 hne V
          ((Finset.mem_filter.mp hu).2.symm ▸ hV) hpc ht huv)
    simpa only [hm] using hh
  have hsum := Finset.sum_le_sum hU
  have hZ := Finset.card_eq_sum_card_image (cell f) Z
  have hT := Finset.sum_card_fiberwise_eq_card_filter T I (cell f)
  have hle := Finset.card_filter_le T (fun a => cell f a ∈ I)
  change Z.card = ∑ U ∈ I, (Z.filter (fun z => cell f z = U)).card at hZ
  simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, ← hZ, hT] at hsum
  change Z.card ≤ I.card + 2 * T.card
  omega
theorem wall_visits [Fintype J] (P : J → PlanePoly) (F : PlanePoly)
    (A T : Finset (Fin 2 → ℝ)) (labels : (Fin 2 → ℝ) → L) [DecidableEq L]
    (hreg : ∀ a ∈ A, ∀ z ∈ cell (obs P) a, eval z F = 0 ∧ eval z (pderiv 1 F) ≠ 0)
    (hconst : ∀ a ∈ A, ∀ b ∈ A, ∀ V : Set (Fin 2 → ℝ), V ⊆ cell (obs P) a → IsPreconnected V →
      (∀ z ∈ V, z ∉ T) → a ∈ V → b ∈ V → labels a = labels b) :
    (A.image labels).card ≤ (8*(∑ j, (P j).totalDegree)+9)^2 + 2*T.card := by
  classical
  have hrep (i : A.image labels) : ∃ a ∈ A, labels a = (i : L) := Finset.mem_image.mp i.prop
  choose x hx hlabel using hrep
  let Z := Finset.univ.image x
  have hinj : Function.Injective x := fun i j h => Subtype.ext ((hlabel i).symm.trans
    ((congrArg labels h).trans (hlabel j)))
  have hcard : Z.card = (A.image labels).card := by simp [Z, Finset.card_image_of_injective _ hinj]
  have hzA : Z ⊆ A := by rintro _ hz; obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hz; exact hx i
  have hl : (Z : Set _).InjOn labels := by
    intro a ha b hb h
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg x (Subtype.ext ((hlabel i).symm.trans (h.trans (hlabel j))))
  have hh := cut_reps (obs P) Z T (fun z => z 0) (continuous_apply _) (fun a ha =>
    abscissa_injOn_regular isPreconnected_connectedComponentIn (hreg _ (hzA ha)))
    (fun a ha b hb hne V hV hpc ht hav hbv => hne (hl ha hb
      (hconst a (hzA ha) b (hzA hb) V hV hpc ht hav hbv)))
  have hmaster := card_subrange P (Z.image (cell (obs P))) (by
    rintro _ h; obtain ⟨z,-,rfl⟩ := Finset.mem_image.mp h; exact Set.mem_range_self _)
  simp only [Fintype.card_fin, Nat.add_assoc] at hmaster
  rw [← hcard]
  exact hh.trans (Nat.add_le_add_right hmaster _)
end Erdos104.TwinPlane
