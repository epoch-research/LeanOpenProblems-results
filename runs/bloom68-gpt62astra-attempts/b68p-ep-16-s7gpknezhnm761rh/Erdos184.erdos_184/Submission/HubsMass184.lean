import Submission.HubsArms184
import Submission.SmoothMass184

/-! Charging the fractional load of a key to its active-left atoms. A choice
that mentions the key from both ends is charged only once. -/
namespace EG184.HubsBuild
set_option linter.style.openClassical false
open scoped Classical
open Finset
universe u
variable {V : Type u} {t : ℕ} (J : Scene V t)

/-- Choices at one center that mention this key. -/
noncomputable def hits (H : Finset V) (k : Key V) (a : Tri V) :=
  (nb J.E J.core a.2.1).filter fun y => k ∈ hopKeys J H a y

/-- Use the first matching endpoint (either is sufficient if both match). -/
private noncomputable def source (k : Key V) (a : Tri V) : V := if J.cell a.1 = k.1 then a.1 else a.2.2

private theorem source_end (k : Key V) (a : Tri V) : source J k a = a.1 ∨ source J k a = a.2.2 := by
  unfold source; split <;> simp

private noncomputable def atomFor (k : Key V) (a : Tri V) (y : V) : Tri V := (source J k a, a.2.1, y)
private noncomputable def charged (H : Finset V) (k : Key V) (a : Tri V) :=
  (hits J H k a).image (atomFor J k a)

private theorem node_right {y : V} (hy : y ∈ J.core) (H : Finset V) : y ∈ Scene.right H (J.node H y) := by
  by_cases hh : y ∈ H <;> simp [Scene.node, Scene.right, hh, (J.core_spec hy).2]

variable {J} {B : Smooth J} {P : Painted J B} {F : Fans J B P} (D : Rough F)

private theorem charged_sub (k : Key V) {a : Tri V} (ha : a ∈ regularTrips D.rs) :
    charged J B.H k a ⊆ (J.atoms B.Z B.H k).filter fun c => c.1 ∈ active J B.Z P.col := by
  intro c hc
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
  obtain ⟨hn,hh⟩ := mem_filter.mp hy
  obtain ⟨hycore,he⟩ := mem_filter.mp hn
  obtain ⟨hkey,hne⟩ := mem_filter.mp hh
  have h : k = (J.cell a.1, J.node B.H y) ∨ k = (J.cell a.2.2, J.node B.H y) := by
    simpa only [mem_insert, mem_singleton] using hkey
  have hn' : k.2 = J.node B.H y := h.elim (congrArg Prod.snd) (congrArg Prod.snd)
  have hcell : J.cell (source J k a) = k.1 := by
    unfold source
    split_ifs with hl
    · exact hl
    · exact ((h.resolve_left fun eq => hl (congrArg Prod.fst eq).symm) ▸ rfl)
  have f := trip_facts D ha
  have hs : source J k a ∈ active J B.Z P.col ∧ s(source J k a,a.2.1) ∈ J.E := by
    rcases source_end J k a with hs | hs
    · rw [hs]; exact ⟨f.left,f.first⟩
    · rw [hs]; exact ⟨f.right,f.second⟩
  have hsrc := mem_sdiff.mp (mem_filter.mp hs.1).1
  apply mem_filter.mpr ⟨(Smoothing.atom_spec J).mpr ?_, hs.1⟩
  exact ⟨⟨mem_sdiff.mpr ⟨hcell ▸ (J.core_spec hsrc.1).2, hsrc.2⟩, f.center,
    hn'.symm ▸ node_right J hycore B.H⟩, hne, hs.2, he⟩

private theorem charged_disjoint (k : Key V) :
    ((regularTrips D.rs : Finset (Tri V)) : Set (Tri V)).PairwiseDisjoint (charged J B.H k) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro c hc hc'
  obtain ⟨y,_,rfl⟩ := mem_image.mp hc
  obtain ⟨z,_,eq⟩ := mem_image.mp hc'
  have hl : source J k b = source J k a := congrArg Prod.fst eq
  have hm := congrArg (fun c : Tri V => c.2.1) eq
  exact hab (eq_of_arm D ha hb hm.symm (source_end J k a) (hl ▸ source_end J k b))

/-- Each choice has weight `1/d_l`. Its image atom has the same center, and
the images for distinct excursions are disjoint by arm uniqueness. -/
theorem fractional_load {k : Key V} (hk : k ∈ J.keys B.H) :
    (10^10 : ℝ) * (∑ a ∈ regularTrips D.rs, ∑ _y ∈ hits J B.H k a, (J.d a.2.1 : ℝ)⁻¹) ≤
      J.W B.Z B.H k := by
  apply le_trans _ (P.light k hk)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ = J.mass ((regularTrips D.rs).biUnion (charged J B.H k)) := by
      rw [Scene.mass, sum_biUnion (charged_disjoint D k)]
      apply sum_congr rfl
      intro a _
      rw [charged, sum_image]
      · rfl
      · intro y _ z _ e
        exact congrArg (fun c : Tri V => c.2.2) e
    _ ≤ _ := Smoothing.mass_mono J (biUnion_subset.mpr fun _ ha => charged_sub D k ha)

end EG184.HubsBuild
