import Submission.HNSix.MatchRays
import Submission.HNSix.MatchLift
import Submission.HNSix.MatchMarks

/-! # The projective noninterleaving forced by a matching

Cut at a D normal `c`. Its two tangent rays have opposite exclusive labels
`A,B` (in some order). Throughout `(c,c+3)` all P normals have positive
projection on the *same* tangent ray. They therefore enforce the same
halfplane convention. A D normal strictly between two such P normals would
have a tangent ray excluded by both halfplane tests, although that ray must
carry `A` or `B`. This also works after taking independent antipodal lifts.
-/
namespace HNSix.MatchGeom
open Set Filter Metric Complex
open scoped Topology
noncomputable section
variable {F : Hue → Set ℂ} {x : ℂ}

lemma compare_project (hF : IsFiveCover F) {a b : Hue} {m : ℝ} (hm : m ∈ project (pair F x a b)) :
    Compare (F a) (F b) x (dir m) := by
  obtain ⟨k,hk⟩ := hm
  have per : Function.Periodic (fun t => Compare (F a) (F b) x (dir t)) 3 := fun t => propext (by simp only [dir_add_three,compare_neg])
  apply (per.int_mul k m).mp
  rw [mul_comm (k:ℝ)]
  exact compare_of_only hF (norm_dir _) hk

private lemma only01 {z : ℂ} (h₂ : z ∉ F 2) (h₃ : z ∉ F 3) (h₄ : z ∉ F 4) : z ∈ only F {(0:Hue),1} := by
  intro i hi; fin_cases i <;> first | decide | contradiction

/-- The tangent to any projected D mark, on either oriented ray, is
    locally in the open region covered by the first pair. -/
lemma tangent_permitted (hF : IsFiveCover F) (H : Named F x) {m : ℝ} (hm : m ∈ project (pair F x 2 3))
    {v : ℂ} (hv : v ≠ 0) (he : dot (dir m) v = 0) : ∀ᶠ r in 𝓝[>] (0:ℝ), ray x v r ∈ only F {(0:Hue),1} := by
  have hgap := (compare_project hF hm).zero_fiber ((H.center 2).mpr (by decide)) ((H.center 3).mpr (by decide))
  have h₄ := (closed_phase hF 4).isOpen_compl.mem_nhds (show x ∉ F 4 from fun h => (H.center 4).mp h rfl)
  have tend : Tendsto (ray x v) (𝓝[>] (0:ℝ)) (𝓝 x) := (tendsto_ray x v).mono_left nhdsWithin_le_nhds
  filter_upwards [tend.eventually hgap,tend.eventually h₄,eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with r h₁ h₂ hr
  obtain ⟨hc,hd⟩ := h₁ (ray_ne hv (ne_of_gt hr)) (by simp only [ray,add_sub_cancel_left,dot_smul,he,mul_zero])
  exact only01 hc hd h₂

lemma tangent_only (hF : IsFiveCover F) (H : Named F x) {m : ℝ} (hm : m ∈ project (pair F x 2 3))
    {v : ℂ} (hv : v ≠ 0) (he : dot (dir m) v = 0) : ∀ᶠ r in 𝓝[>] (0:ℝ), ray x v r ∈ interior (F 0 ∪ F 1) :=
  (tangent_permitted hF H hm hv he).mono fun _ h => only_subset_interior_pair hF _ _ h

/-- On the tangent axis of a D mark, the two opposite exclusive labels
    are 0 and 1, in one of the two possible orders. -/
theorem opposite_tangents (hF : IsFiveCover F) (H : Named F x) {d : ℝ} (hd : d ∈ project (pair F x 2 3)) :
    let v := dir d * I
    (Pure (F 0) (F 1) x v ∧ Pure (F 1) (F 0) x (-v)) ∨
      (Pure (F 1) (F 0) x v ∧ Pure (F 0) (F 1) x (-v)) := by
  obtain ⟨n,hn,hp⟩ := (dense_skew (dir_ne_zero d)).exists_mem_open (open_pair hF x 0 1) H.Pne
  change det (dir n) (dir d) ≠ 0 at hn
  have hc := compare_of_only hF (norm_dir n) hp
  have vne := mul_ne_zero (dir_ne_zero d) I_ne_zero
  apply hc.opposite_tests (dir_ne_zero n) (by simpa only [dot_perp_det,neg_ne_zero] using hn)
      (closed_phase hF _) (closed_phase hF _)
  · rw [hF.1]; exact (H.center 0).mpr (by decide)
  · rw [hF.1]; exact (H.center 1).mpr (by decide)
  · exact tangent_only hF H hd vne (dot_perp _)
  · exact tangent_only hF H hd (neg_ne_zero.mpr vne) (by simp only [dot_neg_right,dot_perp,neg_zero])

/-- Oriented strict halfplane separation, apart from the common center. -/
def Sides (A B : Set ℂ) (x n : ℂ) : Prop := ∀ᶠ z in 𝓝 x, z ≠ x →
  (z ∈ A → 0 < dot n (z-x)) ∧ (z ∈ B → dot n (z-x) < 0)

private lemma sides_of_opposite {A B : Set ℂ} {n v : ℂ} (h : Compare A B x n) (ha : x ∈ A) (hb : x ∈ B)
    (hv : dot n v ≠ 0) (hp : Pure A B x v) (hm : Pure B A x (-v)) : Sides A B x n ∨ Sides B A x n := by
  rcases lt_or_gt_of_ne hv with hn | hn
  · exact Or.inr (h.symm.split (v:=-v) (by simpa only [dot_neg_right,neg_pos] using hn) hb ha hm (by simpa using hp))
  · exact Or.inl (h.split hn ha hb hp hm)

/-- Every individual P normal separates the two central supports in strict
    opposite halfplanes locally. Its orientation is determined via any
    nonparallel D tangent axis. -/
theorem halfplanes_at_P (hF : IsFiveCover F) (H : Named F x) {p : ℝ} (hp : p ∈ project (pair F x 0 1)) :
    Sides (F 0) (F 1) x (dir p) ∨ Sides (F 1) (F 0) x (dir p) := by
  obtain ⟨d,hs,hd⟩ := (dense_skew (dir_ne_zero p)).exists_mem_open (open_pair hF x 2 3) H.Dne
  have hv : dot (dir p) (dir d*I) ≠ 0 := by
    change det (dir d) (dir p) ≠ 0 at hs
    simpa only [dot_perp_det,det_swap (dir d) (dir p),neg_neg] using hs
  have ha := (H.center 0).mpr (by decide)
  have hb := (H.center 1).mpr (by decide)
  have h := compare_project hF hp
  rcases opposite_tangents hF H (mem_project hd) with ⟨hpp,hpm⟩ | ⟨hpp,hpm⟩
  · exact sides_of_opposite h ha hb hv hpp hpm
  · exact (sides_of_opposite h.symm hb ha hv hpp hpm).symm

lemma project_disjoint (hF : IsFiveCover F) (H : Named F x) : Disjoint (project (pair F x 0 1)) (project (pair F x 2 3)) := by
  apply Set.disjoint_left.mpr
  intro m hp hd
  have ha := (H.center 0).mpr (by decide)
  have hb := (H.center 1).mpr (by decide)
  have hgap := (compare_project hF hp).zero_fiber ha hb
  let v := dir m * I
  have hv : v ≠ 0 := mul_ne_zero (dir_ne_zero _) I_ne_zero
  have ht := tangent_only hF H hd hv (dot_perp _)
  have hg := ((tendsto_ray x v).eventually hgap).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨r,hr,h,hr'⟩ := (ht.and (hg.and (eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)))).exists
  have h₁ := h (ray_ne hv (ne_of_gt hr')) (by simp only [ray,add_sub_cancel_left,dot_smul,v,dot_perp,mul_zero])
  exact (interior_subset hr : _ ∈ F 0 ∪ F 1).elim h₁.1 h₁.2

/-- Ordered-triple test on one cut chart, with a fixed orientation of its
    test axis. The choice of which color is `A` is immaterial. -/
private lemma not_between {A B : Set ℂ} {c l m r : ℝ} (ha : x ∈ A) (hb : x ∈ B)
    (hl : Compare A B x (dir l)) (hr : Compare A B x (dir r)) (hcl : c < l) (hlm : l < m)
    (hmr : m < r) (hrc : r < c+3) (hp : Pure A B x (dir c*I)) (hn : Pure B A x (-(dir c*I)))
    (hcan : ∀ᶠ s in 𝓝[>] (0:ℝ), ray x (dir m*I) s ∈ interior (A ∪ B)) : False := by
  have hl' := hl.split (dot_turn_pos hcl (by linarith)) ha hb hp hn
  have hr' := hr.split (dot_turn_pos (by linarith) hrc) ha hb hp hn
  have hS := ((tendsto_ray x (dir m*I)).eventually (hl'.and hr')).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨s,hAB,⟨h₁,h₂⟩,hs⟩ := (hcan.and (hS.and (eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)))).exists
  have hs' : 0 < s := hs
  have hne := ray_ne (x:=x) (mul_ne_zero (dir_ne_zero m) I_ne_zero) hs'.ne'
  rcases (interior_subset hAB : _ ∈ A ∪ B) with hA | hB
  · have hz := (h₁ hne).1 hA
    simp only [ray,add_sub_cancel_left,dot_smul] at hz
    exact (mul_neg_of_pos_of_neg hs' (dot_turn_neg hlm (by linarith))).not_gt hz
  · have hz := (h₂ hne).2 hB
    simp only [ray,add_sub_cancel_left,dot_smul] at hz
    exact (mul_pos hs' (dot_turn_pos hmr (by linarith))).not_gt hz

/-- The projected pair types do not interleave. -/
theorem no_between_on_cut (hF : IsFiveCover F) (H : Named F x) {c : ℝ} (hc : c ∈ project (pair F x 2 3))
    {l r : ℝ} (hl : l ∈ project (pair F x 0 1) ∩ Ico c (c+3)) (hr : r ∈ project (pair F x 0 1) ∩ Ico c (c+3))
    {m : ℝ} (hm : m ∈ project (pair F x 2 3)) (hlm : l < m) (hmr : m < r) : False := by
  have hcl : c < l := lt_of_le_of_ne hl.2.1 (fun he => (Set.disjoint_left.mp (project_disjoint hF H)) hl.1 (he ▸ hc))
  have h₁ := compare_project hF hl.1
  have h₂ := compare_project hF hr.1
  have hcan := tangent_only hF H hm (mul_ne_zero (dir_ne_zero m) I_ne_zero) (dot_perp _)
  have ha := (H.center 0).mpr (by decide)
  have hb := (H.center 1).mpr (by decide)
  rcases opposite_tangents hF H hc with ⟨hp,hn⟩ | ⟨hp,hn⟩
  · exact not_between ha hb h₁ h₂ hcl hlm hmr hr.2.2 hp hn hcan
  · exact not_between hb ha h₁.symm h₂.symm hcl hlm hmr hr.2.2 hp hn (union_comm (F 0) (F 1) ▸ hcan)

/-- A matching induces exactly the complementary projective arcs forbidden
    by the angular theorem. Geometry proves the cut and the width. -/
theorem separated_coloring (hF : IsFiveCover F) (H : Named F x) (hT : NoTripleArcAt F x) :
    ∃ u a, 0 ≤ a ∧ a ≤ 3 ∧ Angular.Separated (coloring hF H hT) u a := by
  obtain ⟨c,hc⟩ := H.Dne
  obtain ⟨u,a,h₁,h₂,hP,hD⟩ := separated_lifts H.Pne c (D:=pair F x 2 3)
    (fun _ hl _ hr _ hm => no_between_on_cut hF H (mem_project hc) hl hr hm)
  exact ⟨u,a,h₁,h₂,Angular.separated_of_closed_lifts _ _ _ hP hD⟩

end
end HNSix.MatchGeom
