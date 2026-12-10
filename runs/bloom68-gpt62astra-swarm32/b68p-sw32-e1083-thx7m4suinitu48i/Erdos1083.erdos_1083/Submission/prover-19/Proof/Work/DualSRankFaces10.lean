import Submission.Proof.Work.DualSTriRay10

/-!
# Vertices and rank descent in arbitrary finite hyperplane arrangements

`faceRank F x` measures the span of the active normals, not the number of active
indices. A full-rank point is determined by some `d` of its active rows, even if many
more rows vanish there. `rankVertices F` enumerates these points by such subfamilies.

In a bounded weak face, `face_step_rank` increases rank by following a nonzero tangent
ray to a new equality. Iterating gives `exists_incident_rank_vertex`.
-/

namespace Erdos1083.DualSimplex10.Upstream.Cut20

open Set Module
open scoped Finset

noncomputable section

variable {ι : Type*} {d : ℕ} (F : ι → Form d)


def normalSpan (s : Finset ι) : Submodule ℝ (E d) :=
  Submodule.span ℝ ((fun i => (F i).1) '' (s : Set ι))

theorem normalSpan_mono {s r : Finset ι} (h : s ⊆ r) : normalSpan F s ≤ normalSpan F r :=
  Submodule.span_mono (image_mono h)


private theorem normalSpan_le_ker {s : Finset ι} {w : E d}
    (h : ∀ i ∈ s, dotProduct (F i).1 w = 0) :
    normalSpan F s ≤ LinearMap.ker ((dotProductBilin ℝ ℝ).flip w) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact h i hi

variable [Fintype ι]


def activeNormals (x : E d) : Submodule ℝ (E d) := normalSpan F (act F x)


def faceRank (x : E d) : ℕ := finrank ℝ (activeNormals F x)

theorem normal_mem_activeNormals {x : E d} {i : ι} (hi : i ∈ act F x) :
    (F i).1 ∈ activeNormals F x := Submodule.subset_span ⟨i, hi, rfl⟩

theorem faceRank_le (x : E d) : faceRank F x ≤ d :=
  (activeNormals F x).finrank_le.trans_eq (by simp [E])

theorem activeNormals_eq_top_iff (x : E d) : activeNormals F x = ⊤ ↔ faceRank F x = d := by
  constructor
  · intro h
    rw [faceRank, h, finrank_top]
    simp [E]
  · intro h
    exact Submodule.eq_top_of_finrank_eq (h.trans (by simp [E]))






theorem exists_active_basis (x : E d) :
    ∃ s : Finset ι, s ⊆ act F x ∧ s.card = faceRank F x ∧
      LinearIndependent ℝ (fun i : s => (F i).1) ∧ normalSpan F s = activeNormals F x := by
  classical
  let a := fun i => (F i).1
  obtain ⟨b, hb, -, hsp, hli⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℝ a)
    (Set.empty_subset (act F x : Set ι))
  have he : Submodule.span ℝ (a '' b) = activeNormals F x :=
    le_antisymm (Submodule.span_mono (image_mono hb)) (Submodule.span_le.mpr hsp)
  refine ⟨b.toFinset, fun i hi => hb (Set.mem_toFinset.mp hi), ?_, ?_, ?_⟩
  · rw [faceRank, ← he, image_eq_range, finrank_span_eq_card hli.linearIndependent,
      Set.toFinset_card]
  · change LinearIndepOn ℝ a (b.toFinset : Set ι)
    simpa using hli
  · simpa [normalSpan, a] using he


theorem eq_of_spanning_active_rows {s : Finset ι} {x y : E d} (hspan : normalSpan F s = ⊤)
    (hx : s ⊆ act F x) (hy : s ⊆ act F y) : x = y := by
  have hker := normalSpan_le_ker F (s := s) (w := x - y) (by
    intro i hi
    have h₁ := mem_act.mp (hx hi)
    have h₂ := mem_act.mp (hy hi)
    rw [dotProduct_sub]
    unfold eval at h₁ h₂
    linarith)
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (hker (hspan ▸ Submodule.mem_top)))
















def rankVertices : Finset (E d) := by
  classical
  let meets (s : Finset ι) := normalSpan F s = ⊤ ∧ ∃ x, s ⊆ act F x
  exact (((Finset.univ : Finset ι).powersetCard d).subtype meets).image (fun s => s.2.2.choose)

theorem card_rankVertices : (rankVertices F).card ≤ (Fintype.card ι).choose d := by
  classical
  unfold rankVertices
  apply (Finset.card_image_le ..).trans
  rw [Finset.card_subtype]
  exact (Finset.card_filter_le ..).trans_eq (by simp)

@[simp] theorem mem_rankVertices (x : E d) : x ∈ rankVertices F ↔ faceRank F x = d := by
  classical
  unfold rankVertices
  constructor
  · rintro h
    obtain ⟨⟨s, hs, hex⟩, _, rfl⟩ := Finset.mem_image.mp h
    apply (activeNormals_eq_top_iff F _).mp
    apply top_unique
    calc
      ⊤ = normalSpan F s := hs.symm
      _ ≤ _ := normalSpan_mono F hex.choose_spec
  · intro hx
    obtain ⟨s, hsub, hcard, _, hspan⟩ := exists_active_basis F x
    have hs := hspan.trans ((activeNormals_eq_top_iff F x).mpr hx)
    have hex : ∃ z : E d, s ⊆ act F z := ⟨x, hsub⟩
    exact Finset.mem_image.mpr ⟨⟨s, hs, hex⟩, Finset.mem_subtype.mpr
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard.trans hx⟩),
      eq_of_spanning_active_rows F hs hex.choose_spec hsub⟩





theorem exists_tangent_of_faceRank_lt (x : E d) (hx : faceRank F x < d) :
    ∃ w : E d, w ≠ 0 ∧ ∀ i ∈ act F x, dotProduct (F i).1 w = 0 := by
  have hproper : activeNormals F x < ⊤ :=
    lt_top_iff_ne_top.mpr (fun he => hx.ne ((activeNormals_eq_top_iff F x).mp he))
  obtain ⟨L, hL, hker⟩ := (activeNormals F x).exists_le_ker_of_lt_top hproper
  obtain ⟨w, rfl⟩ := (dotProductEquiv ℝ (Fin d)).surjective L
  refine ⟨w, fun hw => hL (by simp [hw]), fun i hi => ?_⟩
  rw [dotProduct_comm]
  exact hker (normal_mem_activeNormals F hi)



theorem face_step_rank_witness (x w : E d)
    (hbdd : Bornology.IsBounded (faceRegion F (code F x))) (hw : w ≠ 0)
    (hker : ∀ i ∈ act F x, dotProduct (F i).1 w = 0) :
    ∃ t : ℝ, 0 < t ∧ Subface (code F (x + t • w)) (code F x) ∧
      (∃ i ∈ act F (x + t • w), i ∉ act F x ∧ dotProduct (F i).1 w ≠ 0) ∧
      faceRank F x < faceRank F (x + t • w) := by
  obtain ⟨t, ht, hs, ha⟩ := exists_face_step F x w hbdd hw hker
  obtain ⟨i, hiy, hix⟩ := Finset.exists_of_ssubset ha
  have hdot : dotProduct (F i).1 w ≠ 0 := by
    intro hz
    apply hix
    apply mem_act.mpr
    simpa only [eval_ray, hz, mul_zero, add_zero] using mem_act.mp hiy
  have hlt : activeNormals F x < activeNormals F (x + t • w) := by
    refine lt_of_le_not_ge (normalSpan_mono F (act_subset hs)) ?_
    intro hyx
    exact hdot (normalSpan_le_ker F hker (hyx (normal_mem_activeNormals F hiy)))
  exact ⟨t, ht, hs, ⟨i, hiy, hix, hdot⟩, Submodule.finrank_lt_finrank_of_lt hlt⟩


theorem face_step_rank (x w : E d)
    (hbdd : Bornology.IsBounded (faceRegion F (code F x))) (hw : w ≠ 0)
    (hker : ∀ i ∈ act F x, dotProduct (F i).1 w = 0) :
    ∃ t : ℝ, 0 < t ∧ Subface (code F (x + t • w)) (code F x) ∧
      faceRank F x < faceRank F (x + t • w) := by
  obtain ⟨t, ht, hs, _, hr⟩ := face_step_rank_witness F x w hbdd hw hker
  exact ⟨t, ht, hs, hr⟩

omit [Fintype ι] in
private theorem bounded_subface {u v : ι → SignType} (h : Subface u v)
    (hb : Bornology.IsBounded (faceRegion F v)) : Bornology.IsBounded (faceRegion F u) :=
  hb.subset fun _ hz => (show Subface _ u from hz).trans h


theorem exists_incident_rank_vertex (x : E d)
    (hbdd : Bornology.IsBounded (faceRegion F (code F x))) :
    ∃ v : E d, faceRank F v = d ∧ Subface (code F v) (code F x) := by
  by_cases hx : faceRank F x = d
  · exact ⟨x, hx, Subface.refl _⟩
  obtain ⟨w, hw, hker⟩ := exists_tangent_of_faceRank_lt F x ((faceRank_le F x).lt_of_ne hx)
  obtain ⟨t, _, hs, hr⟩ := face_step_rank F x w hbdd hw hker
  obtain ⟨v, hv, hsub⟩ := exists_incident_rank_vertex (x + t • w) (bounded_subface F hs hbdd)
  exact ⟨v, hv, hsub.trans hs⟩
termination_by d - faceRank F x
decreasing_by have := faceRank_le F (x + t • w); omega







end

end Erdos1083.DualSimplex10.Upstream.Cut20
