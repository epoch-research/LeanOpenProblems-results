import Submission.WittStereographic

/-! # Simultaneous Witt coordinates for an actual finite spherical cloud

A single orthogonal change of the physical frame puts every pair in `P × P` into the
open Witt chart, even using the same change on the two endpoints, if `P` contains no
antipodal pair. The induced affine chart is injective and preserves exactly the
chord-congruence relation on the finite data.
-/

namespace Erdos1083.SphericalCoordinates

open scoped RealInnerProductSpace BigOperators
open WittStereographic

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Frame (d : ℕ) := E (d+1) ≃ₗᵢ[ℝ] E (d+1)

variable {d : ℕ}

/-- The ordinary symmetric dot product on undressed real coordinate tuples. -/
noncomputable def B (d : ℕ) : LinearMap.BilinForm ℝ (V d) :=
  let L := (WithLp.linearEquiv 2 ℝ (V d)).symm.toLinearMap
  LinearMap.BilinForm.comp (innerₗ (E d)) L L

@[simp] theorem B_apply (x y : V d) : B d x y = ∑ j, x j * y j := by
  change ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫ = _
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem B_symm (d : ℕ) : (B d).IsSymm := ⟨fun x y => by simp [mul_comm]⟩

/-- Separate one coordinate from an ordinary Euclidean vector. -/
noncomputable def split (d : ℕ) : E (d+1) ≃ₗ[ℝ] ℝ × V d where
  toFun x := (x 0, fun j => x j.succ)
  invFun p := WithLp.toLp 2 (Fin.cons p.1 p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext j; cases j using Fin.cases <;> rfl
  right_inv p := by exact Prod.ext rfl (funext fun _ => rfl)

noncomputable def frameSplit (R : Frame d) : E (d+1) ≃ₗ[ℝ] ℝ × V d :=
  R.toLinearEquiv.trans (split d)

theorem dot_frame (R : Frame d) (x y : E (d+1)) :
    dot (B d) (frameSplit R x) (frameSplit R y) = ⟪x,y⟫ := by
  rw [← R.inner_map_map x y]
  simp only [dot, B_apply]
  change (R x) 0 * (R y) 0 + (∑ j : Fin d, (R x) j.succ * (R y) j.succ) = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  simp [mul_comm]

/-- Simultaneous normalized chart-open frame: `x₀≠0` for all test vectors. -/
theorem exists_frame_avoiding (T : Finset (E (d+1))) (ht : ∀ x ∈ T, x ≠ 0) :
    ∃ R : Frame d, ∀ x ∈ T, (R x) 0 ≠ 0 := by
  classical
  let e : E (d+1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  let U := insert e T
  have hu (u : U) : (u : E (d+1)) ≠ 0 := by
    obtain h | h := Finset.mem_insert.mp u.2
    · rw [h]; intro hh; simp [hh] at he
    · exact ht _ h
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun u : U => innerₗ (E (d+1)) (u : E (d+1)))
    (fun u => ⟨u, inner_self_ne_zero.mpr (hu u)⟩)
  have hn : v ≠ 0 := by
    have h := hv ⟨e, Finset.mem_insert_self _ _⟩
    rintro rfl
    simp at h
  let u := ‖v‖⁻¹ • v
  have huv : ‖u‖ = 1 := by simp [u, norm_smul, hn]
  let R := (ℝ ∙ (u-e))ᗮ.reflection
  have hre : R u = e := Submodule.reflection_sub (huv.trans he.symm)
  use R
  intro x hx
  have hh := R.inner_map_map u x
  rw [hre, EuclideanSpace.inner_single_left] at hh
  have hc : ⟪x,v⟫ ≠ 0 := hv ⟨x, Finset.mem_insert_of_mem hx⟩
  have : ⟪u,x⟫ ≠ 0 := by change ⟪‖v‖⁻¹ • v,x⟫ ≠ 0; rw [real_inner_smul_left, real_inner_comm]; exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn)) hc
  simpa using hh.trans_ne this

/-- No projective identification on `P`: in particular it has no antipodal pair. -/
def NoAntipodes (P : Finset (E (d+1))) : Prop := ∀ x ∈ P, -x ∉ P

/-- All physical vertices of `P` lie on the unit sphere. -/
def UnitCloud (P : Finset (E (d+1))) : Prop := ∀ x ∈ P, ‖x‖ = 1

/-- Choose an open hemisphere retaining at least half the input cloud. -/
theorem antipodal_slice {P : Finset (E (d+1))} (hp : UnitCloud P) :
    ∃ Q ⊆ P, P.card ≤ 2 * Q.card ∧ NoAntipodes Q := by
  classical
  obtain ⟨R,hR⟩ := exists_frame_avoiding P (by
    intro x hx hh; simpa [hh] using hp x hx)
  let f := fun x : E (d+1) => (R x) 0
  let A := P.filter (fun x => 0 < f x)
  let C := P.filter (fun x => ¬ 0 < f x)
  have hc : A.card + C.card = P.card := Finset.card_filter_add_card_filter_not _
  have hn (x : E (d+1)) : f (-x) = - f x := by simp [f]
  by_cases h : C.card ≤ A.card
  · refine ⟨A, Finset.filter_subset _ _, by omega, ?_⟩
    intro x hx hnx
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hnx).2
    dsimp only at h1 h2
    rw [hn] at h2
    linarith
  · refine ⟨C, Finset.filter_subset _ _, by omega, ?_⟩
    intro x hx hnx
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hnx).2
    dsimp only at h1 h2
    rw [hn] at h2
    exact hR x (Finset.mem_filter.mp hx).1 (by change f x = 0; linarith)

/-- The homogeneous spherical label of a source--target match. -/
noncomputable def label (R : Frame d) (x : E (d+1) × E (d+1)) : HomPair ℝ (V d) :=
  (frameSplit R x.1, frameSplit R x.2)

/-- The ordinary projective patch and the simultaneous pair-chart open on `P`. -/
structure Good (R : Frame d) (P : Finset (E (d+1))) : Prop where
  site : ∀ x ∈ P, (R x) 0 ≠ 0
  pair : ∀ x ∈ P, ∀ y ∈ P, weight (label R (x,y)) ≠ 0

theorem exists_good (P : Finset (E (d+1))) (hp : UnitCloud P) (hn : NoAntipodes P) :
    ∃ R : Frame d, Good R P := by
  classical
  let S := (P ×ˢ P).image fun (z : E (d+1) × E (d+1)) => z.1 + z.2
  obtain ⟨R, hr⟩ := exists_frame_avoiding (P ∪ S) (by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · intro hh; simpa [hh] using hp z h
    · obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      intro he
      exact hn a ha ((neg_eq_iff_add_eq_zero.mpr he).symm ▸ hb))
  refine ⟨R, ⟨fun x hx => hr _ (Finset.mem_union_left _ hx), ?_⟩⟩
  intro x hx y hy
  have h := hr (x+y) (Finset.mem_union_right P (Finset.mem_image.mpr
    ⟨(x,y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩))
  change (R x) 0 + (R y) 0 ≠ 0
  simpa using h

/-- A normalized affine Witt label with `2d` real coordinates. -/
noncomputable def affine (R : Frame d) (z : E (d+1) × E (d+1)) : V d × V d :=
  chart (label R z)

theorem label_null {P : Finset (E (d+1))} (hp : UnitCloud P) (R : Frame d)
    {z : E (d+1) × E (d+1)} (hz : z ∈ P ×ˢ P) :
    compactPair (B d) (label R z) (label R z) = 0 := by
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
  simp [compactPair, label, dot_frame, hp _ ha, hp _ hb]

theorem physical_eq_of_scaled {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {x y : E (d+1)} (hx : x ∈ P) (hy : y ∈ P) {a : ℝ} (he : x = a • y) : x = y := by
  have h : |a| = 1 := by simpa [he, norm_smul, hp _ hy] using hp x hx
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with ha | ha
  · simpa [ha] using he
  · have he' : x = -y := by simpa [ha] using he
    exact (hn y hy (he' ▸ hx)).elim

theorem affine_injOn {P : Finset (E (d+1))} (hp : UnitCloud P) (hn : NoAntipodes P)
    {R : Frame d} (hg : Good R P) : Set.InjOn (affine R) (P ×ˢ P : Finset _) := by
  intro p hp' q hq' he
  obtain ⟨hpa,hpb⟩ := Finset.mem_product.mp hp'
  obtain ⟨hqa,hqb⟩ := Finset.mem_product.mp hq'
  have wp := hg.pair _ hpa _ hpb
  have wq := hg.pair _ hqa _ hqb
  have h := congrArg (lift (B d)) he
  change lift (B d) (chart _) = lift (B d) (chart _) at h
  rw [lift_chart _ (label_null hp R hp') wp, lift_chart _ (label_null hp R hq') wq] at h
  have h' := congrArg (fun t : HomPair ℝ (V d) => weight (label R p) • t) h
  simp only [smul_smul, mul_inv_cancel₀ wp, one_smul] at h'
  apply Prod.ext
  · apply physical_eq_of_scaled hp hn hpa hqa
    apply (frameSplit R).injective
    simpa [label] using congrArg Prod.fst h'
  · apply physical_eq_of_scaled hp hn hpb hqb
    apply (frameSplit R).injective
    simpa [label] using congrArg Prod.snd h'

theorem chord_iff_null {P : Finset (E (d+1))} (hp : UnitCloud P)
    {R : Frame d} (hg : Good R P) {p q : E (d+1) × E (d+1)}
    (hp' : p ∈ P ×ˢ P) (hq' : q ∈ P ×ˢ P) :
    dist p.1 q.1 = dist p.2 q.2 ↔ flatQuad (B d) (affine R p - affine R q) = 0 := by
  obtain ⟨hpa,hpb⟩ := Finset.mem_product.mp hp'
  obtain ⟨hqa,hqb⟩ := Finset.mem_product.mp hq'
  rw [affine, affine, ← compactPair_zero_iff_flatQuad_sub _ (B_symm d)
    (label_null hp R hp') (label_null hp R hq') (hg.pair _ hpa _ hpb) (hg.pair _ hqa _ hqb)]
  have h1 := norm_sub_sq_real p.1 q.1
  have h2 := norm_sub_sq_real p.2 q.2
  simp only [hp _ hpa, hp _ hpb, hp _ hqa, hp _ hqb, one_pow] at h1 h2
  simp only [compactPair, label, dot_frame, dist_eq_norm]
  constructor
  · intro he; rw [he] at h1; linarith
  · intro he; nlinarith [norm_nonneg (p.1-q.1), norm_nonneg (p.2-q.2)]

end Erdos1083.SphericalCoordinates
