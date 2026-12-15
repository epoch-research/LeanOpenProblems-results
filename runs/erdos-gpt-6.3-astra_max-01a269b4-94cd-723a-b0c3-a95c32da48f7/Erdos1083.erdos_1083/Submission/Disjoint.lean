import Submission.Free
import Submission.Copy

/-! # Linear disjointness from additivity of transcendence rank

Starting from a row `x` annihilated by a putative relation, we construct rows
which restrict to the standard basis on successively larger sets of columns.
Each step uses at most one fresh copy over the field of coefficients.

`free_linear` is the algebraically closed case. `free_linear_of_perfect_base`
and `free_linear_of_perfect` use the same argument in the algebraic closure,
with Galois descent for a perfect base or ambient field, respectively.
-/

namespace Erdos1083

namespace FreeLinear

variable {K I : Type} [Field K] [Fintype I]
variable {F G : Subfield K} {s t u : Finset K}

/-- The algebraic elements over `F` fixed by all embeddings over `G` belong to `F`.
This condition also lets us work in an algebraic closure of the original field. -/
def Movable (F G : Subfield K) : Prop :=
  ∀ a ∈ acl F, a ∉ F → ∃ σ : K →+* K, (∀ b ∈ G, σ b = b) ∧ σ a ≠ a

theorem map_fixed {σ : K →+* K} (hσ : ∀ a ∈ F, σ a = a) : F.map σ = F := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Subfield.mem_map.mp hx
    rwa [hσ a ha]
  · exact fun hx ↦ Subfield.mem_map.mpr ⟨x, hx, hσ x hx⟩

open scoped Classical in
private theorem mem_adj_image {σ : K →+* K} (hσ : ∀ a ∈ F, σ a = a) {a : K}
    (ha : a ∈ adj F u) : σ a ∈ adj F (u.image σ) := by
  simpa only [adj_map, map_fixed hσ] using (Subfield.map_mem_map σ).mpr ha

open scoped Classical in
/-- Move one specified non-base element, preserving freeness even for the
union of the old and new generators. A preliminary embedding handles algebraic
`a`; freshening over the algebraic closure of `adj F t` preserves that move. -/
private theorem move [IsAlgClosed K] [Uncountable K] (hc : Countable F)
    (hf : Movable F (adj F t)) (h : Free F u t) {a : K} (ha : a ∈ adj F u) (hna : a ∉ F) :
    ∃ τ : K →+* K, (∀ b ∈ adj F t, τ b = b) ∧ τ a ≠ a ∧ Free F (u ∪ u.image τ) t := by
  let G := adj F t
  obtain ⟨σ, hσ, hne⟩ : ∃ σ : K →+* K, (∀ b ∈ G, σ b = b) ∧ (a ∈ acl F → σ a ≠ a) := by
    by_cases hal : a ∈ acl F
    · obtain ⟨σ, hσ, hne⟩ := hf a hal hna
      exact ⟨σ, hσ, fun _ ↦ hne⟩
    · exact ⟨RingHom.id K, fun _ _ ↦ rfl, fun h' ↦ (hal h').elim⟩
  obtain ⟨ρ, hρ, hr⟩ := fresh_copy (count_acl G (count_adj F hc t)) (u.image σ) u
  let τ := ρ.comp σ
  have hτ : ∀ b ∈ G, τ b = b := by
    intro b hb
    rw [RingHom.comp_apply, hσ b hb, hρ b (le_acl G hb)]
  have hτF : ∀ b ∈ F, τ b = b := fun b hb ↦ hτ b (le_adj F t hb)
  have hu : rk G u = rk F u := free_iff.mp h.symm
  have hs := rk_map σ G u
  rw [map_fixed hσ] at hs
  rw [Finset.image_image, rk_acl, hs, hu] at hr
  change rk (adj (acl G) u) (u.image τ) = rk F u at hr
  have ht := rk_map τ F u
  rw [map_fixed hτF] at ht
  have hle : rk F u + rk F (u.image τ) ≤ rk G (u ∪ u.image τ) := by
    rw [rk_union, ht, hu]
    exact Nat.add_le_add_left
      (hr.ge.trans (rk_anti (adj_mono (le_acl G) (Finset.Subset.refl u)) _)) _
  have hanti : rk G (u ∪ u.image τ) ≤ rk F (u ∪ u.image τ) := rk_anti (le_adj F t) _
  have hfree : Free F u (u.image τ) := (rk_subadd F _ _).antisymm (hle.trans hanti)
  refine ⟨τ, hτ, ?_, Free.symm (free_iff.mpr (hanti.antisymm ((rk_subadd F _ _).trans hle)))⟩
  intro heq
  have ha' := mem_adj_image hτF ha
  rw [heq] at ha'
  have hal := hfree.inter (le_acl _ ha) (le_acl _ ha')
  exact hne hal (ρ.injective (heq.trans (hρ a (acl_mono (le_adj F t) hal)).symm))

variable {z y w : I → K}

/-- A row over `F` satisfying the given relation. -/
private structure Row (z : I → K) (F : Subfield K) (y : I → K) : Prop where
  mem : ∀ i, y i ∈ F
  orth : z ⬝ᵥ y = 0

private theorem Row.mono (hy : Row z F y) (h : F ≤ G) : Row z G y :=
  ⟨fun i ↦ h (hy.mem i), hy.orth⟩

private theorem Row.sub (hy : Row z F y) (hw : Row z F w) : Row z F (y - w) :=
  ⟨fun i ↦ F.sub_mem (hy.mem i) (hw.mem i), by rw [dotProduct_sub, hy.orth, hw.orth, sub_zero]⟩

private theorem Row.smul (hy : Row z F y) {a : K} (ha : a ∈ F) : Row z F (a • y) :=
  ⟨fun i ↦ F.mul_mem ha (hy.mem i), by rw [dotProduct_smul, hy.orth, smul_zero]⟩

private theorem Row.sum {p : Finset I} {r : I → I → K} (hr : ∀ i ∈ p, Row z F (r i)) :
    Row z F (∑ i ∈ p, r i) := by
  constructor
  · intro j
    rw [Finset.sum_apply]
    exact F.sum_mem fun i hi ↦ (hr i hi).mem j
  · rw [dotProduct_sum]
    exact Finset.sum_eq_zero fun i hi ↦ (hr i hi).orth

open scoped Classical in
private theorem Row.map (hy : Row z (adj F u) y) (hz : ∀ i, z i ∈ adj F t)
    {σ : K →+* K} (hσ : ∀ b ∈ adj F t, σ b = b) : Row z (adj F (u.image σ)) (σ ∘ y) := by
  refine ⟨fun i ↦ mem_adj_image (fun b hb ↦ hσ b (le_adj F t hb)) (hy.mem i), ?_⟩
  have he : σ ∘ z = z := funext fun i ↦ hσ _ (hz i)
  have h := congrArg σ hy.orth
  rwa [σ.map_dotProduct, he, map_zero] at h

variable [IsAlgClosed K] [Uncountable K]

open scoped Classical in
/-- Find a row that vanishes on all pivot columns but is nonzero at `a`.
If the entries in column `a` are in the base, use the original independent
row. Otherwise a copy can change such an entry without changing the pivots. -/
private theorem new_row (hc : Countable F) (hf : Movable F (adj F t)) (h : Free F u t)
    {x : I → K} (hx : Row z (adj F u) x) (hi : LinearIndependent F x)
    (hz : ∀ i, z i ∈ adj F t) {p : Finset I} {a : I} (ha : a ∉ p) {r : I → I → K}
    (hr : ∀ i ∈ p, Row z (adj F u) (r i))
    (hδ : ∀ i ∈ p, ∀ j ∈ p, r i j = if j = i then 1 else 0) :
    ∃ v : Finset K, u ⊆ v ∧ Free F v t ∧ ∃ w, Row z (adj F v) w ∧
      w a ≠ 0 ∧ ∀ j ∈ p, w j = 0 := by
  by_cases hbase : ∀ i ∈ p, r i a ∈ F
  · refine ⟨u, Finset.Subset.refl u, h, x - ∑ i ∈ p, x i • r i,
      hx.sub (Row.sum fun i hi ↦ (hr i hi).smul (hx.mem i)), ?_, ?_⟩
    · intro h0
      apply hi.notMem_span_image (s := (p : Set I)) ha
      rw [Pi.sub_apply, Finset.sum_apply, sub_eq_zero] at h0
      rw [h0]
      refine Submodule.sum_mem _ fun i hi ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact Submodule.smul_mem _ (⟨_, hbase i hi⟩ : F) (Submodule.subset_span ⟨i, hi, rfl⟩)
    · intro j hj
      rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single_of_mem j hj]
      · simp [hδ j hj j hj]
      · intro i hi hij
        simp [hδ i hi j hj, Ne.symm hij]
  · push Not at hbase
    obtain ⟨i, hi, hni⟩ := hbase
    obtain ⟨σ, hσ, hmove, hfree⟩ := move hc hf h ((hr i hi).mem a) hni
    refine ⟨_, Finset.subset_union_left .., hfree, (σ ∘ r i) - r i, ?_,
      sub_ne_zero.mpr hmove, ?_⟩
    · exact (((hr i hi).map hz hσ).mono (adj_mono le_rfl (Finset.subset_union_right ..))).sub
        ((hr i hi).mono (adj_mono le_rfl (Finset.subset_union_left ..)))
    · intro j hj
      simp [hδ i hi j hj, apply_ite σ]

open scoped Classical in
private theorem pivots (hc : Countable F) (hf : Movable F (adj F t)) (h : Free F s t)
    {x : I → K} (hx : Row z (adj F s) x) (hi : LinearIndependent F x)
    (hz : ∀ i, z i ∈ adj F t) (p : Finset I) :
    ∃ u : Finset K, s ⊆ u ∧ Free F u t ∧ ∀ i ∈ p, ∃ y, Row z (adj F u) y ∧
      ∀ j ∈ p, y j = if j = i then 1 else 0 := by
  induction p using Finset.induction_on with
  | empty => exact ⟨s, Finset.Subset.refl s, h, by simp⟩
  | @insert a p ha ih =>
    obtain ⟨u, hu, ht, hy⟩ := ih
    choose! r hr hδ using hy
    obtain ⟨v, hv, hv', w, hw, hne, hw0⟩ :=
      new_row hc hf ht (hx.mono (adj_mono le_rfl hu)) hi hz ha hr hδ
    let l := (w a)⁻¹ • w
    have hl : Row z (adj F v) l := hw.smul ((adj F v).inv_mem (hw.mem a))
    have hl1 : l a = 1 := inv_mul_cancel₀ hne
    have hl0 : ∀ j ∈ p, l j = 0 := by
      intro j hj
      simp [l, hw0 j hj]
    refine ⟨v, hu.trans hv, hv', ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hip
    · refine ⟨l, hl, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [hl1]
      · simp [hl0 _ hj, ne_of_mem_of_not_mem hj ha]
    · have hr' := (hr i hip).mono (adj_mono le_rfl hv)
      refine ⟨r i - r i a • l, hr'.sub (hl.smul (hr'.mem a)), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [hl1, (ne_of_mem_of_not_mem hip ha).symm]
      · simp [hδ i hip j hj, hl0 _ hj]

theorem linear (hc : Countable F) (hf : Movable F (adj F t)) (h : Free F s t)
    {x : I → K} (hx : ∀ i, x i ∈ adj F s) (hi : LinearIndependent F x) :
    LinearIndependent (adj F t) x := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc' i
  let z : I → K := fun j ↦ c j
  have hrow : Row z (adj F s) x := ⟨hx, hc'⟩
  obtain ⟨_, _, _, hr⟩ := pivots hc hf h hrow hi (fun j ↦ (c j).2) Finset.univ
  obtain ⟨r, hr, hδ⟩ := hr i (Finset.mem_univ i)
  have hsing : r = Pi.single i 1 := by
    funext j
    rw [Pi.single_apply]
    exact hδ j (Finset.mem_univ j)
  apply Subtype.ext
  change z i = 0
  rw [← dotProduct_single_one z i, ← hsing, hr.orth]

end FreeLinear

/-- Free tuples over an algebraically closed base generate linearly disjoint fields. -/
theorem free_linear {K I : Type} [Field K] [IsAlgClosed K] [Uncountable K] [Fintype I]
    {F : Subfield K} (hc : Countable F) (hf : acl F = F) {s t : Finset K} (h : Free F s t)
    {x : I → K} (hx : ∀ i, x i ∈ adj F s) (hi : LinearIndependent F x) :
    LinearIndependent (adj F t) x := by
  refine FreeLinear.linear hc ?_ h hx hi
  intro a ha hna
  exact (hna (hf ▸ ha)).elim

namespace FreeLinear

variable {K L I : Type} [Field K] [Field L] [Fintype I] {F G : Subfield K}

private def scalar (φ : K →+* L) (F : Subfield K) : F →+* F.map φ :=
  (φ.comp F.subtype).codRestrict (F.map φ) (fun x ↦ (Subfield.map_mem_map φ).mpr x.2)

theorem scalar_surj (φ : K →+* L) (F : Subfield K) : Function.Surjective (scalar φ F) := by
  intro y
  obtain ⟨x, hx, he⟩ := Subfield.mem_map.mp y.2
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

private theorem linear_map_iff (φ : K →+* L) {x : I → K} :
    LinearIndependent (F.map φ) (φ ∘ x) ↔ LinearIndependent F x := by
  constructor
  · simp only [Fintype.linearIndependent_iff]
    intro h c he i
    apply (scalar φ F).injective
    rw [map_zero]
    apply h (scalar φ F ∘ c)
    have he' := congrArg φ he
    simp only [Subfield.smul_def, smul_eq_mul, map_sum, map_mul, map_zero] at he'
    exact he'
  · intro h
    exact h.map_of_surjective_injective (scalar φ F) φ.toAddMonoidHom (scalar_surj φ F)
      (fun _ h0 ↦ φ.injective (h0.trans φ.map_zero.symm)) (fun a b ↦ φ.map_mul a b)

/-- Work over the perfect closure of `K` to get a Galois extension. An element
fixed by this group and algebraic over the image of `F` has some Frobenius
power in that image, hence belongs to the image by perfection of `F`. -/
theorem movable_map [Algebra K L] [IsAlgClosure K L] [IsAlgClosed L]
    [PerfectField F] (hf : acl F = F) :
    Movable (F.map (algebraMap K L)) (G.map (algebraMap K L)) := by
  classical
  let P := perfectClosure K L
  have : IsGalois P L := IsGalois.mk
  intro a ha hna
  by_contra h
  have hfix : ∀ σ : L ≃ₐ[P] L, σ a = a := by
    intro σ
    by_contra hσ
    apply h
    refine ⟨σ.toAlgHom.toRingHom, ?_, hσ⟩
    intro b hb
    obtain ⟨x, _, rfl⟩ := Subfield.mem_map.mp hb
    exact σ.commutes (algebraMap K P x)
  obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed a).mpr hfix
  let φ := algebraMap K L
  let q := ringExpChar K
  have : ExpChar L q := expChar_of_injective_algebraMap φ.injective q
  obtain ⟨n, c, hc⟩ := mem_perfectClosure_iff.mp b.2
  have hc' : φ c ∈ acl (F.map φ) := hc.symm ▸ (acl (F.map φ)).pow_mem ha (q ^ n)
  have hr : rk (F.map φ) (({c} : Finset K).image φ) = 0 := rk_zero.mpr (by simpa using hc')
  rw [rk_map] at hr
  have hcf : c ∈ F := hf ▸ rk_zero.mp hr c (Finset.mem_singleton_self _)
  obtain ⟨d, hd⟩ := (bijective_iterateFrobenius F q n).2 ⟨c, hcf⟩
  have he : (d : K) ^ q ^ n = c := congrArg Subtype.val hd
  apply hna
  refine Subfield.mem_map.mpr ⟨d, d.2, (iterateFrobenius L q n).injective ?_⟩
  rw [iterateFrobenius_def, ← map_pow, he]
  exact hc

end FreeLinear

open FreeLinear in
/-- The ambient field need not be algebraically closed, provided the relatively
algebraically closed base is perfect. -/
theorem free_linear_of_perfect_base {K I : Type} [Field K] [Uncountable K] [Fintype I]
    {F : Subfield K} [PerfectField F] (hc : Countable F) (hf : acl F = F) {s t : Finset K}
    (h : Free F s t) {x : I → K} (hx : ∀ i, x i ∈ adj F s) (hi : LinearIndependent F x) :
    LinearIndependent (adj F t) x := by
  classical
  let L := AlgebraicClosure K
  let φ := algebraMap K L
  have : Uncountable L := φ.injective.uncountable
  have hcf : Countable (F.map φ) := (scalar_surj φ F).countable
  have hmove : Movable (F.map φ) (adj (F.map φ) (t.image φ)) := by
    rw [← adj_map]
    exact movable_map hf
  rw [← linear_map_iff φ, adj_map]
  refine linear hcf hmove (h.map φ) ?_ ((linear_map_iff φ).mpr hi)
  intro i
  rw [← adj_map]
  exact (Subfield.map_mem_map φ).mpr (hx i)

/-- In particular this applies in a perfect ambient field, including all fields
of characteristic zero (e.g. real closed fields). -/
theorem free_linear_of_perfect {K I : Type} [Field K] [PerfectField K] [Uncountable K] [Fintype I]
    {F : Subfield K} (hc : Countable F) (hf : acl F = F) {s t : Finset K} (h : Free F s t)
    {x : I → K} (hx : ∀ i, x i ∈ adj F s) (hi : LinearIndependent F x) :
    LinearIndependent (adj F t) x := by
  have : PerfectField F := by
    apply perfectField_of_perfectClosure_eq_bot F K
    refine bot_unique fun a ha ↦ IntermediateField.mem_bot.mpr ?_
    have ha' : a ∈ acl F := le_algebraicClosure F K (perfectClosure F K) ha
    exact ⟨⟨a, hf ▸ ha'⟩, rfl⟩
  exact free_linear_of_perfect_base hc hf h hx hi

end Erdos1083
