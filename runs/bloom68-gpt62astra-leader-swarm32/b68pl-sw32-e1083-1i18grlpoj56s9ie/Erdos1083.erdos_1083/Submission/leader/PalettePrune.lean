import Submission.ProjectivePrune

/-! # Pruning bounds from the observed distance palette

A pin on a line or a great circle has at most two sites at any given nonzero
distance. Combining this with projection and the incidence tail yields ordered
pair deletion bounds with no line-occupancy hypothesis.
-/
namespace Erdos1083.PalettePrune
open Finset Classical Erdos1083.PlanarST
open scoped InnerProductSpace

theorem pinned_twofold {X : Type*} [MetricSpace X] {P Q : Finset X}
    (hQP : Q ⊆ P) {a : X} (ha : a ∈ Q) (g : X → X)
    (htwo : ∀ x ∈ Q, ∀ y ∈ Q, dist y a = dist x a → y = x ∨ y = g x) :
    Q.card ≤ 2 * distinctDistances P + 1 := by
  classical
  let T := Q.erase a
  let d (x : X) := dist x a
  have him : T.image d ⊆ distanceSet P := by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    obtain ⟨hxa,hxQ⟩ := mem_erase.mp hx
    exact mem_image.mpr ⟨(x,a),mem_offDiag.mpr ⟨hQP hxQ,hQP ha,hxa⟩,rfl⟩
  have ht := card_le_mul_card_image (f:=d) T 2 (by
    intro r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    refine (card_le_card (show T.filter (fun y => d y = d x) ⊆ {x, g x} from ?_)).trans card_le_two
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    simpa only [mem_insert,mem_singleton] using
      htwo x (mem_erase.mp hx).2 y (mem_erase.mp hy).2 he)
  rw [← card_erase_add_one ha]; exact Nat.add_le_add_right (ht.trans (Nat.mul_le_mul_left 2 (card_le_card him))) 1

/-- A spanned affine line contains at most twice the palette size plus its pin. -/
theorem affineLine_cap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset E) {a b : E} (ha : a ∈ P) (hab : a ≠ b) :
    (P.filter (· ∈ affineSpan ℝ ({a,b} : Set E))).card ≤ 2 * distinctDistances P + 1 := by
  classical
  apply pinned_twofold (filter_subset ..) (a:=a) (mem_filter.mpr ⟨ha,left_mem_affineSpan_pair ..⟩)
    (fun x => (2:ℝ) • a - x)
  intro x hx y hy he
  obtain ⟨s,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp hx).2
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp hy).2
  simp only [dist_lineMap_left,Real.norm_eq_abs] at he
  rcases abs_eq_abs.mp (mul_right_cancel₀ (dist_ne_zero.mpr hab) he) with h | h
  · exact Or.inl (congrArg _ h)
  · right; rw [h]; simp only [AffineMap.lineMap_apply_module]; module

/-- Pair deletion above a rich-line threshold on any real normed space. -/
theorem affine_discarded_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hp : Partition2D) (P : Finset E) {t : ℕ} (ht : 2 ≤ t) :
    ((RichLinePrune.discarded P t).card : ℝ) ≤ 3000000 * (P.card : ℝ)^2/t + 4*P.card*(2*(distinctDistances P:ℝ)+1) := by
  classical
  have hm (l) (hl : l ∈ RichLinePrune.spanned P) : (P.filter (· ∈ l)).card ≤ 2*distinctDistances P+1 := by
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hl; obtain ⟨ha,_,hh⟩ := mem_offDiag.mp hab
    exact affineLine_cap P ha hh
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using RichLinePrune.discarded_bound hp P ht hm

/-- A pin on a unit great circle has multiplicity at most two at every distance. -/
theorem greatCircle_cap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Finset E) (hP : ∀ x ∈ P, ‖x‖ = 1) {a b : E} (ha : a ∈ P) :
    (P.filter (· ∈ Submodule.span ℝ ({a,b} : Set E))).card ≤ 2 * distinctDistances P + 1 := by
  classical
  have a1 := hP a ha
  let p (x : E) := ⟪x,a⟫_ℝ
  let v := b - p b • a
  have hr {x} (hx : x ∈ Submodule.span ℝ ({a,b} : Set E)) : ∃ t : ℝ, x - p x • a = t • v := by
    obtain ⟨u,t,rfl⟩ := Submodule.mem_span_pair.mp hx
    refine ⟨t,?_⟩
    simp only [p,v,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,a1,one_pow,mul_one]
    module
  have h1 {x y : E} (hx : x∈P) (hy : y∈P) (he : dist y a = dist x a) : p y = p x := by
    have h := congrArg (fun r : ℝ => r ^ 2) he
    simp only [dist_eq_norm,norm_sub_sq_real,hP x hx,hP y hy] at h
    dsimp only [p]; linarith only [h]
  have ha' : a ∈ Submodule.span ℝ ({a,b} : Set E) := Submodule.subset_span (by simp)
  apply pinned_twofold (filter_subset ..) (a:=a) (mem_filter.mpr ⟨ha,ha'⟩)
    (fun x => (2*p x) • a - x)
  intro x hx y hy he
  obtain ⟨hx,hxs⟩ := mem_filter.mp hx; obtain ⟨hy,hys⟩ := mem_filter.mp hy
  have hp := h1 hx hy he
  obtain ⟨s,hs⟩ := hr hxs; obtain ⟨t,ht⟩ := hr hys
  rw [hp] at ht
  have hnorm : ‖y - p x • a‖ ^ 2 = ‖x - p x • a‖ ^ 2 := by
    simp only [norm_sub_sq_real,hP x hx,hP y hy,real_inner_smul_right]
    change _ - _ * (_ * p y) + _ = _ - _ * (_ * p x) + _
    rw [hp]
  rw [hs,ht] at hnorm
  by_cases hv : v = 0
  · rw [hv,smul_zero] at hs ht; left; exact (sub_eq_zero.mp ht).trans (sub_eq_zero.mp hs).symm
  · simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hnorm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)) hnorm) with h | h
    · left; exact sub_left_inj.mp (ht.trans ((congrArg (fun r : ℝ => r • v) h).trans hs.symm))
    · right
      have hh : y - p x • a = -(x - p x • a) := by rw [ht,hs,h,neg_smul]
      rw [sub_eq_iff_eq_add.mp hh]; module

/-- Projective rich-line deletion on the unit sphere in representative coordinates. -/
theorem projective_discarded_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hp : Partition2D) (P : Finset E) (hP : ∀ x ∈ P, ‖x‖ = 1) (hanti : ∀ x ∈ P, -x ∉ P)
    {t : ℕ} (ht : 2 ≤ t) :
    ((ProjectivePrune.prDiscarded P t).card : ℝ) ≤ 3000000 * (P.card : ℝ)^2/t + 4*P.card*(2*(distinctDistances P:ℝ)+1) := by
  have h0 : 0 ∉ P := fun h => by simpa using hP 0 h
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    ProjectivePrune.discarded_bound hp P h0 (ProjectivePrune.separated_of_unit_noAntipodes P hP hanti) ht
      (fun a ha b _ _ => greatCircle_cap (b:=b) P hP ha)

end Erdos1083.PalettePrune
