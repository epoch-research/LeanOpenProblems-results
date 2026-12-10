import Submission.RichLinePrune

/-! # Deleting rich pairs in real projective space, in representative coordinates -/
namespace Erdos1083.ProjectivePrune
open Finset Classical Erdos1083.PlanarST Erdos1083.RichLinePrune
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- No two distinct representatives differ only by rescaling. -/
def Separated (P : Finset V) := ∀ x ∈ P, ∀ y ∈ P, ∀ c : ℝ, c • x = y → x = y

private theorem slice (f : V →ₗ[ℝ] ℝ) {x y z : V} (hx : f x = 1) (hy : f y = 1) (hz : f z = 1) :
    z ∈ Submodule.span ℝ ({x,y} : Set V) ↔ z ∈ affineSpan ℝ ({x,y} : Set V) := by
  rw [Submodule.mem_span_pair, mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨a,b,e⟩; refine ⟨b,?_⟩
    have hab := congrArg f e; simp only [map_add, map_smul,smul_eq_mul,hx,hy,hz,mul_one] at hab
    rw [← e, show a = 1-b by linarith]; module
  · rintro ⟨b, e⟩; exact ⟨1-b,b,by rw [← e]; module⟩

/-- A single affine chart simultaneously preserves each incidence to a spanned projective line. -/
theorem exists_chart (P : Finset V) (h0 : 0 ∉ P) (hs : Separated P) :
    ∃ g : V → V, Set.InjOn g P ∧ ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P,
      z ∈ Submodule.span ℝ ({x,y} : Set V) ↔ g z ∈ affineSpan ℝ ({g x,g y} : Set V) := by
  classical
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun x : P => x.val) (fun x => ne_of_mem_of_not_mem x.property h0)
  have hfn {x} (hx : x ∈ P) : f x ≠ 0 := hf ⟨x,hx⟩
  let g (x : V) := (f x)⁻¹ • x
  have hg {x} (hx : x ∈ P) : f (g x) = 1 := by simp [g,hfn hx]
  refine ⟨g,?_,fun x hx y hy z hz => ?_⟩
  · intro x hx y hy h
    apply hs x hx y hy (f y * (f x)⁻¹)
    rw [mul_smul]; change (f y) • g x = y
    rw [h]; simp [g,hfn hy]
  · rw [← slice f (hg hx) (hg hy) (hg hz)]
    have eqspan : Submodule.span ℝ ({g x,g y} : Set V) = Submodule.span ℝ ({x,y} : Set V) := by
      rw [Submodule.span_insert,Submodule.span_insert]
      simp only [g,Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (hfn hx))),
        Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (hfn hy)))]
    rw [eqspan]; constructor
    · exact fun h => Submodule.smul_mem _ _ h
    · intro hh; simpa [g,hfn hz] using (Submodule.smul_mem _ (f z) hh)

noncomputable def prDiscarded (P : Finset V) (t : ℕ) := P.offDiag.filter fun xy =>
  t ≤ (P.filter (· ∈ Submodule.span ℝ ({xy.1,xy.2} : Set V))).card

theorem discarded_bound (hp : Partition2D) (P : Finset V) (h0 : 0 ∉ P) (hsep : Separated P)
    {t M : ℕ} (ht : 2 ≤ t)
    (hm : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (P.filter (· ∈ Submodule.span ℝ ({a,b} : Set V))).card ≤ M) :
    ((prDiscarded P t).card : ℝ) ≤ 3000000 * (P.card : ℝ)^2 / t + 4 * P.card * M := by
  classical
  obtain ⟨g,hi,hg⟩ := exists_chart P h0 hsep
  let Q := P.image g
  have hQ : Q.card = P.card := card_image_of_injOn hi
  have eql (a : V) (ha : a ∈ P) (b : V) (hb : b ∈ P) :
      (Q.filter (· ∈ affineSpan ℝ ({g a,g b} : Set V))).card =
      (P.filter (· ∈ Submodule.span ℝ ({a,b} : Set V))).card := by
    have e : Q.filter (· ∈ affineSpan ℝ ({g a,g b} : Set V)) =
        (P.filter (· ∈ Submodule.span ℝ ({a,b} : Set V))).image g := by
      ext z; constructor
      · rintro hz; obtain ⟨hQ',hzr⟩ := mem_filter.mp hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ'
        exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,(hg _ ha _ hb _ hx).mpr hzr⟩,rfl⟩
      · rintro hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz; obtain ⟨hx,hxr⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_image_of_mem _ hx,(hg _ ha _ hb _ hx).mp hxr⟩
    rw [e,card_image_of_injOn (hi.mono (filter_subset ..))]
  have hM (l) (hl : l ∈ spanned Q) : (Q.filter (· ∈ l)).card ≤ M := by
    obtain ⟨⟨q₁,q₂⟩,hq,rfl⟩ := mem_image.mp hl
    obtain ⟨h1,h2,hne⟩ := mem_offDiag.mp hq
    obtain ⟨a,ha,e⟩ := mem_image.mp h1; change g a = q₁ at e; subst q₁
    obtain ⟨b,hb,e⟩ := mem_image.mp h2; change g b = q₂ at e; subst q₂
    rw [eql _ ha _ hb]; exact hm _ ha _ hb (fun e => hne (congrArg g e))
  have bound := RichLinePrune.discarded_bound hp Q ht hM
  rw [hQ] at bound
  refine (Nat.cast_le (α := ℝ).mpr ?_).trans bound
  apply card_le_card_of_injOn (fun xy : V×V => (g xy.1,g xy.2))
  · intro xy hxy
    obtain ⟨d,hl⟩ := mem_filter.mp hxy; obtain ⟨a,b,c⟩ := mem_offDiag.mp d
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ a,mem_image_of_mem _ b,fun e => c (hi a b e)⟩,
      (eql _ a _ b).symm ▸ hl⟩
  · intro xy hxy uv huv e
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_filter.mp hxy).1
    obtain ⟨hu,hv,_⟩ := mem_offDiag.mp (mem_filter.mp huv).1
    exact Prod.ext (hi hx hu (congrArg Prod.fst e)) (hi hy hv (congrArg Prod.snd e))


/-- One open hemisphere retains at least half of a finite nonzero cloud, and
contains no antipodal pair. -/
theorem exists_noAntipodes_subset (P : Finset V) (h0 : 0 ∉ P) :
    ∃ Q ⊆ P, P.card ≤ 2*Q.card ∧ ∀ x ∈ Q, -x ∉ Q := by
  classical
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun x : P => x.val) (fun x => ne_of_mem_of_not_mem x.property h0)
  let S := P.filter fun x => 0 < f x
  let T := P.filter fun x => ¬ 0 < f x
  have hst : S.card + T.card = P.card := card_filter_add_card_filter_not ..
  rcases le_total S.card T.card with h | h
  · refine ⟨T,filter_subset ..,by omega,?_⟩
    intro x hx hneg
    have hx' := mem_filter.mp hx; have hn' := (mem_filter.mp hneg).2
    change ¬ 0 < f (-x) at hn'; rw [map_neg] at hn'
    exact hf ⟨x,hx'.1⟩ (le_antisymm (not_lt.mp hx'.2) (by linarith only [hn']))
  · refine ⟨S,filter_subset ..,by omega,?_⟩
    intro x hx hneg
    have h1 := (mem_filter.mp hx).2; have h2 := (mem_filter.mp hneg).2
    change 0 < f (-x) at h2; rw [map_neg] at h2; linarith

/-- Unit vectors without antipodal pairs are distinct projective representatives. -/
theorem separated_of_unit_noAntipodes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Finset E) (hP : ∀ x ∈ P, ‖x‖ = 1) (hanti : ∀ x ∈ P, -x ∉ P) : Separated P := by
  intro x hx y hy s hxy
  have he := congrArg norm hxy
  simp only [norm_smul,Real.norm_eq_abs,hP x hx,hP y hy,mul_one] at he
  rcases (abs_eq (by norm_num : (0:ℝ)≤1)).mp he with hp | hm
  · simpa [hp] using hxy
  · exact (hanti x hx ((by simpa [hm] using hxy : -x=y) ▸ hy)).elim

end Erdos1083.ProjectivePrune
