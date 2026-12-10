import Submission.TwoLineKernel

/-! # Two rich affine lines in a small distance palette -/
namespace Erdos1083.TwoLines
open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def linePoints (P : Finset E) (a u : E) := P.filter fun z => ∃ t : ℝ, z = a + t • u

lemma mem_linePoints {P : Finset E} {a u x : E} :
    x∈linePoints P a u ↔ x∈P ∧ ∃t : ℝ, x=a+t•u := mem_filter

private lemma param_sample (P : Finset E) (a u : E) (hu : inner ℝ u u=1) (A : ℝ) :
    ∃ T : Finset ℝ, T.card=(linePoints P a u).card ∧ ∀t∈T,(a + A•u) + t•u ∈ P := by
  let f (x : E) := inner ℝ (x-a) u - A
  have recov (x : E) (hx:x∈linePoints P a u) : (a+A•u)+f x • u=x := by
    obtain ⟨_,s,rfl⟩ := mem_linePoints.mp hx
    simp only [f,add_sub_cancel_left,real_inner_smul_left,hu,mul_one,sub_smul]
    abel
  refine ⟨(linePoints P a u).image f,card_image_of_injOn ?_,?_⟩
  · intro x hx y hy h
    rw [← recov x hx,← recov y hy,h]
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    rw [recov x hx]; exact (mem_linePoints.mp hx).1

private lemma special_cos {u v : E} (hu : inner ℝ u u=1) (hv : inner ℝ v v=1)
    (h : (inner ℝ u v)^2=1) : u=v ∨ u= -v := by
  have hc := real_inner_comm u v
  rcases sq_eq_one_iff.mp h with hp|hm
  · left; apply sub_eq_zero.mp; apply (@inner_self_eq_zero ℝ _ _ _ _).mp
    simp only [inner_sub_left,inner_sub_right,hu,hv,hc,hp]; norm_num
  · right; apply eq_neg_of_add_eq_zero_left; apply (@inner_self_eq_zero ℝ _ _ _ _).mp
    simp only [inner_add_left,inner_add_right,hu,hv,hc,hm]; norm_num

/-- If the `m` points on each carrier exceed the palette's `3/4` threshold,
then their unit directions agree up to sign, or are orthogonal. Squared distances
in the palette include zero; use the ordinary-distance wrapper below as needed. -/
theorem affine_line_dichotomy (P : Finset E) (s : Finset ℝ)
    (hs : ∀x∈P,∀y∈P,dist x y ^2 ∈ s) (a b u v : E)
    (hu : inner ℝ u u=1) (hv : inner ℝ v v=1)
    (m : ℕ) (h1:m≤(linePoints P a u).card) (h2:m≤(linePoints P b v).card)
    (hrich : 80^3*s.card^3 < m^4) : u=v ∨ u= -v ∨ inner ℝ u v = 0 := by
  let k := inner ℝ u v
  by_cases hk : k=0
  · exact .inr (.inr hk)
  by_cases hns : k^2=1
  · exact (special_cos hu hv hns).imp_right Or.inl
  let D := a-b
  let A0 := inner ℝ D u
  let B0 := inner ℝ D v
  let B := (B0-k*A0)/(1-k^2)
  let A := k*B-A0
  have eqB : B*(1-k^2)=B0-k*A0 := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hns))
  let a' := a + A • u
  let b' := b + B • v
  let w := a'-b'
  have hw : w = D + A•u - B•v := by dsimp only [w,D,a',b']; abel
  have hwu : inner ℝ w u=0 := by
    rw [hw,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,hu,real_inner_comm u v]
    change A0+A*1-B*k=0; dsimp only [A]; ring
  have hwv : inner ℝ w v=0 := by
    rw [hw,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,hv]
    change B0+A*k-B*1=0; dsimp only [A]; linear_combination -eqB
  obtain ⟨S,hS,hsP⟩ := param_sample P a u hu A
  obtain ⟨T,hT,htP⟩ := param_sample P b v hv B
  let c := inner ℝ w w
  have dEq (x y : ℝ) : dist (a'+x•u) (b'+y•v)^2 = c + K k x y := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,
      show a'+x•u-(b'+y•v)=w+x•u-y•v by dsimp [w]; abel]
    have huw := (real_inner_comm w u).trans hwu
    have hvw := (real_inner_comm w v).trans hwv
    simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,hwu,hwv,huw,hvw,hu,hv,real_inner_comm u v,c,K,k]
    ring
  exfalso; apply hrich.not_ge
  let s' := s.image (·-c)
  calc m^4 ≤ 80^3*s'.card^3 := kernel_palette S T m (hS.symm ▸ h1) (hT.symm ▸ h2) k hk hns s' (by
          intro x hx y hy
          apply mem_image.mpr
          exact ⟨_,hs _ (hsP x hx) _ (htP y hy), by rw [dEq]; ring⟩)
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_image_le _)

/-- The corresponding dichotomy can use ordinary distances only between distinct points. -/
theorem line_dichotomy_of_dist (P : Finset E) (s : Finset ℝ)
    (hs : ∀x∈P,∀y∈P,x≠y → dist x y ∈ s) (a b u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (m : ℕ) (h1:m≤(linePoints P a u).card) (h2:m≤(linePoints P b v).card)
    (hrich : 80^3*(s.card+1)^3 < m^4) : u=v ∨ u= -v ∨ inner ℝ u v = 0 := by
  let S := insert 0 (s.image (·^2))
  apply affine_line_dichotomy P S _ a b u v (by simp [hu])
    (by simp [hv]) m h1 h2
  · have h : S.card ≤ s.card+1 := (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) hrich
  · intro x hx y hy
    rcases eq_or_ne x y with rfl|h
    · simp [S]
    · exact mem_insert_of_mem <| mem_image.mpr ⟨_,hs x hx y hy h,rfl⟩

end
end Erdos1083.TwoLines
