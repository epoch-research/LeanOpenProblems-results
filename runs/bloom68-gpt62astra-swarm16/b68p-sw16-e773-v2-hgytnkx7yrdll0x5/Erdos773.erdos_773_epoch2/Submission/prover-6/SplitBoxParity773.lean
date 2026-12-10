import Mathlib

/-! Finite single-side density recovery in the flat split-torus model.
All scalar profiles can be signed and distinct; no Gaussian weights appear. -/
namespace Erdos773.SplitBox
open Finset
open scoped BigOperators

/-- The endpoint bijection with the observable compact support. May be used before taking
any absolute values; `R` need not be an ordered ring or a field. -/
theorem box_to_parity {R : Type*} [Semiring R] {N U V : ℤ}
    (hU : N ≤ U) (hV : N ≤ V) (f g : ℤ → R)
    (hf : ∀ a, a ∉ Icc (-N) N → f a = 0) (hg : ∀ a, a ∉ Icc (-N) N → g a = 0) :
    ∑ u ∈ Icc (-U) U, ∑ v ∈ Icc (-V) V, f (u+v) * g (u-v) =
      ∑ a ∈ Icc (-N) N, ∑ d ∈ Icc (-N) N, if a%2 = d%2 then f a*g d else 0 := by
  let S := Icc (-U) U ×ˢ Icc (-V) V
  let I := Icc (-N) N
  let C := fun z : ℤ × ℤ => z.1+z.2 ∈ I ∧ z.1-z.2 ∈ I
  have htr : ∑ z ∈ S.filter C, f (z.1+z.2)*g (z.1-z.2) =
      ∑ z ∈ S, f (z.1+z.2)*g (z.1-z.2) := by
    apply sum_filter_of_ne
    intro z hz hn
    constructor
    · by_contra h; exact hn (by rw [hf _ h,zero_mul])
    · by_contra h; exact hn (by rw [hg _ h,mul_zero])
  have he : ∑ z ∈ S.filter C, f (z.1+z.2)*g (z.1-z.2) =
      ∑ z ∈ (I ×ˢ I).filter (fun z : ℤ × ℤ => z.1%2 = z.2%2), f z.1*g z.2 := by
    apply sum_bij' (fun z _ => (z.1+z.2,z.1-z.2))
      (fun p _ => ((p.1+p.2)/2,(p.1-p.2)/2))
    case hi =>
      rintro ⟨u,v⟩ h
      simp only [mem_filter,mem_product,mem_Icc,S,I,C] at h ⊢
      omega
    case hj =>
      rintro ⟨a,d⟩ h
      simp only [mem_filter,mem_product,mem_Icc,S,I,C] at h ⊢
      omega
    case left_neg =>
      rintro ⟨u,v⟩ _
      simp only [Prod.mk.injEq]
      omega
    case right_neg =>
      rintro ⟨a,d⟩ h
      obtain ⟨_,hp⟩ := mem_filter.mp h
      change a%2 = d%2 at hp
      simp only [Prod.mk.injEq]
      omega
    case h => intros; rfl
  rw [←sum_product' _ _ (fun u v : ℤ => f (u+v)*g (u-v)),←sum_product' _ _
    (fun a d : ℤ => if a%2=d%2 then f a*g d else 0)]
  rw [← htr,he,sum_filter]

/-- Exact decomposition of a same-parity sum into its two scalar products. -/
theorem parity_products {R : Type*} [Semiring R] (s t : Finset ℤ) (f g : ℤ → R) :
    (∑ a ∈ s, ∑ d ∈ t, if a%2=d%2 then f a*g d else 0) =
    (∑ a ∈ s with a%2=0, f a)*(∑ d ∈ t with d%2=0, g d) +
    (∑ a ∈ s with a%2=1, f a)*(∑ d ∈ t with d%2=1, g d) := by
  simp only [sum_filter, sum_mul, mul_sum]
  rw [sum_comm (s:=s) (t:=t)]
  rw [←sum_add_distrib]
  refine sum_congr rfl (fun d _ => ?_)
  rw [←sum_add_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  rcases Int.emod_two_eq_zero_or_one a with ha|ha <;>
    rcases Int.emod_two_eq_zero_or_one d with hd|hd <;> simp [ha,hd]

/-- Quantified signed-profile estimate.  There is no assumption that each parity carries
positive density: an error on the small parity can have the wrong sign. -/
theorem two_parity_stability (a b x y z w E : ℝ) (ha : 0≤a) (hb : 0≤b) (hE : 0≤E)
    (hx : |x-a|≤E) (hy : |y-b|≤E) (hz : |z-a|≤E) (hw : |w-b|≤E) :
    (a+b)^2/2 - 2*(a+b)*E - 2*E^2 ≤ x*z+y*w := by
  have one : ∀ (A X Z : ℝ), 0≤A → |X-A|≤E → |Z-A|≤E →
      A^2 - 2*A*E - E^2 ≤ X*Z := by
    intro A X Z hA hX hZ
    have hab := mul_le_mul hX hZ (abs_nonneg _) hE
    rw [←abs_mul,abs_le] at hab
    obtain ⟨h1,_⟩ := abs_le.mp hX
    obtain ⟨h2,_⟩ := abs_le.mp hZ
    nlinarith [mul_nonneg hA (show 0≤X-A+E by linarith),
      mul_nonneg hA (show 0≤Z-A+E by linarith),hab.1]
  nlinarith [one a x z ha hx hz,one b y w hb hy hw,sq_nonneg (a-b)]

end Erdos773.SplitBox
