import FormalConjecturesUtil

/-! # Canonical real null traces

The null locus of a symmetric form is either its radical, the union of two totally null
hyperplanes, or a spanning quadric with an explicit hyperbolic pair and an anisotropic
normal direction. All assertions here also hold over a field of characteristic zero.
-/

noncomputable section
namespace Erdos1083.QuadricCore
open LinearMap Submodule Module

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Affine cone, not its projectivization. -/
def cone (B : LinearMap.BilinForm K V) : Set V := {x | B x x = 0}

def TotallyNull (B : LinearMap.BilinForm K V) (S : Submodule K V) := ∀ x ∈ S, ∀ y ∈ S, B x y = 0

/-- A normalized hyperbolic pair. -/
structure Pair (B : LinearMap.BilinForm K V) where
  e : V
  f : V
  ee : B e e = 0
  ff : B f f = 0
  ef : B e f = 1

/-- Rank-three witness inside an indefinite section (the normal direction need not
span the whole complement). -/
structure Good (B : LinearMap.BilinForm K V) extends Pair B where
  z : V
  ez : B e z = 0
  fz : B f z = 0
  zz : B z z ≠ 0

omit [CharZero K] in
lemma mem_cone (B : LinearMap.BilinForm K V) (x : V) : x ∈ cone B ↔ B x x = 0 := Iff.rfl

omit [CharZero K] in
lemma Pair.fe {B : LinearMap.BilinForm K V} (H : Pair B) (hs : B.IsSymm) : B H.f H.e = 1 :=
    (hs.eq ..).trans H.ef

lemma totallyNull_of_nulls {B : LinearMap.BilinForm K V} (hs : B.IsSymm) {S : Submodule K V}
    (h : ∀ x ∈ S, B x x = 0) : TotallyNull B S := by
  intro x hx y hy
  have hxy := h (x+y) (S.add_mem hx hy)
  simp only [map_add, LinearMap.add_apply, h x hx, h y hy, hs.eq y x, zero_add, add_zero] at hxy
  linear_combination hxy / 2

/-- Polynomial parametrization with a scale factor. At nonorthogonal null sites its
image is the complete site, not just its tangent or a partial direction. -/
def ray (B : LinearMap.BilinForm K V) (p z : V) := B z z • p - (2 * B p z) • z

omit [CharZero K] in
lemma ray_null {B : LinearMap.BilinForm K V} (hs : B.IsSymm) {p : V} (hp : B p p = 0) (z : V) :
    B (ray B p z) (ray B p z) = 0 := by
  simp only [ray, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hp, hs.eq z p]
  ring

omit [CharZero K] in
lemma ray_pair {B : LinearMap.BilinForm K V} {p : V} (hp : B p p = 0) (z : V) :
    B p (ray B p z) = -(2 * (B p z)^2) := by
  simp only [ray, map_sub, map_smul, hp, smul_eq_mul]
  ring

lemma nulls_eq_radical_or_pair (B : LinearMap.BilinForm K V) (hs : B.IsSymm) :
    (cone B = (B.ker : Set V)) ∨ Nonempty (Pair B) := by
  by_cases h : ∀ x ∈ cone B, ∀ y, B x y = 0
  · left
    ext x
    refine ⟨fun hx => LinearMap.ext (fun y => h _ hx y), fun hx => ?_⟩
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) x
  · push Not at h
    obtain ⟨x,hxx,v,hxv⟩ := h
    let y := ray B x v
    have hy : B y y = 0 := ray_null hs hxx v
    have hxy : B x y ≠ 0 := by
      change B x (ray B x v) ≠ 0
      rw [ray_pair hxx]
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero _ hxv))
    right
    refine ⟨⟨x, (B x y)⁻¹ • y, hxx, ?_, ?_⟩⟩ <;>
      simp [map_smul, hy, hxy]

/-- The coordinates of `x` along the hyperbolic pair are `B f x,B e x`; subtract
them to get a vector orthogonal to both. -/
def Pair.normal {B : LinearMap.BilinForm K V} (H : Pair B) (x : V) :=
  x - B H.f x • H.e - B H.e x • H.f

omit [CharZero K] in
lemma Pair.e_normal {B : LinearMap.BilinForm K V} (H : Pair B) (x : V) : B H.e (H.normal x) = 0 := by
  simp [Pair.normal, H.ee, H.ef]

omit [CharZero K] in
lemma Pair.f_normal {B : LinearMap.BilinForm K V} (H : Pair B) (hs : B.IsSymm) (x : V) :
    B H.f (H.normal x) = 0 := by
  simp [Pair.normal, H.ff, H.fe hs]

omit [CharZero K] in
lemma Pair.norm_normal {B : LinearMap.BilinForm K V} (H : Pair B) (hs : B.IsSymm) (x : V) :
    B (H.normal x) (H.normal x) = B x x - 2 * B H.e x * B H.f x := by
  simp only [Pair.normal,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    H.ee,H.ff,H.fe hs,H.ef,smul_eq_mul,hs.eq x H.e,hs.eq x H.f]
  ring

/-- Indefiniteness alone already ensures that the whole null cone spans the space. -/
theorem Pair.span_cone {B : LinearMap.BilinForm K V} (H : Pair B) (hs : B.IsSymm) :
    Submodule.span K (cone B) = ⊤ := by
  let S := Submodule.span K (cone B)
  have he : H.e ∈ S := Submodule.subset_span H.ee
  have hf : H.f ∈ S := Submodule.subset_span H.ff
  have h (x : V) (hc : B H.e x ≠ 0) : x ∈ S := by
    have h0 : ray B H.e x ∈ S := Submodule.subset_span (ray_null hs H.ee x)
    have h1 : (2 * B H.e x) • x ∈ S := by
      change B x x • H.e - (2 * B H.e x) • x ∈ S at h0
      simpa using S.sub_mem (S.smul_mem (B x x) he) h0
    simpa only [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hc), one_smul] using S.smul_mem (2 * B H.e x)⁻¹ h1
  refine eq_top_iff'.mpr fun x => ?_
  by_cases hx : B H.e x = 0
  · have h1 := h (x+H.f) (by simp [hx,H.ef])
    simpa using S.sub_mem h1 hf
  · exact h x hx

omit [CharZero K] in
/-- Complete hyperbolic split: irreducible normal witness or an exact two-flat factorization. -/
theorem Pair.factor_or_good {B : LinearMap.BilinForm K V} (H : Pair B) (hs : B.IsSymm) :
    (∀ x, B x x = 2 * B H.e x * B H.f x) ∨ Nonempty (Good B) := by
  by_cases h : ∃ z, B H.e z = 0 ∧ B H.f z = 0 ∧ B z z ≠ 0
  · obtain ⟨z,ez,fz,zz⟩ := h
    exact Or.inr ⟨⟨H,z,ez,fz,zz⟩⟩
  · push Not at h
    left
    intro x
    have hx := h _ (H.e_normal x) (H.f_normal hs x)
    rw [H.norm_normal hs] at hx
    exact sub_eq_zero.mp hx

omit [CharZero K] in
lemma Pair.kernel_finrank {B : LinearMap.BilinForm K V} [FiniteDimensional K V] (H : Pair B) :
    finrank K (B H.e).ker + 1 = finrank K V := by
  have sur : Function.Surjective (B H.e) := fun c => ⟨c • H.f, by simp [H.ef]⟩
  have h := (B H.e).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top_of_surjective (B H.e) sur] at h
  simpa [add_comm] using h

/-- Canonical real trace classification; applicable to any restricted subspace by taking
`B.restrict T`. In the double-plane alternative even the codimensions are exact. -/
theorem classification (B : LinearMap.BilinForm K V) [FiniteDimensional K V] (hs : B.IsSymm) :
    cone B = (B.ker : Set V) ∨
      (∃ L M : Submodule K V, L ≠ M ∧ TotallyNull B L ∧ TotallyNull B M ∧
        finrank K L + 1 = finrank K V ∧ finrank K M + 1 = finrank K V ∧
        cone B = (L : Set V) ∪ M) ∨ Nonempty (Good B) := by
  rcases nulls_eq_radical_or_pair B hs with hc | hH
  · exact Or.inl hc
  obtain ⟨H⟩ := hH
  obtain hf | hg := H.factor_or_good hs
  · right; left
    let L := (B H.e).ker
    let M := (B H.f).ker
    have he : H.e ∈ L := H.ee
    have hem : H.e ∉ M := by change B H.f H.e ≠ 0; rw [H.fe hs]; exact one_ne_zero
    refine ⟨L,M,fun heq => hem (heq ▸ he), ?_, ?_, H.kernel_finrank, ?_, ?_⟩
    · exact totallyNull_of_nulls hs (fun x hx => by rw [hf, show B H.e x = 0 from hx]; ring)
    · exact totallyNull_of_nulls hs (fun x hx => by rw [hf, show B H.f x = 0 from hx]; ring)
    · exact (show Pair B from ⟨H.f,H.e,H.ff,H.ee,H.fe hs⟩).kernel_finrank
    · ext x
      change B x x = 0 ↔ B H.e x = 0 ∨ B H.f x = 0
      simp [hf]
  · exact Or.inr (Or.inr hg)

/-- All transverse null vectors occur in the scaled polynomial ray parametrization. -/
lemma ray_surj_at {B : LinearMap.BilinForm K V} {p x : V} (hx : B x x = 0) (hc : B p x ≠ 0) :
    ∃ r : K, r • ray B p x = x := by
  use (- (2 * B p x))⁻¹
  rw [ray, hx, zero_smul, zero_sub, ← neg_smul, smul_smul,
    inv_mul_cancel₀ (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hc)), one_smul]

/-- A degree-two null arc through any null vector of a canonical nonflat section,
not identically contained in the exceptional hyperplane of the ray parametrization. -/
theorem Good.quadratic_arc {B : LinearMap.BilinForm K V} (H : Good B) (hs : B.IsSymm)
    (x : V) (hx : B x x = 0) :
    ∃ a b : V, (∀ t : K, x + t • a + t^2 • b ∈ cone B) ∧
      ∃ t : K, B H.f (x + t • a + t^2 • b) ≠ 0 := by
  by_cases hf : B H.f x = 0
  · by_cases he : B H.e x = 0
    · refine ⟨H.e,0,?_,1,?_⟩
      · intro t
        simp only [mem_cone, smul_zero, add_zero, map_add, map_smul,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs.eq x H.e, he, H.ee, hx]
        ring
      · simp [hf,H.fe hs]
    · let c := -(B x H.z / B H.e x)
      let d := -(B H.z H.z / (2 * B H.e x))
      let a := H.z + c • H.e
      let b := d • H.e
      have hxa : B x a = 0 := by
        simp only [a,c,map_add,map_smul,smul_eq_mul,hs.eq x H.e]
        field_simp
        ring
      have hxb : 2 * B x b = -(B H.z H.z) := by
        simp only [b,d,map_smul,smul_eq_mul,hs.eq x H.e]
        field_simp
      have haa : B a a = B H.z H.z := by simp [a, H.ee,H.ez,hs.eq H.z H.e]
      have hab : B a b = 0 := by simp [a,b,H.ee,hs.eq H.z H.e,H.ez]
      have hbb : B b b = 0 := by simp [b,H.ee]
      have hfa : B H.f a = c := by simp [a,H.fz,H.fe hs]
      have hfb : B H.f b = d := by simp [b,H.fe hs]
      have hd : d ≠ 0 := neg_ne_zero.mpr (div_ne_zero H.zz (mul_ne_zero two_ne_zero he))
      refine ⟨a,b,?_,?_⟩
      · intro t
        simp only [mem_cone,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
          smul_eq_mul,hs.eq a x,hs.eq b x,hs.eq b a,hxa,haa,hab,hbb,hx]
        linear_combination t^2 * hxb
      · by_contra! hr
        have h1 := hr 1
        have h2 := hr (-1)
        simp only [map_add,map_smul,smul_eq_mul,hf,hfa,hfb] at h1 h2
        apply hd
        linear_combination (h1 + h2)/2
  · exact ⟨0,0,by simpa [mem_cone] using hx,0,by simpa using hf⟩

omit [CharZero K] in
/-- The rank of a spanning irreducible type is genuinely at least three, even if
the ambient form has a radical. -/
theorem Good.finrank_range_ge {B : LinearMap.BilinForm K V} [FiniteDimensional K V]
    (H : Good B) (hs : B.IsSymm) : 3 ≤ finrank K B.range := by
  classical
  let v : Fin 3 → B.range := ![⟨B H.e, H.e, rfl⟩, ⟨B H.f, H.f, rfl⟩, ⟨B H.z, H.z, rfl⟩]
  have hv : LinearIndependent K v := by
    apply (Fintype.linearIndependent_iff (R := K) (v := v)).mpr
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have ev (x : V) := congrArg (fun l : B.range => (l.val : V →ₗ[K] K) x) hg
    have h0 := ev H.f
    have h1 := ev H.e
    have h2 := ev H.z
    simp [v,H.ef,H.ff,hs.eq H.z H.f,H.fz] at h0
    simp [v,H.ee,H.fe hs,hs.eq H.z H.e,H.ez] at h1
    simp [v,H.ez,H.fz,H.zz] at h2
    intro i
    fin_cases i <;> assumption
  simpa using hv.fintype_card_le_finrank

end Erdos1083.QuadricCore
