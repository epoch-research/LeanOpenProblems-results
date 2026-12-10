import FormalConjecturesUtil

/-! # Exceptional displacement fibers of a wall in the cone of simple bivectors

If a polynomial is nonzero at `a ∧ b`, its exceptional displacement directions in
any vector translate of the plane of `a,b` have only two bounded-degree univariate
root parameters. This statement does not require algebraic-geometry dimension theorems.
-/
namespace Erdos1083.SkewWall
open MvPolynomial Finset

variable {ι K : Type*} [Field K]

/-- Coordinate expression of `x ∧ y`. -/
def wedge (x y : ι → K) (i : ι × ι) : K := x i.1 * y i.2 - x i.2 * y i.1

/-- Ordinary polynomial cut on the affine line `x + s y`. -/
noncomputable def onLine {σ : Type*} (P : MvPolynomial σ K) (x y : σ → K) : Polynomial K :=
  eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) P

theorem eval_onLine {σ : Type*} (P : MvPolynomial σ K) (x y : σ → K) (s : K) :
    (onLine P x y).eval s = eval (fun i ↦ x i + s * y i) P := by
  change Polynomial.evalRingHom s (eval₂Hom _ _ P) = _
  rw [map_eval₂Hom]
  apply congrArg₂ (fun f g ↦ eval₂Hom f g P)
  · ext r; simp
  · funext i; simp; ring

theorem onLine_degree {σ : Type*} (P : MvPolynomial σ K) (x y : σ → K) :
    (onLine P x y).natDegree ≤ P.totalDegree := by
  classical
  let f : σ → Polynomial K := fun i ↦ Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)
  have hf i : (f i).natDegree ≤ 1 := by
    dsimp [f]
    exact Polynomial.natDegree_add_le_of_degree_le (by simp) (by
      exact (Polynomial.natDegree_mul_le ..).trans (by simp))
  change (eval₂Hom Polynomial.C f P).natDegree ≤ _
  conv_lhs => rw [P.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [eval₂Hom_monomial]
  apply (Polynomial.natDegree_mul_le ..).trans
  rw [Polynomial.natDegree_C,Nat.zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply le_trans _ (le_totalDegree hm)
  apply Finset.sum_le_sum
  intro i _
  exact (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))

/-- `l` is exceptional when the wall identically contains the entire simple space `l ∧ E`. -/
def Exceptional (P : MvPolynomial (ι × ι) K) (l : ι → K) : Prop :=
  ∀ w : ι → K, eval (wedge l w) P = 0

def together (t a b : ι → K) (u v : K) : ι → K := fun i ↦ t i + u * a i + v * b i

theorem hit_first (P : MvPolynomial (ι × ι) K) (t a b : ι → K) {u v : K}
    (h : Exceptional P (together t a b u v)) (hu : u ≠ 0) :
    (onLine P (wedge a b) (wedge t b)).IsRoot u⁻¹ := by
  change (onLine P _ _).eval _ = 0
  rw [eval_onLine]
  convert! h (fun i ↦ u⁻¹ * b i) using 2
  apply congrArg eval
  funext i
  simp only [wedge,together]
  field_simp
  ring

theorem hit_second (P : MvPolynomial (ι × ι) K) (t a b : ι → K) {u v : K}
    (h : Exceptional P (together t a b u v)) (hv : v ≠ 0) :
    (onLine P (wedge a b) (wedge a t)).IsRoot v⁻¹ := by
  change (onLine P _ _).eval _ = 0
  rw [eval_onLine]
  convert! h (fun i ↦ -(v⁻¹ * a i)) using 2
  apply congrArg eval
  funext i
  simp only [wedge,together]
  field_simp
  ring

theorem onLine_ne {σ : Type*} (P : MvPolynomial σ K) (x y : σ → K) (hx : eval x P ≠ 0) :
    onLine P x y ≠ 0 := by
  intro h
  have h₀ := eval_onLine P x y 0
  exact hx (by simpa [h] using h₀.symm)

/-- The allowed shifts on either axis of a whole exceptional fiber. -/
noncomputable def shifts (S : Polynomial K) : Finset K := by
  classical exact insert 0 (S.roots.toFinset.image (·⁻¹))

theorem shifts_card (S : Polynomial K) : (shifts S).card ≤ S.natDegree + 1 := by
  classical
  calc (shifts S).card ≤ (S.roots.toFinset.image (·⁻¹)).card + 1 := card_insert_le ..
    _ ≤ S.roots.toFinset.card + 1 := Nat.add_le_add_right card_image_le _
    _ ≤ _ := Nat.add_le_add_right ((Multiset.toFinset_card_le _).trans S.card_roots') _

theorem mem_shifts {S : Polynomial K} (h : S ≠ 0) {u : K} (hh : u ≠ 0 → S.IsRoot u⁻¹) : u ∈ shifts S := by
  classical
  by_cases hu : u = 0
  · simp [shifts,hu]
  · exact mem_insert_of_mem (mem_image.mpr ⟨u⁻¹,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr (hh hu)),inv_inv _⟩)

/-- Explicit Cartesian product of at most `(totalDegree P + 1)^2` scalar witnesses.
Works on *any* translate of the plane of `a,b`; no generic transverse slice or algebraic
closure of the ground field is used. -/
theorem exceptional_fiber (P : MvPolynomial (ι × ι) K) (t a b : ι → K) (h : eval (wedge a b) P ≠ 0) :
    ∃ S T : Finset K, S.card ≤ P.totalDegree + 1 ∧ T.card ≤ P.totalDegree + 1 ∧
      ∀ u v : K, Exceptional P (together t a b u v) → u ∈ S ∧ v ∈ T := by
  let F := onLine P (wedge a b) (wedge t b)
  let G := onLine P (wedge a b) (wedge a t)
  refine ⟨shifts F,shifts G, (shifts_card F).trans (Nat.add_le_add_right (onLine_degree ..) _),
    (shifts_card G).trans (Nat.add_le_add_right (onLine_degree ..) _),?_⟩
  exact fun _ _ hg ↦ ⟨mem_shifts (onLine_ne _ _ _ h) (hit_first _ _ _ _ hg),
    mem_shifts (onLine_ne _ _ _ h) (hit_second _ _ _ _ hg)⟩

theorem zero_fiber (P : MvPolynomial (ι × ι) K) {a b : ι → K} (h : eval (wedge a b) P ≠ 0) :
    ∀ {u v : K}, Exceptional P (together 0 a b u v) → u = 0 ∧ v = 0 := by
  intro u v hg
  constructor
  · by_contra h'
    have hh := hit_first P 0 a b hg h'
    rw [Polynomial.IsRoot.def,eval_onLine] at hh
    apply h
    change eval (fun i : ι × ι ↦ a i.1 * b i.2 - a i.2 * b i.1) P = 0
    simpa [wedge] using hh
  · by_contra h'
    have hh := hit_second P 0 a b hg h'
    rw [Polynomial.IsRoot.def,eval_onLine] at hh
    apply h
    change eval (fun i : ι × ι ↦ a i.1 * b i.2 - a i.2 * b i.1) P = 0
    simpa [wedge] using hh

/-- Turn a direction into boundedly many projective charts. Two transverse
coordinates are zero and one is one, so only `card ι - 3` entries of `t` are free.
The two remaining coefficients are precisely those controlled in `exceptional_fiber`. -/
theorem normalize_direction (P : MvPolynomial (ι × ι) K) (a b l : ι → K)
    (h : eval (wedge a b) P ≠ 0) (hl : Exceptional P l) (hn : l ≠ 0) :
    ∃ (i j k : ι) (t : ι → K) (c u v : K), i ≠ j ∧ k ≠ i ∧ k ≠ j ∧ c ≠ 0 ∧
      t i = 0 ∧ t j = 0 ∧ t k = 1 ∧ together t a b u v = c • l ∧
      Exceptional P (together t a b u v) := by
  classical
  have hzero : eval (0 : ι × ι → K) P = 0 := by
    rw [← show wedge l 0 = 0 by funext ij; simp [wedge]]
    exact hl 0
  have hnon : wedge a b ≠ 0 := fun he ↦ h (he ▸ hzero)
  obtain ⟨⟨i,j⟩,hij⟩ : ∃ k, wedge a b k ≠ 0 := by
    by_contra! he
    exact hnon (funext he)
  let m := a i * b j - a j * b i
  have hm : m ≠ 0 := hij
  let s := (l i * b j - l j * b i)/m
  let r := (a i * l j - a j * l i)/m
  let t (ξ : ι) := l ξ - s * a ξ - r * b ξ
  have hi : t i = 0 := by dsimp [t,s,r]; field_simp; dsimp [m]; ring
  have hj : t j = 0 := by dsimp [t,s,r]; field_simp; dsimp [m]; ring
  have heq : together t a b s r = l := by funext w; dsimp [t,together]; ring
  have hne : t ≠ 0 := by
    intro ht
    rw [ht] at heq
    have hh := zero_fiber P h (heq.symm ▸ hl)
    rw [hh.1,hh.2] at heq
    apply hn
    rw [← heq]; funext i; simp [together]
  obtain ⟨k,hk⟩ : ∃ k, t k ≠ 0 := by
    by_contra! he
    exact hne (funext he)
  let c := (t k)⁻¹
  have hscaled : together (c • t) a b (c*s) (c*r) = c • l := by
    rw [← heq]
    funext w
    change c*t w + (c*s)*a w + (c*r)*b w = c*(t w + s*a w + r*b w)
    ring
  refine ⟨i,j,k,c • t,c,c*s,c*r,?_,fun he ↦ hk (he ▸ hi),fun he ↦ hk (he ▸ hj),
    inv_ne_zero hk,by simp [hi],by simp [hj],by simp [c,hk],hscaled,?_⟩
  · rintro rfl
    exact hm (by simp [m])
  · rw [hscaled]
    intro w
    convert! hl (c • w) using 2
    apply congrArg eval
    funext i
    change (c*l i.1)*w i.2 - (c*l i.2)*w i.1 = l i.1*(c*w i.2)-l i.2*(c*w i.1)
    ring

section Extension
variable {L : Type*} [Field L] [Algebra K L]

theorem aeval_onLine {σ : Type*} (P : MvPolynomial σ K) (x y : σ → K) (s : L) :
    Polynomial.aeval s (onLine P x y) = eval₂Hom (algebraMap K L)
      (fun i ↦ algebraMap K L (x i) + s * algebraMap K L (y i)) P := by
  change (Polynomial.aeval s).toRingHom (eval₂Hom _ _ P) = _
  rw [map_eval₂Hom]
  apply congrArg₂ (fun f g ↦ eval₂Hom f g P)
  · ext r; simp
  · funext i; simp; ring

/-- Coordinate-field version of the direction bound. The two missing coordinates
are algebraic over the field of the transverse slice (even if the input direction
is over an arbitrarily large field extension). -/
theorem exceptional_isAlgebraic (P : MvPolynomial (ι × ι) K) (t a b : ι → K)
    (h₀ : eval (wedge a b) P ≠ 0) (u v : L)
    (h : ∀ w : ι → L, eval₂Hom (algebraMap K L)
      (wedge (together (algebraMap K L ∘ t) (algebraMap K L ∘ a) (algebraMap K L ∘ b) u v) w) P = 0) :
    IsAlgebraic K u ∧ IsAlgebraic K v := by
  constructor
  · by_cases hu : u=0
    · rw [hu]; exact isAlgebraic_zero
    apply IsAlgebraic.inv_iff.mp
    refine ⟨onLine P (wedge a b) (wedge t b), onLine_ne _ _ _ h₀,?_⟩
    rw [aeval_onLine]
    convert! h (fun i ↦ u⁻¹ * algebraMap K L (b i)) using 2
    apply congrArg (eval₂Hom _)
    funext i
    simp only [wedge,together,Function.comp_apply,map_sub,map_mul]
    field_simp
    ring
  · by_cases hv : v=0
    · rw [hv]; exact isAlgebraic_zero
    apply IsAlgebraic.inv_iff.mp
    refine ⟨onLine P (wedge a b) (wedge a t), onLine_ne _ _ _ h₀,?_⟩
    rw [aeval_onLine]
    convert! h (fun i ↦ -(v⁻¹ * algebraMap K L (a i))) using 2
    apply congrArg (eval₂Hom _)
    funext i
    simp only [wedge,together,Function.comp_apply,map_sub,map_mul]
    field_simp
    ring

end Extension

section Hyperplanes
variable [Infinite K] {V α σ : Type*} [AddCommGroup V] [Module K V] [Fintype α]

/-- One test direction works for a finite family of distinct nonzero functionals,
including simultaneously distinguishing every two of their evaluations. -/
lemma dual_separate (f : α → Module.Dual K V) (hi : Function.Injective f) (hn : ∀ i, f i ≠ 0) :
    ∃ z : V, (∀ i, f i z ≠ 0) ∧ Function.Injective (fun i ↦ f i z) := by
  classical
  let g : α ⊕ {p : α × α // p.1 ≠ p.2} → Module.Dual K V := Sum.elim f fun p ↦ f p.val.1 - f p.val.2
  have hg i : g i ≠ 0 := by
    rcases i with i | p
    · exact hn i
    · exact sub_ne_zero.mpr (hi.ne p.2)
  obtain ⟨z,hz⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists g fun i ↦ by
    by_contra! h
    exact hg i (LinearMap.ext h)
  refine ⟨z,fun i ↦ hz (.inl i),?_⟩
  intro i j hij
  by_contra h
  exact hz (.inr ⟨(i,j),h⟩) (sub_eq_zero.mpr hij)

/-- A nonzero polynomial on a vector space, described in arbitrary linear coordinates,
contains at most its total degree many distinct affine hyperplanes. The hyperplanes
here are normalized at the nonvanishing base point, so they are described by the level
`1` of distinct nonzero forms on its displacement. -/
theorem hyperplanes_le (P : MvPolynomial σ K) (L : V →ₗ[K] σ → K)
    (w : V) (h₀ : eval (L w) P ≠ 0) (f : α → Module.Dual K V) (hi : Function.Injective f)
    (hn : ∀ i, f i ≠ 0) (h : ∀ i z, f i z = 1 → eval (L (w+z)) P = 0) :
    Fintype.card α ≤ P.totalDegree := by
  classical
  obtain ⟨z,hz,hinj⟩ := dual_separate f hi hn
  let u (i : α) := (f i z)⁻¹
  let F := onLine P (L w) (L z)
  have hF : F ≠ 0 := onLine_ne _ _ _ h₀
  have hu : Function.Injective u := inv_injective.comp hinj
  have hr (i : α) : F.IsRoot (u i) := by
    rw [Polynomial.IsRoot.def, show F = _ from rfl, eval_onLine]
    have hh := h i ((u i) • z) (by simp [u,hz i,smul_eq_mul])
    convert! hh using 2
    apply congrArg eval
    ext j
    simp [smul_eq_mul]
  have hcard : (Finset.univ.image u).card = Fintype.card α := by rw [card_image_of_injective _ hu,card_univ]
  rw [← hcard]
  apply (Polynomial.card_le_degree_of_subset_roots (p := F) ?_).trans (onLine_degree ..)
  intro c hc
  obtain ⟨i,_,rfl⟩ := mem_image.mp (Finset.mem_val.mp hc)
  exact (Polynomial.mem_roots hF).mpr (hr i)

/-- The common affine value version (its point with a nonzero polynomial test
can have any values under the forms). -/
theorem affine_hyperplanes_le (P : MvPolynomial σ K) (L : V →ₗ[K] σ → K)
    (w : V) (h₀ : eval (L w) P ≠ 0) (f : α → Module.Dual K V) (hi : Function.Injective f)
    (hn : ∀ i, f i ≠ 0) (h : ∀ i z, f i z = 1 → eval (L z) P = 0) :
    Fintype.card α ≤ P.totalDegree := by
  have hneq i : 1 - f i w ≠ 0 := sub_ne_zero.mpr fun hh ↦ h₀ (h i w hh.symm)
  let c (i : α) := (1-f i w)⁻¹
  let g (i : α) := c i • f i
  have hc i : c i ≠ 0 := inv_ne_zero (hneq i)
  apply hyperplanes_le P L w h₀ g _ _ _
  · intro i j h'
    have hh := congrArg (fun h : Module.Dual K V ↦ h w) h'
    change (1-f i w)⁻¹ * f i w = (1-f j w)⁻¹ * f j w at hh
    field_simp [hneq] at hh
    have he : f i w = f j w := by linear_combination hh
    have hce : c i = c j := congrArg (fun z : K ↦ (1-z)⁻¹) he
    apply hi
    change c i • f i = c j • f j at h'
    rw [← hce] at h'
    exact (smul_right_injective _ (hc i)) h'
  · intro i
    exact smul_ne_zero (hc i) (hn i)
  · intro i z hx
    apply h
    change (1-f i w)⁻¹ * f i z = 1 at hx
    field_simp [hneq] at hx
    rw [map_add]
    linear_combination hx

end Hyperplanes

/-- The affine map on the displacement fiber used to test hyperplane containment. -/
noncomputable def wedgeRight (l : ι → K) : (ι → K) →ₗ[K] ι × ι → K where
  toFun := wedge l
  map_add' x y := by funext i; dsimp [wedge]; ring
  map_smul' r x := by funext i; simp only [wedge,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

/-- Bounded exceptional tests at *each* nonexceptional displacement direction. -/
theorem nonexceptional_fiber [Infinite K] {α : Type*} [Fintype α] (P : MvPolynomial (ι × ι) K)
    (l : ι → K) (hl : ¬ Exceptional P l) (f : α → Module.Dual K (ι → K)) (hi : Function.Injective f)
    (hn : ∀ i, f i ≠ 0) (h : ∀ i z, f i z = 1 → eval (wedge l z) P = 0) :
    Fintype.card α ≤ P.totalDegree := by
  have ⟨w,hw⟩ : ∃ w, eval (wedge l w) P ≠ 0 := by simpa [Exceptional] using hl
  apply affine_hyperplanes_le P (wedgeRight l) w hw f hi hn h

end Erdos1083.SkewWall
