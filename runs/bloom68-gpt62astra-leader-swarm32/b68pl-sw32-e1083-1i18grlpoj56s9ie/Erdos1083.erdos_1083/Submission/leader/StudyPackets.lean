import Submission.PacketForcing
/-!
# Linear quaternion packets for Euclidean three-space and its unit-sphere counterpart

Euclidean points are pure quaternions.  Unit quaternions parametrize points
on the round three-sphere.  In both geometries the packet of one label, and
the generator encoding one isometry of the opposite parity, are parametrized
by linear maps into `ℍ × ℍ`.
-/
noncomputable section
open scoped Quaternion RealInnerProductSpace
namespace Erdos1083.StudyPackets
open PacketForcing

/-- Distinct directions, including scale but ignoring choice of representatives. -/
def SeparateDirs {E ι : Type*} [SMul ℝ E] (v : ι → E) : Prop :=
  ∀ i j, (∃ c : ℝ, v i = c • v j) → i = j

lemma proportional_of_inner_ker_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : V} (hb : b ≠ 0) (h : ((innerₗ V) a).ker = ((innerₗ V) b).ker) :
    ∃ c : ℝ, a = c • b := by
  have hpos : ⟪b,b⟫ ≠ 0 := (real_inner_self_pos.mpr hb).ne'
  refine ⟨⟪a,b⟫ / ⟪b,b⟫, ext_inner_right ℝ fun w => ?_⟩
  let z := w - (⟪b,w⟫ / ⟪b,b⟫) • b
  have hz : z ∈ ((innerₗ V) b).ker := by
    change ⟪b, w - _ • b⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, div_mul_cancel₀ _ hpos, sub_self]
  rw [← h] at hz
  change ⟪a, w - _ • b⟫ = 0 at hz
  rw [inner_sub_right, real_inner_smul_right, sub_eq_zero] at hz
  rw [real_inner_smul_left, hz]
  ring

theorem ker_inner_injective {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : ι → V} (hn : ∀ i, v i ≠ 0) (h : SeparateDirs v) :
    Function.Injective (fun i => ((innerₗ V) (v i)).ker) :=
  fun i j e => h i j (proportional_of_inner_ker_eq (hn j) e)

/-- Ordinary scalar and vector parts as linear maps. -/
def reL : ℍ →ₗ[ℝ] ℝ := QuaternionAlgebra.reₗ _ _ _
def imL : ℍ →ₗ[ℝ] ℍ where
  toFun q := q.im
  map_add' := Quaternion.im_add
  map_smul' s q := Quaternion.im_smul q s

def starL : ℍ →ₗ[ℝ] ℍ where
  toFun := star
  map_add' := star_add
  map_smul' := Quaternion.star_smul

lemma re_mul_comm (p q : ℍ) : (p*q).re = (q*p).re := by
  simp only [Quaternion.re_mul]
  ring

lemma re_star_mul (p q : ℍ) : (star p * q).re = ⟪p,q⟫ := by
  rw [Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

lemma re_inv_mul (r q : ℍ) : (r⁻¹*q).re = (Quaternion.normSq r)⁻¹ * ⟪r,q⟫ := by
  rw [Quaternion.inv_def, smul_mul_assoc, Quaternion.re_smul, re_star_mul, smul_eq_mul]

lemma inner_inv_mul (a r q : ℍ) : ⟪a,r⁻¹*q⟫ = (Quaternion.normSq r)⁻¹ * ⟪r*a,q⟫ := by
  rw [Quaternion.inv_def, smul_mul_assoc, real_inner_smul_right]
  congr 1
  rw [← re_star_mul a, ← re_star_mul (r*a), star_mul, mul_assoc]

/-- Euclidean generator of a single label; second coordinate is twice the Study dual quaternion. -/
def euPacket (a b : ℍ) : ℍ →ₗ[ℝ] ℍ × ℍ :=
  LinearMap.id.prod (LinearMap.mulLeft ℝ b - LinearMap.mulRight ℝ a)

/-- Generator of the improper motion `x ↦ -r x r⁻¹ + t` in the proper Study chart. -/
def euGen (r t : ℍ) : ℍ →ₗ[ℝ] ℍ × ℍ :=
  ((LinearMap.mulLeft ℝ r).comp imL).prod
    (((LinearMap.mulLeft ℝ (t*r)).comp imL) + reL.smulRight ((2:ℝ) • r))

@[simp] theorem euPacket_apply (a b q : ℍ) : euPacket a b q = (q,b*q-q*a) := rfl
@[simp] theorem euGen_apply (r t u : ℍ) : euGen r t u =
    (r*u.im,(t*r)*u.im + u.re • ((2 : ℝ) • r)) := rfl

lemma anticommutator_imag (a v : ℍ) (ha : a.re = 0) (hv : v.re = 0) :
    a*v + v*a = -(↑(2 * ⟪a,v⟫) : ℍ) := by
  have h := Quaternion.self_add_star' (a * star v)
  change a * star v + star (a * star v) = ↑(2 * ⟪a,v⟫) at h
  rw [star_mul, star_star, Quaternion.star_eq_neg.mpr ha, Quaternion.star_eq_neg.mpr hv,
    mul_neg, mul_neg] at h
  rw [← h]
  abel

lemma inner_im_of_pure (a u : ℍ) (ha : a.re = 0) : ⟪a,u.im⟫ = ⟪a,u⟫ := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_im, Quaternion.imI_im,
    Quaternion.imJ_im, Quaternion.imK_im, ha, zero_mul]

lemma inner_one_quat (u : ℍ) : ⟪1,u⟫ = u.re := by simp [Quaternion.inner_def]

/-- When the motion matches the label, the two linear sheets coincide on a hyperplane. -/
theorem eu_incidence (a b r t u : ℍ) (ha : a.re = 0)
    (hmatch : b*r = t*r-r*a) (hplane : ⟪1-a,u⟫ = 0) :
    euPacket a b (r*u.im) = euGen r t u := by
  rw [inner_sub_left, inner_one_quat, sub_eq_zero] at hplane
  rw [← inner_im_of_pure a u ha] at hplane
  simp only [euPacket_apply, euGen_apply, Prod.mk.injEq, true_and]
  calc
    b * (r*u.im) - r*u.im*a = (t*r)*u.im - r*(a*u.im + u.im*a) := by
      rw [← mul_assoc, hmatch]; noncomm_ring
    _ = _ := by rw [anticommutator_imag _ _ ha (Quaternion.re_im _), mul_neg, sub_neg_eq_add,
                    Quaternion.mul_coe_eq_smul, smul_smul, hplane, mul_comm (2:ℝ)]

/-- Distinct Euclidean points give distinct forms `w ↦ ⟪1-a,w⟫` up to proportionality. -/
theorem euNormals_separate {ι : Type*} {a : ι → ℍ} (ha : ∀ i, (a i).re = 0)
    (hi : Function.Injective a) : SeparateDirs (fun i => 1 - a i) := by
  intro i j h
  obtain ⟨c,hc⟩ := h
  have hc1 := congrArg (fun z : ℍ => z.re) hc
  change (1-a i).re = (c • (1-a j)).re at hc1
  simp [ha] at hc1
  rw [← hc1, one_smul] at hc
  exact hi (sub_right_inj.mp hc)

theorem force_euGenerator {D : ℕ} {ι : Type*} [Fintype ι]
    {W : ℍ × ℍ → ℝ} (hw : LineDegreeLE D W) (a b : ι → ℍ)
    (ha : ∀ i, (a i).re = 0) (hinj : Function.Injective a) (r t : ℍ)
    (hmatch : ∀ i, b i*r = t*r-r*a i) (hblue : ∀ i q, W (euPacket (a i) (b i) q) = 0)
    (hrich : D < Fintype.card ι) : ∀ u, W (euGen r t u) = 0 := by
  intro u
  by_contra h
  apply (not_le_of_gt hrich)
  apply hyperplane_card_le (W ∘ euGen r t) (hw.comp _) ⟨u,h⟩ (fun i => innerₗ ℍ (1-a i))
  · apply ker_inner_injective _ (euNormals_separate ha hinj)
    intro i eq
    have := congrArg (fun z : ℍ => z.re) eq
    simp [ha] at this
  · intro i v hP
    change W (euGen r t v) = 0
    rw [← eu_incidence (a i) (b i) r t v (ha i) (hmatch i) hP]
    exact hblue i _

lemma eu_red_incidence (a b r t q : ℍ) (ha : a.re=0) (hr : r≠0)
    (hmatch : b*r = t*r-r*a) (hP : ⟪r,q⟫ = 0) : ∃ u, euPacket a b q = euGen r t u := by
  let v := r⁻¹*q
  have hv : v.re = 0 := by simp only [v, re_inv_mul, hP, mul_zero]
  let u : ℍ := ↑(⟪a,v⟫) + v
  have huim : u.im = v := by simp [u, ← Quaternion.sub_re_self v, hv]
  have hure : u.re = ⟪a,v⟫ := by simp [u, hv]
  have hp : ⟪1-a,u⟫ = 0 := by
    rw [inner_sub_left, inner_one_quat, ← inner_im_of_pure a u ha, hure, huim, sub_self]
  refine ⟨u, ?_⟩
  simpa [huim,v, mul_inv_cancel_left₀ hr] using eu_incidence a b r t u ha hmatch hp

theorem eu_red_card_le {ι : Type*} [Fintype ι] {D : ℕ}
    {W : ℍ × ℍ → ℝ} (hw : LineDegreeLE D W) (a b : ℍ) (ha : a.re=0)
    (hred : ∃ q, W (euPacket a b q) ≠ 0)
    (r t : ι → ℍ) (hr : ∀ i, r i ≠ 0) (hi : SeparateDirs r)
    (hmatch : ∀ i, b*(r i) = t i*r i-r i*a)
    (hforce : ∀ i u, W (euGen (r i) (t i) u) = 0) : Fintype.card ι ≤ D := by
  apply hyperplane_card_le (W ∘ euPacket a b) (hw.comp _) hred
    (fun i => innerₗ ℍ (r i)) (ker_inner_injective hr hi)
  intro i q hq
  obtain ⟨u,h⟩ := eu_red_incidence a b (r i) (t i) q ha (hr i) (hmatch i) hq
  exact (congrArg W h).trans (hforce i u)

/-- The proper motion `(l,r): x ↦ l x r⁻¹` matches `a ↦ b` precisely when
`(l,r)` lies on this four-dimensional linear packet, assuming all unit. -/
def sphPacket (a b : ℍ) : ℍ →ₗ[ℝ] ℍ × ℍ :=
  (((LinearMap.mulRight ℝ (star a)).comp (LinearMap.mulLeft ℝ b))).prod LinearMap.id

/-- The reflection-coset generator associated to the motion `x ↦ l * star x * r⁻¹`. -/
def sphGen (l r : ℍ) : ℍ →ₗ[ℝ] ℍ × ℍ :=
  (-((LinearMap.mulLeft ℝ l).comp starL)).prod (LinearMap.mulLeft ℝ r)

@[simp] theorem sphPacket_apply (a b w : ℍ) : sphPacket a b w = (b*w*star a,w) := rfl
@[simp] theorem sphGen_apply (l r w : ℍ) : sphGen l r w = (-(l * star w),r*w) := rfl

theorem sph_incidence (a b l r w : ℍ) (ha : Quaternion.normSq a = 1)
    (hmatch : b*r = l*star a) (hplane : ⟪a,w⟫ = 0) :
    sphPacket a b (r*w) = sphGen l r w := by
  have hp : star w * a = -(star a * w) := by
    simpa only [star_mul, star_star] using
      (Quaternion.star_eq_neg.mpr ((re_star_mul a w).trans hplane))
  have hp' : star a * w = -(star w * a) := by rw [hp, neg_neg]
  simp only [sphPacket_apply, sphGen_apply, Prod.mk.injEq, and_true]
  rw [← mul_assoc b, hmatch, mul_assoc l, hp', mul_neg, neg_mul, mul_assoc l,
    mul_assoc (star w), Quaternion.self_mul_star, ha, Quaternion.coe_one, mul_one]

theorem force_sphGenerator {D : ℕ} {ι : Type*} [Fintype ι]
    {W : ℍ × ℍ → ℝ} (hw : LineDegreeLE D W) (a b : ι → ℍ)
    (ha : ∀ i, Quaternion.normSq (a i) = 1) (hinj : SeparateDirs a) (l r : ℍ)
    (hmatch : ∀ i, b i*r = l*star (a i))
    (hblue : ∀ i w, W (sphPacket (a i) (b i) w) = 0)
    (hrich : D < Fintype.card ι) : ∀ w, W (sphGen l r w) = 0 := by
  intro w
  by_contra h
  apply (not_le_of_gt hrich)
  apply hyperplane_card_le (W ∘ sphGen l r) (hw.comp _) ⟨w,h⟩ (fun i => innerₗ ℍ (a i))
  · apply ker_inner_injective _ hinj
    intro i hi
    have := ha i
    simp [hi] at this
  · intro i v hP
    exact (congrArg W (sph_incidence (a i) (b i) l r v (ha i) (hmatch i) hP)).symm.trans
      (hblue i _)

lemma SeparateDirs.mulRight {ι : Type*} {r : ι → ℍ} (hi : SeparateDirs r) {a : ℍ}
    (ha : a ≠ 0) : SeparateDirs (fun i => r i*a) := by
  intro i j h
  obtain ⟨c,hc⟩ := h
  refine hi i j ⟨c, mul_right_cancel₀ ha ?_⟩
  simpa only [smul_mul_assoc] using hc

theorem sph_red_card_le {ι : Type*} [Fintype ι] {D : ℕ}
    {W : ℍ × ℍ → ℝ} (hw : LineDegreeLE D W) (a b : ℍ) (ha : Quaternion.normSq a=1)
    (hred : ∃ q, W (sphPacket a b q) ≠ 0)
    (l r : ι → ℍ) (hr : ∀ i, r i ≠ 0) (hi : SeparateDirs r)
    (hmatch : ∀ i, b*r i = l i*star a)
    (hforce : ∀ i w, W (sphGen (l i) (r i) w) = 0) : Fintype.card ι ≤ D := by
  have ha' : a ≠ 0 := by rintro rfl; simp at ha
  apply hyperplane_card_le (W ∘ sphPacket a b) (hw.comp _) hred
    (fun i => innerₗ ℍ (r i*a)) (ker_inner_injective (fun i => mul_ne_zero (hr i) ha')
      (hi.mulRight ha'))
  intro i q hP
  let w := (r i)⁻¹*q
  have hwP : ⟪a,w⟫ = 0 := by
    change ⟪r i*a,q⟫ = 0 at hP
    rw [show w = _ from rfl, inner_inv_mul, hP, mul_zero]
  have h := sph_incidence a b (l i) (r i) w ha (hmatch i) hwP
  have he : r i*w = q := mul_inv_cancel_left₀ (hr i) q
  rw [he] at h
  exact (congrArg W h).trans (hforce i w)

/-- Change of motion coordinates taking spherical unit-quaternion packets on a chart to Euclidean
packets. The linear change is the same for every label; there is no dependence on an incidence. -/
def packetChart : (ℍ × ℍ) →ₗ[ℝ] (ℍ × ℍ) :=
  ((LinearMap.fst ℝ ℍ ℍ)+(LinearMap.snd ℝ ℍ ℍ)).prod
    ((LinearMap.fst ℝ ℍ ℍ)-(LinearMap.snd ℝ ℍ ℍ))

@[simp] theorem packetChart_apply (l v : ℍ) : packetChart (l,v) = (l+v,l-v) := rfl

lemma chart_compatibility_id (a b l v : ℍ) :
    (a.re + b.re) • (l-v) = (l*a - b*v) + (star b*l - v*star a) +
      (b.im*(l+v) - (l+v)*a.im) := by
  simp only [← Quaternion.sub_re_self, Quaternion.star_eq_two_re_sub,
    mul_sub, sub_mul, add_mul, mul_add, Quaternion.coe_mul_eq_smul,
    Quaternion.mul_coe_eq_smul, two_mul, add_smul, smul_sub]
  abel

def chartSrc (a b : ℍ) := (a.re + b.re)⁻¹ • a.im
def chartTgt (a b : ℍ) := (a.re + b.re)⁻¹ • b.im

/-- Pointwise version of the sphere-to-Euclidean transfer of packet restrictions. -/
theorem chart_sphPacket (a b v : ℍ) (ha : Quaternion.normSq a=1) (hb : Quaternion.normSq b=1)
    (hd : a.re+b.re ≠ 0) :
    packetChart (sphPacket a b v) = euPacket (chartSrc a b) (chartTgt a b) ((b*v*star a)+v) := by
  let l := b*v*star a
  have he1 : l*a=b*v := by
    dsimp [l]; rw [mul_assoc (b*v), Quaternion.star_mul_self, ha, Quaternion.coe_one, mul_one]
  have he2 : star b*l=v*star a := by
    dsimp [l]; rw [← mul_assoc, ← mul_assoc, Quaternion.star_mul_self, hb,
      Quaternion.coe_one, one_mul]
  have h := chart_compatibility_id a b l v
  rw [he1, he2, sub_self, sub_self, zero_add, zero_add] at h
  have h' := congrArg (fun e : ℍ => (a.re+b.re)⁻¹ • e) h
  rw [inv_smul_smul₀ hd] at h'
  change (l+v,l-v) = (l+v, _)
  rw [Prod.mk.injEq]
  refine ⟨rfl,?_⟩
  change l-v = chartTgt a b * (l+v) - (l+v)* chartSrc a b
  simpa only [euPacket_apply, chartSrc, chartTgt, smul_sub, smul_mul_assoc, mul_smul_comm] using h'

/-- All of a Euclidean packet, not just a slice, is obtained in the chart.  This allows
restriction rank, interpolation, and vanishing of walls to transfer between the charts. -/
theorem range_chart_sphPacket (a b : ℍ) (ha : Quaternion.normSq a=1) (hb : Quaternion.normSq b=1)
    (hd : a.re+b.re ≠ 0) :
    Set.range (fun v => packetChart (sphPacket a b v)) =
      Set.range (euPacket (chartSrc a b) (chartTgt a b)) := by
  let L : ℍ →ₗ[ℝ] ℍ := (LinearMap.fst ℝ ℍ ℍ).comp (packetChart.comp (sphPacket a b))
  have he (v : ℍ) : L v = (b*v*star a)+v := rfl
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
    intro v hv
    have h := chart_sphPacket a b v ha hb hd
    rw [← he, hv, map_zero] at h
    have h2 := congrArg Prod.snd h
    change b*v*star a - v = 0 at h2
    rw [he, sub_eq_zero.mp h2, ← two_smul ℝ, smul_eq_zero] at hv
    exact hv.resolve_left (by norm_num)
  have hs := LinearMap.surjective_of_injective hi
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,(chart_sphPacket a b v ha hb hd).symm⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨v,rfl⟩ := hs q
    exact ⟨v,chart_sphPacket a b v ha hb hd⟩

end Erdos1083.StudyPackets
