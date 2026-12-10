import Submission.Sphere3CountInput
import Submission.ShiftedDimension
import Submission.QuaternionMotions
import Submission.StudyPointBound
import Submission.DistanceEstimateImports
import Submission.StudyMoment
import Submission.RealSignedRank
import Submission.LightCayley

/-! # Motion Moment Packets and its supporting estimates -/

section File_WittMotionBridge
/-  # Actual motion graphs between a finite sphere cloud and its Witt chart -/
namespace Erdos1083.SphericalCoordinates
open WittStereographic
open scoped RealInnerProductSpace BigOperators
variable {d : ℕ}
abbrev AffMotion (d : ℕ) := E d ≃ᵃⁱ[ℝ] E d
abbrev HomSite (d : ℕ) := ℝ × V d
noncomputable def src (R : Frame d) (p : E (d+1) × E (d+1)) : E d := WithLp.toLp 2 (affine R p).1
noncomputable def dst (R : Frame d) (p : E (d+1) × E (d+1)) : E d := WithLp.toLp 2 (affine R p).2
noncomputable def rot (g : AffMotion d) : V d ≃ₗ[ℝ] V d :=
  let e := WithLp.linearEquiv 2 ℝ (V d)
  (e.symm.trans g.linearIsometryEquiv.toLinearEquiv).trans e
theorem B_norm_sq (x : V d) : B d x x = ‖(WithLp.toLp 2 x : E d)‖ ^ 2 :=
  real_inner_self_eq_norm_sq (WithLp.toLp 2 x : E d)
theorem rot_preserves (g : AffMotion d) (x : V d) : B d (rot g x) (rot g x) = B d x x := by
  rw [B_norm_sq,B_norm_sq]
  change ‖g.linearIsometryEquiv (WithLp.toLp 2 x : E d)‖^2 = _
  rw [LinearIsometryEquiv.norm_map]
theorem B_denom (x : V d) : 1+B d x x ≠ 0 := by rw [B_norm_sq]; positivity
theorem eval_affMotion (g : AffMotion d) (x : E d) : (g x).ofLp = rot g x.ofLp + (g 0).ofLp := by
  have h := g.map_vadd 0 x
  change g (x+0) = g.linearIsometryEquiv x + g 0 at h
  rw [add_zero] at h
  exact congrArg WithLp.ofLp h
noncomputable def liftMotion (R : Frame d) (g : AffMotion d) : Frame d := by
  let m := motionEquiv (B d) (rot g) (g 0).ofLp (B_denom _)
  let h := ((frameSplit R).trans m).trans (frameSplit R).symm
  refine ⟨h,fun x => ?_⟩
  have hd : frameSplit R (h x) = motionLinear (B d) (rot g) (g 0).ofLp (frameSplit R x) :=
    (frameSplit R).apply_symm_apply _
  have hq := motionLinear_qf (B d) (B_symm d) (rot g) (g 0).ofLp (rot_preserves g) (B_denom _) (frameSplit R x)
  rw [← hd, dot_frame, dot_frame, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hq
  nlinarith [norm_nonneg (h x), norm_nonneg x]
@[simp] theorem split_liftMotion (R : Frame d) (g : AffMotion d) (x : E (d+1)) :
    frameSplit R (liftMotion R g x) = motionLinear (B d) (rot g) (g 0).ofLp (frameSplit R x) :=
  (frameSplit R).apply_symm_apply _
theorem liftMotion_matches {P : Finset (E (d+1))} (hp : UnitCloud P) {R : Frame d} (hg : Good R P)
    (g : AffMotion d) {p : E (d+1) × E (d+1)} (h : p∈P×ˢP) :
    liftMotion R g p.1 = p.2 ↔ g (src R p) = dst R p := by
  rw [← (frameSplit R).injective.eq_iff, split_liftMotion]
  have hc := compact_graph_iff (B d) (B_symm d) (rot g) (g 0).ofLp (rot_preserves g) (B_denom _)
    (label_null hp R h) (hg.pair _ (Finset.mem_product.mp h).1 _ (Finset.mem_product.mp h).2)
  change (motionLinear (B d) (rot g) (g 0).ofLp (label R p).1 = (label R p).2) ↔ _
  rw [hc, ← (WithLp.ofLp_injective 2).eq_iff, eval_affMotion g (src R p)]
  exact eq_comm
noncomputable def block (R H : Frame d) : HomSite d ≃ₗ[ℝ] HomSite d :=
  ((frameSplit R).symm.trans H.toLinearEquiv).trans (frameSplit R)
@[simp] theorem block_split (R H : Frame d) (x : E (d+1)) :
    block R H (frameSplit R x) = frameSplit R (H x) := by simp [block]
@[simp] theorem block_dot (R H : Frame d) (x y : HomSite d) :
    dot (B d) (block R H x) (block R H y) = dot (B d) x y := by
  obtain ⟨u,rfl⟩ := (frameSplit R).surjective x
  obtain ⟨v,rfl⟩ := (frameSplit R).surjective y
  rw [block_split,block_split,dot_frame,dot_frame,H.inner_map_map]
def Admissible (R H : Frame d) : Prop := 1 + (block R H ((1:ℝ),(0:V d))).1 ≠ 0
noncomputable def anchor (R : Frame d) (p : E (d+1) × E (d+1)) (O : E d ≃ₗᵢ[ℝ] E d) : AffMotion d :=
  O.toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ (E d) (dst R p - O (src R p)))
noncomputable def sphereBag (H : Frame d) (Z : Finset (E (d+1) × E (d+1))) :=
  Z.filter fun p => H p.1 = p.2
noncomputable def wittBag (R : Frame d) (g : AffMotion d) (Z : Finset (E (d+1) × E (d+1))) :=
  Z.filter fun p => g (src R p) = dst R p
end Erdos1083.SphericalCoordinates
end File_WittMotionBridge

section File_SphericalExceptional
/-  # Actual spherical occupancy of exceptional maximal-null planes in the shifted frame -/
namespace Erdos1083.SphericalExceptional
open SphericalCoordinates WittPivot WittPivot.Plane ExceptionalCover MvPolynomial
variable {d : ℕ} {k : Type*} [Field k] [CharZero k] [Algebra k ℂ]
abbrev Tag (d : ℕ) := E (d+1) × E (d+1)
abbrev OMap (d : ℕ) := E d ≃ₗᵢ[ℝ] E d
noncomputable def dataPair (R : Frame d) (L M : OMap d) (p : Tag d) : E d × E d :=
  (L (src R p),M (dst R p))
noncomputable def act (H : Frame d) (x : E (d+1)) : E (d+1) := H x
noncomputable def diffPair (R : Frame d) (L M : OMap d) (p q : Tag d) : E d × E d :=
  dataPair R L M q - dataPair R L M p
section Shifted
open ExceptionalEuclidean (actualIDE genericIDE)
variable {C F J : Type*} [Field C] [Field F] [Field J] [Algebra k C] [Algebra ℂ C] [IsScalarTower k ℂ C]
  [Algebra C J] [Algebra k F] [Algebra F J] [Algebra k J] [IsScalarTower k F J] [IsScalarTower k C J]
end Shifted
end Erdos1083.SphericalExceptional
end File_SphericalExceptional

section File_CongruenceClipping
/-  # Maximal-null clipping from pairwise congruence, without equations for the plane -/
namespace Erdos1083.CongruenceClipping
open SphericalCoordinates ExceptionalCover
variable {n : ℕ} {X Γ ι K : Type*}
structure Chart (n : ℕ) (P : Finset X) (act : Γ → X → X) where
  x : X × X → E n
  y : X × X → E n
  faithful : ∀ H, Function.Injective (act H)
  realize : ∀ g : AffMotion n, ∃ H : Γ, ∀ p ∈ P ×ˢ P, g (x p) = y p → Hits act H p
section Tests
variable [Field K]
def sqDiff (x y : Fin n → K) : K := ∑ j, (x j - y j)^2
variable (ρ : ℝ →+* K)
theorem sqDiff_co (x y : E n) : sqDiff (ρ ∘ x.ofLp) (ρ ∘ y.ofLp) = ρ (dist x y ^ 2) := by
  simp only [sqDiff,Function.comp_apply,EuclideanSpace.dist_sq_eq,Real.dist_eq,sq_abs,map_sum,map_pow,map_sub]
def PointCongruent (a b : ι → Fin n → K) (Z : Finset ι) : Prop :=
  ∀ i ∈ Z, ∀ j ∈ Z, sqDiff (a i) (a j) = sqDiff (b i) (b j)
def RayCongruent (u v : ι → Fin n → K) (Z : Finset ι) : Prop :=
  ∀ i ∈ Z, ∀ r : K, ∀ j ∈ Z, ∀ t : K, sqDiff (r • u i) (t • u j) = sqDiff (r • v i) (t • v j)
def Normalized (u v a b : ι → Fin n → K) (Z : Finset ι) : Prop :=
  ∀ i ∈ Z, ∃ c : K, c ≠ 0 ∧ u i = c • a i ∧ v i = c • b i
theorem RayCongruent.descale {u v a b : ι → Fin n → K} {Z : Finset ι}
    (h : RayCongruent u v Z) (hc : Normalized u v a b Z) : RayCongruent a b Z := by
  intro i hi r j hj t
  obtain ⟨ci,hci,hui,hvi⟩ := hc i hi
  obtain ⟨cj,hcj,huj,hvj⟩ := hc j hj
  simpa only [hui,hvi,huj,hvj,smul_smul,div_mul_cancel₀ r hci,div_mul_cancel₀ t hcj]
    using h i hi (r/ci) j hj (t/cj)
theorem sqDiff_sub (x y c : Fin n → K) : sqDiff (x-c) (y-c) = sqDiff x y := by
  simp only [sqDiff,Pi.sub_apply,sub_sub_sub_cancel_right]
theorem sqDiff_zero (x c : Fin n → K) : sqDiff (x-c) 0 = sqDiff x c := by
  simp only [sqDiff,Pi.sub_apply,Pi.zero_apply,sub_zero]
theorem sqDiff_comm (x y : Fin n → K) : sqDiff x y = sqDiff y x := by
  exact Finset.sum_congr rfl fun j _ => by ring
variable {k : Type*} [Field k] [CharZero k] [Algebra k K]
end Tests
namespace Chart
variable {P : Finset X} {act : Γ → X → X} (C : Chart n P act)
variable [Field K] (ρ : ℝ →+* K)
def a (p : X × X) : Fin n → K := ρ ∘ (C.x p).ofLp
def b (p : X × X) : Fin n → K := ρ ∘ (C.y p).ofLp
theorem matches_of_point {Z : Finset ι} (tag : ι → X × X) (hP : ∀ i∈Z, tag i ∈ P ×ˢ P)
    (hc : PointCongruent (C.a ρ ∘ tag) (C.b ρ ∘ tag) Z) :
    ∃ H, ∀ i∈Z, Hits act H (tag i) := by
  let A := (fun i => (C.x (tag i),C.y (tag i))) '' (↑Z : Set ι)
  have h : ∀ p∈A, ∀ q∈A, NullPairs.EqualDist p q := by
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    apply ρ.injective
    simpa only [Function.comp_apply,a,b,sqDiff_co] using hc i hi j hj
  obtain ⟨g,hg⟩ := NullPairs.exists_motion h
  obtain ⟨H,hH⟩ := C.realize g
  exact ⟨H, fun i hi => hH _ (hP i hi) (hg _ ⟨i,hi,rfl⟩)⟩
theorem matches_of_ray {p : X × X} (hp : p∈P×ˢP) {Z : Finset ι} (tag : ι → X × X)
    (hP : ∀ i∈Z, tag i ∈ P×ˢP) (u v : ι → Fin n → K)
    (hc : Normalized u v (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z)
    (hr : RayCongruent u v Z) : ∃ H, Hits act H p ∧ ∀ i∈Z, Hits act H (tag i) := by
  classical
  have h := hr.descale hc
  have h₁ (i) (hi : i∈Z) : sqDiff (C.a ρ (tag i)) (C.a ρ p) = sqDiff (C.b ρ (tag i)) (C.b ρ p) := by
    simpa only [one_smul,zero_smul,sqDiff_zero] using h i hi 1 i hi 0
  have h₂ (i) (hi : i∈Z) (j) (hj : j∈Z) : sqDiff (C.a ρ (tag i)) (C.a ρ (tag j)) =
      sqDiff (C.b ρ (tag i)) (C.b ρ (tag j)) := by
    simpa only [one_smul,sqDiff_sub] using h i hi 1 j hj 1
  let W := insert p (Z.image tag)
  have hW : W ⊆ P×ˢP := by
    apply Finset.insert_subset_iff.mpr ⟨hp,?_⟩
    rintro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact hP i hi
  obtain ⟨H,hH⟩ := C.matches_of_point ρ (Z:=W) id (fun _ hw => hW hw) (by
    intro q hq r hR
    simp only [W, Finset.mem_insert, Finset.mem_image] at hq hR
    rcases hq with e|⟨i,hi,e⟩
    · subst q
      rcases hR with e|⟨j,hj,e⟩
      · subst r; simp [sqDiff]
      · subst r; exact (sqDiff_comm ..).trans ((h₁ j hj).trans (sqDiff_comm ..))
    · subst q
      rcases hR with e|⟨j,hj,e⟩
      · subst r; exact h₁ i hi
      · subst r; exact h₂ i hi j hj)
  exact ⟨H,hH _ (Finset.mem_insert_self ..), fun i hi => hH _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem tag hi))⟩
include C in
theorem cap_of_matches {Z : Finset ι} {A B : Finset X} (tag : ι → X × X) (ht : Set.InjOn tag ↑Z)
    (hZ : ∀ i∈Z, tag i ∈ A×ˢB) {H : Γ} (hH : ∀ i∈Z, Hits act H (tag i)) :
    Z.card ≤ min A.card B.card := by
  have hfst : Set.InjOn (Prod.fst ∘ tag) ↑Z := by
    intro i hi j hj he
    exact ht hi hj (Prod.ext he ((hH i hi).symm.trans ((congrArg (act H) he).trans (hH j hj))))
  have hsnd : Set.InjOn (Prod.snd ∘ tag) ↑Z := by
    intro i hi j hj he
    exact ht hi hj (Prod.ext ((C.faithful H) ((hH i hi).trans (he.trans (hH j hj).symm))) he)
  exact le_min
    (Finset.card_le_card_of_injOn _ (fun i hi => (Finset.mem_product.mp (hZ i hi)).1) hfst)
    (Finset.card_le_card_of_injOn _ (fun i hi => (Finset.mem_product.mp (hZ i hi)).2) hsnd)
theorem point_cap {Z : Finset ι} {A B : Finset X} (tag : ι → X × X) (ht : Set.InjOn tag ↑Z)
    (hA : A ⊆ P) (hB : B ⊆ P) (hZ : ∀ i∈Z, tag i ∈ A×ˢB)
    (hc : PointCongruent (C.a ρ ∘ tag) (C.b ρ ∘ tag) Z) : Z.card ≤ min A.card B.card := by
  obtain ⟨H,hH⟩ := C.matches_of_point ρ tag (fun i hi => Finset.product_subset_product hA hB (hZ i hi)) hc
  exact C.cap_of_matches tag ht hZ hH
theorem ray_source_cap {p : X × X} (hp : p∈P×ˢP) {Z : Finset ι}
    (tag : ι → X × X) (ht : Set.InjOn tag ↑Z) (hZ : ∀ i∈Z, tag i ∈ P×ˢP) (u v : ι → Fin n → K)
    (hc : Normalized u v (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z)
    (hr : RayCongruent u v Z) : Z.card ≤ P.card := by
  obtain ⟨H,_,hH⟩ := C.matches_of_ray ρ hp tag hZ u v hc hr
  exact (C.cap_of_matches tag ht hZ hH).trans (min_le_left ..)
theorem ray_low_cap {p : X × X} (hp : p∈P×ˢP) {Z : Finset ι} {High : Γ → Prop} {T : ℕ}
    (tag : ι → X × X) (ht : Set.InjOn tag ↑Z) (hZ : ∀ i∈Z, tag i ∈ unhit P act High p)
    (hlow : ∀ H, ¬ High H → mass P P (act H) ≤ T) (u v : ι → Fin n → K)
    (hc : Normalized u v (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z)
    (hr : RayCongruent u v Z) : Z.card ≤ T := by
  classical
  obtain ⟨H,hpH,hH⟩ := C.matches_of_ray ρ hp tag (fun i hi => ((mem_unhit ..).mp (hZ i hi)).1) u v hc hr
  rw [← Finset.card_image_of_injOn ht]
  apply card_le_of_unhit _ hlow ⟨H,hpH,?_⟩
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact hZ i hi
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact hH i hi
end Chart
noncomputable def Chart.reorient {P : Finset X} {act : Γ → X → X} (C : Chart n P act) (L M : SphericalExceptional.OMap n) : Chart n P act where
  x p := L (C.x p)
  y p := M (C.y p)
  faithful := C.faithful
  realize g := by
    let G : AffMotion n := (L.toAffineIsometryEquiv.trans g).trans M.symm.toAffineIsometryEquiv
    obtain ⟨H,hH⟩ := C.realize G
    refine ⟨H, fun p hp he => hH p hp ?_⟩
    change M.symm (g (L (C.x p))) = C.y p
    rw [he, M.symm_apply_apply]
noncomputable def euclidean (P : Finset (E n)) : Chart n P ExceptionalEuclidean.act where
  x := Prod.fst
  y := Prod.snd
  faithful := fun H => H.injective
  realize := fun g => ⟨g,fun _ _ h => h⟩
noncomputable def spherical {P : Finset (E (n+1))} (hp : UnitCloud P) {R : Frame n} (hg : Good R P) :
    Chart n P SphericalExceptional.act where
  x := src R
  y := dst R
  faithful := fun H => H.injective
  realize := fun g => ⟨liftMotion R g, fun _ h hxy => (liftMotion_matches hp hg g h).mpr hxy⟩
end Erdos1083.CongruenceClipping
end File_CongruenceClipping

section File_SplitAxis
/-  # A coordinate reflection and the spherical secant scale -/
namespace Erdos1083.SplitAxis
open SphericalCoordinates
variable {n : ℕ}
noncomputable def flip (i0 : Fin n) : E n ≃ₗᵢ[ℝ] E n :=
  let f (v : E n) : E n := WithLp.toLp 2 fun j => if j = i0 then -v j else v j
  have hf : Function.Involutive f := by
    intro v
    ext j
    by_cases h : j = i0 <;> simp [f, h]
  { toFun := f
    invFun := f
    left_inv := hf
    right_inv := hf
    map_add' v w := by
      ext j
      by_cases h : j = i0 <;> simp [f, h, add_comm]
    map_smul' c v := by
      ext j
      by_cases h : j = i0 <;> simp [f, h]
    norm_map' v := by
      change ‖f v‖ = ‖v‖
      rw [EuclideanSpace.norm_eq (f v), EuclideanSpace.norm_eq v]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i0 <;> simp [f, h] }
@[simp] theorem flip_apply (i0 : Fin n) (v : E n) (j : Fin n) :
    flip i0 v j = if j = i0 then -v j else v j := rfl
noncomputable def signedFlip (i0 : Fin n) (s : Bool) : E n ≃ₗᵢ[ℝ] E n :=
  if s then flip i0 else .refl ℝ (E n)
@[simp] theorem signedFlip_apply (i0 : Fin n) (s : Bool) (v : E n) (j : Fin n) :
    signedFlip i0 s v j = if s = true ∧ j = i0 then -v j else v j := by
  cases s <;> simp [signedFlip]
theorem map_flip_zero {K : Type*} [Ring K] (ρ : ℝ →+* K) (v : E (n+1)) :
    ρ ∘ (flip 0 v).ofLp = Fin.cons (-ρ (v 0)) (Fin.tail (ρ ∘ v.ofLp)) := by
  funext j
  cases j using Fin.cases <;> simp [Function.comp_apply, Fin.tail_def, flip_apply]
end Erdos1083.SplitAxis
namespace Erdos1083.SphericalCoordinates
end Erdos1083.SphericalCoordinates
end File_SplitAxis

section File_PhysicalClipInputs
/-  # Hereditary physical clipping inputs for polarized point and ray charges -/
namespace Erdos1083.PhysicalClipInputs
open CongruenceClipping SphericalCoordinates ExceptionalCover CloudCharge
variable {ι X Γ : Type*} {k : Type} {n : ℕ} [Field k] {Q : Finset X} {act : Γ → X → X}
theorem ray_toll {r D m n : ℕ} (hd : 2 ≤ n) (h : r ≤ m*D^(n-2)) : r*D ≤ m*D^(n-1) := by
  calc
    _ ≤ (m*D^(n-2))*D := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Nat.mul_assoc, ← pow_succ, show n-2+1 = n-1 by omega]
theorem floor_threshold_le {n : ℕ} {θ ξ : ℝ} (hn : 1 ≤ n) (hθ : θ ≤ ξ) :
    ⌊(n:ℝ) ^ (2/3+θ)⌋₊ ≤ ⌈(n:ℝ) ^ (2/3+ξ)⌉₊ :=
  (Nat.floor_le_ceil _).trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)))
def splitRay (ρ : ℝ →+* k) (C : Chart n Q act) (p q : X × X) (t : k) : Fin n ⊕ Fin n → k :=
  Sum.elim (t • (C.b ρ q - C.b ρ p)) (t • (C.a ρ q - C.a ρ p))
def raw (C : Chart n Q act) (q : X × X) : Fin n ⊕ Fin n → ℝ := Sum.elim (C.y q).ofLp (C.x q).ofLp
theorem point (ρ : ℝ →+* k) (C : Chart n Q act) {A B : Finset X} (hA : A⊆Q) (hB : B⊆Q)
    {Z : Finset ι} (tag : ι → X × X) (hinj : Set.InjOn tag ↑Z) (hz : ∀ i∈Z, tag i∈A×ˢB)
    {D m : ℕ} (hbudget : min A.card B.card ≤ m*D^(n-1)) :
    PointClip Z (C.a ρ ∘ tag) (C.b ρ ∘ tag) D m := by
  intro U hU hnull
  refine (C.point_cap ρ tag (hinj.mono hU) hA hB (fun i hi => hz i (hU hi)) ?_).trans hbudget
  exact hnull
theorem root (ρ : ℝ →+* k) (C : Chart (n+1) Q act) {A B : Finset X} (hA : A⊆Q) (hB : B⊆Q)
    {Z : Finset ι} (tag : ι → X × X) (hinj : Set.InjOn tag ↑Z) (hz : ∀ i∈Z, tag i∈A×ˢB)
    {D m : ℕ} (hbudget : min A.card B.card ≤ m*D^n) :
    PointClip Z (C.a ρ ∘ tag) (fun i => Fin.cons (-(C.b ρ (tag i) 0)) (Fin.tail (C.b ρ (tag i)))) D m := by
  let J := C.reorient (.refl ℝ _) (SplitAxis.flip 0)
  have he : (J.b ρ ∘ tag) = (fun i => Fin.cons (-(C.b ρ (tag i) 0)) (Fin.tail (C.b ρ (tag i)))) :=
    funext fun i => SplitAxis.map_flip_zero ρ _
  rw [← he]
  exact point ρ J hA hB tag hinj hz (by simpa only [Nat.add_sub_cancel] using hbudget)
theorem rays (ρ : ℝ →+* k) (C : Chart n Q act) (p : X × X) (hp : p∈Q×ˢQ)
    {Z : Finset ι} (tag : ι → X × X) (hinj : Set.InjOn tag ↑Z) (hz : ∀ i∈Z, tag i∈Q×ˢQ)
    (u : ι → Fin n ⊕ Fin n → k)
    (hnorm : Normalized (fun i => u i ∘ Sum.inr) (fun i => u i ∘ Sum.inl)
      (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z)
    {D m : ℕ} (hd : 2≤n) (hbudget : Q.card ≤ m*D^(n-2)) : RayClip Z u D m := by
  intro U hU hnull
  have h := C.ray_source_cap ρ hp tag (hinj.mono hU) (fun i hi => hz i (hU hi))
    (fun i => u i ∘ Sum.inr) (fun i => u i ∘ Sum.inl) (fun i hi => hnorm i (hU hi))
    (fun i hi r j hj s => hnull i hi j hj r s)
  exact ray_toll hd (h.trans hbudget)
theorem low (ρ : ℝ →+* k) (C : Chart n Q act) (p : X × X) (hp : p∈Q×ˢQ) {High : Γ → Prop} {T : ℕ}
    {Z : Finset ι} (tag : ι → X × X) (hinj : Set.InjOn tag ↑Z) (hz : ∀ i∈Z, tag i ∈ unhit Q act High p)
    (hlow : ∀ H, ¬ High H → mass Q Q (act H) ≤ T) (u : ι → Fin n ⊕ Fin n → k)
    (hnorm : Normalized (fun i => u i ∘ Sum.inr) (fun i => u i ∘ Sum.inl)
      (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z)
    {D m : ℕ} (hd : 2≤n) (hbudget : T ≤ m*D^(n-2)) : RayClip Z u D m := by
  intro U hU hnull
  have h := C.ray_low_cap ρ hp tag (hinj.mono hU) (fun i hi => hz i (hU hi)) hlow
    (fun i => u i ∘ Sum.inr) (fun i => u i ∘ Sum.inl) (fun i hi => hnorm i (hU hi))
    (fun i hi r j hj s => hnull i hi j hj r s)
  exact ray_toll hd (h.trans hbudget)
theorem low_three (ρ : ℝ →+* k) (C : Chart 3 Q act) (p : X × X) (hp : p∈Q×ˢQ)
    {N D m : ℕ} {θ ξ : ℝ} (hN : 1 ≤ N) (hθ : θ ≤ ξ) (hd : ⌈(N : ℝ) ^ (2/3+ξ)⌉₊ ≤ D) (hm : 1 ≤ m)
    {Z : Finset ι} (tag : ι → X × X) (hinj : Set.InjOn tag ↑Z)
    (hz : ∀i∈Z,tag i∈unhit Q act (highAt Q act ((N:ℝ)^(2/3+θ))) p)
    (u : ι → Fin 3 ⊕ Fin 3 → k)
    (hnorm : Normalized (fun i => u i ∘ Sum.inr) (fun i => u i ∘ Sum.inl)
      (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z) : RayClip Z u D m := by
  refine low ρ C p hp tag hinj hz (low_le_floor Q act _) u hnorm (by decide) ?_
  simpa only [Nat.reduceSub, pow_one] using ((floor_threshold_le hN hθ).trans hd).trans (Nat.le_mul_of_pos_left D hm)
end Erdos1083.PhysicalClipInputs
end File_PhysicalClipInputs

section File_SphericalThreeTests
/-  # The four physical tests on the true three-dimensional spherical high-motion rows -/
noncomputable section
namespace Erdos1083.SphericalThreeTests
open SphericalCoordinates AngularFieldRank HouseholderRows HouseholderScale ExceptionalCover
open CongruenceClipping CloudCharge SphericalThreeMeasurements
variable {k K : Type} [Field k] [Field K] [Algebra k K]
private theorem restrict_marginal {ι ν : Type*} {f : ι → Fin 4 → ℝ} {D : ℕ}
    (h : Marginal f D) (g : ν → ι) : Marginal (fun i => f (g i)) D := by
  intro i
  obtain ⟨p,hp,hv,hz⟩ := h (g i)
  exact ⟨p,hp,hv,fun j => hz (g j)⟩
theorem eqd (ρ : ℝ →+* k) {Q : Finset (E 4)} (hu : UnitCloud Q) {R : Frame 3} (hg : Good R Q) :
    ∀ p ∈ Q ×ˢ Q, ∀ t ∈ Q ×ˢ Q, dist p.1 t.1 = dist p.2 t.2 →
      EqDist (ρ ∘ (affine R p).1) (ρ ∘ (affine R p).2) (ρ ∘ (affine R t).1) (ρ ∘ (affine R t).2) := by
  intro p hp t ht he
  have h := sub_eq_zero.mp ((chord_iff_null hu hg hp ht).mp he)
  simp only [Prod.fst_sub,Prod.snd_sub,B_apply,Pi.sub_apply] at h
  simpa only [map_sum,map_mul,map_sub,Function.comp_apply,sq,CloudCharge.EqDist] using congrArg ρ h
open Classical in
theorem at_degree (ρ : ℝ →+* k) {Q : Finset (E 4)} (hu : UnitCloud Q) (ha : NoAntipodes Q)
    {R : Frame 3} (hg : Good R Q) {S : Finset (Label (E 4))} (hS : S ⊆ Q.offDiag)
    {Drow : ℕ} (htests : ∀p, Marginal (fun x : row Q S p => (radial p x.val).ofLp) Drow)
    {mult : ℕ} (hfibers : ∀p u, fiber Q S p (radial p) u ≤ mult)
    {n : ℕ} {ξ : ℝ} (hN : 1 ≤ n) (hξ : 0 ≤ ξ) (hcard : Q.card ≤ n)
    (hsQ : distinctDistances Q ≤ degree 2 n ξ) (hrow : Drow ≤ degree 2 n ξ) (hm : 1 ≤ mult) :
    Tests K (Q×ˢQ) (accepted Q S SphericalExceptional.act (highAt Q SphericalExceptional.act ((n:ℝ)^(2/3+ξ))))
      (fun p => ρ ∘ (affine R p).1) (fun p => ρ ∘ (affine R p).2) (degree 2 n ξ) 8 mult := by
  classical
  let D := degree 2 n ξ
  let L := 2*D+1
  let H := highAt Q SphericalExceptional.act ((n:ℝ)^(2/3+ξ))
  let A := accepted Q S SphericalExceptional.act H
  let C := spherical hu hg
  constructor
  · exact ⟨8*distinctDistances Q, Nat.mul_le_mul_left _ hsQ,
      PhysicalCloudInputs.spherical_root_reg (K:=K) hu hg ρ le_rfl⟩
  · apply PhysicalClipInputs.root ρ C (Finset.Subset.refl Q) (Finset.Subset.refl Q) id Function.injective_id.injOn
      (fun _ h => h)
    simpa only [min_self,one_mul] using hcard.trans (size_le_degree (m:=2) (by decide) hN hξ).2
  · intro p hp
    have hsub : A p ⊆ Q×ˢQ := fun q hq => ((mem_candidates ..).mp (accepted_subset _ _ _ _ _ hq)).1
    have hsource (q) (hq : q∈A p) : q.1 ∈ row Q S p.1 :=
      (mem_row ..).mpr ⟨(Finset.mem_product.mp (hsub hq)).1,((mem_accepted ..).mp hq).2.1⟩
    have htarget (q) (hq : q∈A p) : q.2 ∈ row Q S p.2 :=
      (mem_row ..).mpr ⟨(Finset.mem_product.mp (hsub hq)).2,((mem_accepted ..).mp hq).2.2.1⟩
    let srcProj (q : A p) : row Q S p.1 := ⟨q.1.1,hsource q.1 q.2⟩
    let dstProj (q : A p) : row Q S p.2 := ⟨q.1.2,htarget q.1 q.2⟩
    refine ⟨Drow+Drow+2*L,?_,?_⟩
    · change Drow+Drow+2*(2*D+1) ≤ 8*(2*D+1)
      change Drow ≤ D at hrow
      omega
    · exact PhysicalCloudInputs.spherical_ray_reg (K:=K) hu ha hg hp hsub
        (fun q hq => ((mem_accepted ..).mp hq).2.2.2)
        (fun q hq => (Finset.mem_offDiag.mp (hS ((mem_accepted ..).mp hq).2.1)).2.2)
        (row Q S p.1) hsource (fun u => by
          convert hfibers p.1 u using 1
          unfold fiber
          apply congrArg Finset.card
          ext x; simp only [Finset.mem_filter]) (restrict_marginal (htests p.1) srcProj)
        (restrict_marginal (htests p.2) dstProj) ρ L
  · intro p hp
    apply PhysicalClipInputs.low_three ρ C p hp hN (le_refl ξ) ?_ hm id Function.injective_id.injOn
      (fun _ h => accepted_unhit Q S SphericalExceptional.act H p h) _ ?_
    · have he : alpha 2 = 2 / 3 := by norm_num [alpha]
      change ⌈(n:ℝ)^(2/3+ξ)⌉₊ ≤ 2*degree 2 n ξ+1
      rw [degree,he]
      omega
    · exact fun q _ => ⟨1,one_ne_zero,(one_smul _ _).symm,(one_smul _ _).symm⟩
theorem law (ρ : ℝ →+* k) {fee : ℕ} {M : Matrix (Fin 3) (Fin 3) K}
    (hlaw : Projector (Label (E 4)) k 2 8 fee M) : ControlLaw K fee := by
  intro Q R S Drow n ξ hu ha hg hS dense htests hfibers hn hξ hi lo hp hd hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hpal : distinctDistances Q ≤ degree 2 n ξ := by
    rw [degree_two]; apply Nat.cast_le (α:=ℝ) |>.mp
    exact hp.trans ((Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right hξ)).trans (Nat.le_ceil _))
  rw [← degree_two] at hd
  have h := at_degree (K:=K) ρ hu ha hg hS htests hfibers hn hξ hi hpal hd (by decide)
  exact exists_control (m:=2) (by decide) hn hξ hlaw SphericalExceptional.act _ _ _
    h hS dense lo hi (eqd ρ hu hg) (by
      rw [show 4-alpha 2 = (10/3 : ℝ) by norm_num [alpha]]
      exact Cover.of_moment _ _ _ _ hm)
end Erdos1083.SphericalThreeTests
end
end File_SphericalThreeTests

section File_RankColor
/-  # Finite vector families of bounded hereditary density -/
open Finset Submodule Module Set
namespace Erdos1083.RankColor
variable {ι V K : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
private abbrev spaces (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (X : ι → Set V) (S : Finset ι) : Submodule K V :=
  S.sup fun i => span K (X i)
private abbrev rows (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (f : ι → V) (S : Finset ι) : Submodule K V :=
  S.sup fun i => K ∙ f i
private theorem rows_eq (K : Type*) {V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (f : ι → V) (S : Finset ι) : rows K f S = span K (f '' (S : Set ι)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rows]
  | insert i S hi ih => simp only [rows, Finset.sup_insert, Finset.coe_insert, Set.image_insert_eq,
      Submodule.span_insert, ← ih]
private theorem merge_rows [DecidableEq ι] {T U : Finset ι} (hdis : Disjoint T U)
    (f g : ι → V) : rows K (T.piecewise f g) (T ∪ U) = rows K f T ⊔ rows K g U := by
  classical
  rw [rows, Finset.sup_union]
  congr 1
  · apply Finset.sup_congr rfl
    intro i hi
    simp [Finset.piecewise, hi]
  · apply Finset.sup_congr rfl
    intro i hi
    have : i ∉ T := (Finset.disjoint_left.mp hdis.symm) hi
    simp [Finset.piecewise, this]
private theorem rado_aux [FiniteDimensional K V] (X : ι → Set V) (S : Finset ι)
    (W : Submodule K V)
    (h : ∀ T ⊆ S, finrank K W + T.card ≤ finrank K (W ⊔ spaces K X T : Submodule K V)) :
    ∃ f : ι → V, (∀ i ∈ S, f i ∈ X i) ∧
      finrank K W + S.card ≤ finrank K (W ⊔ rows K f S : Submodule K V) := by
  classical
  induction S using Finset.strongInductionOn generalizing W with
  | _ S ih =>
    by_cases hS : S = ∅
    · subst S
      refine ⟨0, by simp, ?_⟩
      rw [rows, Finset.sup_empty, sup_bot_eq]; simp
    suffices hex : ∃ T ⊆ S, T.Nonempty ∧ ∃ f : ι → V,
        (∀ i ∈ T, f i ∈ X i) ∧
        (finrank K W + T.card = finrank K (W ⊔ rows K f T : Submodule K V)) ∧
        ∀ U ⊆ S \ T, finrank K (W ⊔ rows K f T : Submodule K V) + U.card ≤
          finrank K ((W ⊔ rows K f T) ⊔ spaces K X U : Submodule K V) by
      obtain ⟨T, hTS, hT, f, hf, hr, ht⟩ := hex
      obtain ⟨g, hg, hr'⟩ := ih (S \ T) (Finset.sdiff_ssubset hTS hT) (W ⊔ rows K f T) ht
      let F := T.piecewise f g
      refine ⟨F, fun i hi => ?_, ?_⟩
      · by_cases hiT : i ∈ T
        · simpa [F, Finset.piecewise, hiT] using hf i hiT
        · simpa [F, Finset.piecewise, hiT] using hg i (Finset.mem_sdiff.mpr ⟨hi, hiT⟩)
      · have hrows : rows K F S = rows K f T ⊔ rows K g (S \ T) := by
          simpa [F, Finset.union_sdiff_of_subset hTS] using
            merge_rows (K := K) (T := T) (U := S \ T) Finset.disjoint_sdiff f g
        rw [hrows, ← sup_assoc]
        rw [← hr] at hr'
        have hc := Finset.card_sdiff_add_card_eq_card hTS
        omega
    by_cases hsat : ∃ T : Finset ι, T ⊂ S ∧ T.Nonempty ∧
        finrank K W + T.card = finrank K (W ⊔ spaces K X T : Submodule K V)
    · obtain ⟨T, hTS, hne, htight⟩ := hsat
      obtain ⟨f, hf, hr⟩ := ih T hTS W fun U hU => h U (hU.trans hTS.subset)
      have hle : rows K f T ≤ spaces K X T := by
        refine Finset.sup_le_iff.mpr fun i hi => ?_
        exact (Submodule.span_mono (Set.singleton_subset_iff.mpr (hf i hi))).trans
          (Finset.le_sup (f := fun i => span K (X i)) hi)
      have heq : W ⊔ rows K f T = W ⊔ spaces K X T :=
        Submodule.eq_of_le_of_finrank_le (sup_le_sup_left hle W) (htight ▸ hr)
      refine ⟨T, hTS.subset, hne, f, hf, heq ▸ htight, fun U hU => ?_⟩
      have hd : Disjoint T U := Finset.disjoint_sdiff.mono_right hU
      have hTU := h (T ∪ U) (Finset.union_subset hTS.subset (hU.trans Finset.sdiff_subset))
      rw [Finset.card_union_of_disjoint hd, spaces, Finset.sup_union, ← sup_assoc] at hTU
      rw [heq, ← htight]
      exact (Nat.add_assoc _ _ _ ▸ hTU)
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hsing : {i} ⊆ S := Finset.singleton_subset_iff.mpr hi
      have hv : ∃ v ∈ X i, v ∉ W := by
        by_contra! hall
        have hx : span K (X i) ≤ W := Submodule.span_le.mpr hall
        have := h {i} hsing
        rw [spaces, Finset.sup_singleton, sup_eq_left.mpr hx, Finset.card_singleton] at this
        omega
      obtain ⟨v, hvX, hvW⟩ := hv
      let f : ι → V := fun _ => v
      have hr : finrank K (W ⊔ rows K f {i} : Submodule K V) = finrank K W + 1 := by
        rw [rows, Finset.sup_singleton]; exact Submodule.finrank_sup_span_singleton hvW
      refine ⟨{i}, hsing, Finset.singleton_nonempty _, f, ?_, ?_, fun U hU => ?_⟩
      · simpa [f] using hvX
      · simpa using hr.symm
      · by_cases hU0 : U = ∅
        · subst U; rw [spaces, Finset.sup_empty, sup_bot_eq]; simp
        have hUS : U ⊂ S := Finset.ssubset_of_subset_of_ssubset hU
          (Finset.sdiff_ssubset hsing (Finset.singleton_nonempty _))
        have he := h U hUS.subset
        have hne : finrank K W + U.card ≠ finrank K (W ⊔ spaces K X U : Submodule K V) :=
          fun bad => hsat ⟨U, hUS, Finset.nonempty_iff_ne_empty.mpr hU0, bad⟩
        have hm : finrank K (W ⊔ spaces K X U : Submodule K V) ≤
            finrank K ((W ⊔ rows K f {i}) ⊔ spaces K X U : Submodule K V) :=
          Submodule.finrank_mono (sup_le_sup_right le_sup_left _)
        rw [hr]
        omega
theorem exists_independent_representatives [FiniteDimensional K V]
    (X : ι → Set V) (S : Finset ι)
    (h : ∀ T ⊆ S, T.card ≤ finrank K ((T.sup fun i => span K (X i)) : Submodule K V)) :
    ∃ f : ι → V, (∀ i ∈ S, f i ∈ X i) ∧ LinearIndepOn K f (S : Set ι) := by
  classical
  obtain ⟨f, hf, hr⟩ := rado_aux X S (⊥ : Submodule K V) (by
    intro T hT
    rw [bot_sup_eq, finrank_bot, zero_add]; exact h T hT)
  rw [bot_sup_eq, finrank_bot, zero_add, rows_eq] at hr
  refine ⟨f, hf, linearIndependent_iff_card_le_finrank_span.mpr ?_⟩
  change Fintype.card S ≤ finrank K (span K (Set.range ((↑S : Set ι).domRestrict f)))
  rwa [Set.range_domRestrict, Fintype.card_coe]
private def univPiEquiv {k : ℕ} (U : Submodule K V) :
    (Submodule.pi Set.univ fun _ : Fin k => U) ≃ₗ[K] (Fin k → U) where
  toFun x i := ⟨x.val i, x.property i (Set.mem_univ i)⟩
  invFun x := ⟨fun i => x i, fun i _ => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem exists_rank_coloring [FiniteDimensional K V]
    (S : Finset ι) (v : ι → V) (k : ℕ) (hk : 0 < k)
    (hd : ∀ T ⊆ S, T.card ≤ k * finrank K (span K (v '' (T : Set ι)))) :
    ∃ col : ι → Fin k, ∀ c, LinearIndepOn K v ((S : Set ι) ∩ col ⁻¹' {c}) := by
  classical
  let e := fun c : Fin k => LinearMap.single K (fun _ : Fin k => V) c
  let X : ι → Set (Fin k → V) := fun i => Set.range (fun c => e c (v i))
  have hbig : ∀ T ⊆ S, T.card ≤ finrank K ((T.sup fun i => span K (X i)) : Submodule K (Fin k → V)) := by
    intro T hTS
    let U := span K (v '' (T : Set ι))
    have hle : Submodule.pi Set.univ (fun _ : Fin k => U) ≤ spaces K X T := by
      rw [← Submodule.iSup_map_single]
      refine iSup_le fun c => ?_
      change Submodule.map (e c) (span K (v '' (T : Set ι))) ≤ _
      rw [Submodule.map_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact (Finset.le_sup (f := fun i => span K (X i)) hi) (Submodule.subset_span ⟨c, rfl⟩)
    have heq := (univPiEquiv (k := k) U).finrank_eq
    rw [finrank_pi_fintype] at heq
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at heq
    exact (hd T hTS).trans (heq.ge.trans (Submodule.finrank_mono hle))
  obtain ⟨f, hf, hli⟩ := exists_independent_representatives X S hbig
  let col : ι → Fin k := fun i => if hi : i ∈ S then (hf i hi).choose else ⟨0, hk⟩
  have hcol (i : ι) (hi : i ∈ S) : f i = e (col i) (v i) := by
    simpa [col, hi] using (hf i hi).choose_spec.symm
  refine ⟨col, fun c => LinearIndepOn.of_comp (e c) ?_⟩
  apply (hli.mono (Set.inter_subset_left)).congr
  intro i hi
  exact (hcol i hi.1).trans (congrArg (fun c => e c (v i)) hi.2)
theorem exists_independent_packets [DecidableEq ι] [FiniteDimensional K V]
    (S : Finset ι) (v : ι → V) (k L : ℕ) (hk : 0 < k) (hL : 0 < L)
    (hd : ∀ T ⊆ S, T.card ≤ k * finrank K (span K (v '' (T : Set ι)))) :
    ∃ P : Finpartition S, P.parts.card ≤ k + S.card / L ∧
      ∀ T ∈ P.parts, T.card ≤ L ∧ LinearIndepOn K v (T : Set ι) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨col, hcol⟩ := exists_rank_coloring S v k hk hd
    let block (j : Fin k) := S.filter fun i => col i = j
    have hblock (j : Fin k) : LinearIndepOn K v (block j : Set ι) :=
      (hcol j).mono fun _ hi => ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩
    by_cases hlarge : ∃ j, L < (block j).card
    · obtain ⟨j, hj⟩ := hlarge
      obtain ⟨T, hT, hsize⟩ := Finset.exists_subset_card_eq hj.le
      have hTS : T ⊆ S := hT.trans (Finset.filter_subset _ _)
      have hTne : T.Nonempty := Finset.card_pos.mp (hsize ▸ hL)
      obtain ⟨P, hP, hPin⟩ := ih (S \ T) (Finset.sdiff_ssubset hTS hTne) fun U hU =>
        hd U (hU.trans Finset.sdiff_subset)
      refine ⟨P.extend hTne.ne_empty Finset.disjoint_sdiff.symm (Finset.sdiff_union_of_subset hTS), ?_, ?_⟩
      · rw [Finpartition.card_extend]
        have hh := Finset.card_sdiff_add_card_eq_card hTS
        rw [hsize] at hh
        rw [← hh, Nat.add_div_right _ hL]
        omega
      · intro U hU
        rcases Finset.mem_insert.mp hU with rfl | h
        · exact ⟨hsize.le, (hblock j).mono hT⟩
        · exact hPin U h
    · let P : Finpartition S := Finpartition.ofSetSetoid (Setoid.ker col) S
      have hparts {T : Finset ι} (hT : T ∈ P.parts) : ∃ j, T = block j := by
        rw [Finpartition.ofSetSetoid_parts] at hT
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hT
        refine ⟨col i, ?_⟩
        ext t
        simp [block, eq_comm]
      refine ⟨P, ?_, ?_⟩
      · have hsub : P.parts ⊆ Finset.univ.image block := by
          intro T hT
          obtain ⟨j, rfl⟩ := hparts hT
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
      · intro T hT
        obtain ⟨j, rfl⟩ := hparts hT
        exact ⟨Nat.le_of_not_gt (fun hj => hlarge ⟨j, hj⟩), hblock _⟩
end Erdos1083.RankColor
end File_RankColor

section File_PolynomialPackets
/-  # Polynomial interpolation packets in a metric-independent physical chart -/
namespace Erdos1083.PolynomialPackets
open Finset MvPolynomial Submodule Module
noncomputable section
attribute [local instance] Classical.propDecidable
variable {E σ K : Type*} [Field K]
def Deltas (z : E → σ → K) (D : ℕ) (X : Finset E) : Prop :=
  ∀i:X, ∃p:MvPolynomial σ K, p.totalDegree≤D ∧ ∀j:X, eval (z j.val) p = if j.val=i.val then 1 else 0
theorem interpolate {z : E → σ → K} {D : ℕ} {X : Finset E}
    (h : LinearIndepOn K (fun i => BaseSupport.row D (z i)) (X : Set E)) (v : X → K) :
    ∃p:MvPolynomial σ K,p.totalDegree≤D ∧ ∀i:X, eval (z i.val) p = v i := by
  let V := restrictTotalDegree σ K D
  let F (i : X) := BaseSupport.row D (z i.val)
  let ev : V →ₗ[K] (X → K) := LinearMap.pi F
  have h1 : LinearIndependent K F := h
  have h2 := h1.map' (LinearMap.ltoFun K V K K)
    (LinearMap.ker_eq_bot_of_injective (fun _ _ h => DFunLike.coe_injective h))
  have h3 : ev.range=⊤ := by
    apply top_unique
    rw [←span_flip_eq_top_iff_linearIndependent.mpr h2]
    exact Submodule.span_le.mpr (by rintro _ ⟨p,rfl⟩; exact ⟨p,rfl⟩)
  obtain ⟨p,hp⟩ := LinearMap.range_eq_top.mp h3 v
  exact ⟨p.val, (mem_restrictTotalDegree _ _ _).mp p.property,fun i => (congrFun (aeval_eq_eval (z i.val)) p.val).symm.trans (congrFun hp i)⟩
theorem deltas_of_indepOn {z : E → σ → K} {D : ℕ} {X : Finset E}
    (h : LinearIndepOn K (fun i => BaseSupport.row D (z i)) (X : Set E)) : Deltas z D X :=
  fun i => interpolate h (fun j => if j.val=i.val then 1 else 0)
theorem partition_of_row_bound [Fintype σ] (P : Finset E) (z : E → σ → K) (B : ℝ)
    (c : ℕ) (hc : 0 < c) (hrow : ∀ (D k : ℕ), 0 < D → 0 < k → B≤(k:ℝ)*D → ∀ T ⊆ P,
      T.card ≤ 2*k*D^2 → T.card ≤ c*k*finrank K (span K ((fun i => BaseSupport.row D (z i)) '' (T:Set E)))) :
    ∀ (D k m : ℕ), 0 < D → 0 < k → 0 < m → B≤(k:ℝ)*D → ∀ S ⊆ P, S.card ≤ 2*k*D^2 →
      ∃ π : Finpartition S, π.parts.card ≤ c*k + S.card/m ∧ ∀ X∈π.parts, X.card ≤ m ∧ Deltas z D X := by
  classical
  intro D k m hD hk hm hB S hSP hS
  obtain ⟨π,hπ,hparts⟩ := RankColor.exists_independent_packets S (fun i => BaseSupport.row D (z i))
    (c*k) m (Nat.mul_pos hc hk) hm fun T hT => hrow D k hD hk hB T (hT.trans hSP) ((card_le_card hT).trans hS)
  exact ⟨π,hπ,fun X hX => ⟨(hparts X hX).1,deltas_of_indepOn (hparts X hX).2⟩⟩
section Descent
variable {F : Type*} [Field F] [Algebra K F]
private def coeffProj (s : F →ₗ[K] K) (p : MvPolynomial σ F) : MvPolynomial σ K :=
  ∑ m∈p.support, monomial m (s (coeff m p))
end Descent
end
end Erdos1083.PolynomialPackets
end File_PolynomialPackets

section File_PointCloudInputs
/-  # Physical inputs to the three-dimensional projected point rank -/
noncomputable section
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
namespace Erdos1083.MotionMoment3
open MvPolynomial PolynomialPackets SphericalCoordinates StudyPackets
structure PointReady {Z : Type*} (a b : Z → Fin 3 → ℝ) (C : Finset Z) (D q : ℕ) : Prop where
  mass : C.card ≤ D^3
  deltas : ∀ i : C, ∃ p : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ, p.totalDegree ≤ q*D ∧
    ∀ j : C, eval (Sum.elim (b j.val) (a j.val)) p = if i.val = j.val then 1 else 0
  nulls : ∀ T ⊆ C, (∀ i ∈ T, ∀ j ∈ T,
    (∑ l, (a i l - a j l)^2) = ∑ l, (b i l - b j l)^2) → T.card ≤ D^2
namespace PointReady
variable {Z : Type*} {a b : Z → Fin 3 → ℝ} {C C' : Finset Z} {D q q' : ℕ}
theorem restrict (h : PointReady a b C D q) (hs : C' ⊆ C) : PointReady a b C' D q where
  mass := (Finset.card_le_card hs).trans h.mass
  deltas i := by
    obtain ⟨p,hD,hp⟩ := h.deltas ⟨i.val, hs i.property⟩
    exact ⟨p,hD,fun j => hp ⟨j.val, hs j.property⟩⟩
  nulls T ht := h.nulls T (ht.trans hs)
theorem comap {W : Type*} (e : W ↪ Z) (A : Finset W) (h : PointReady a b (A.map e) D q) :
    PointReady (a ∘ e) (b ∘ e) A D q where
  mass := by simpa only [Finset.card_map] using h.mass
  deltas i := by
    obtain ⟨p,hd,he⟩ := h.deltas ⟨e i.val,Finset.mem_map_of_mem e i.property⟩
    refine ⟨p,hd,fun j => ?_⟩
    simpa only [Function.comp_apply,e.injective.eq_iff] using he ⟨e j.val,Finset.mem_map_of_mem e j.property⟩
  nulls T ht hnull := by
    have hh := h.nulls (T.map e) (Finset.map_subset_map.mpr ht) (by
      rintro _ hi _ hj
      obtain ⟨i,hiT,rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j,hjT,rfl⟩ := Finset.mem_map.mp hj
      exact hnull i hiT j hjT)
    simpa only [Finset.card_map] using hh
theorem mono_degree (h : PointReady a b C D q) (hq : q ≤ q') : PointReady a b C D q' where
  mass := h.mass
  deltas i := by
    obtain ⟨p,hD,hp⟩ := h.deltas i
    exact ⟨p,hD.trans (Nat.mul_le_mul_right D hq),hp⟩
  nulls := h.nulls
theorem mapDeltas [DecidableEq Z] (h : PointReady a b C D q) {F : Type*} [Field F] (μ : ℝ →+* F) (i : C) :
    ∃ p : MvPolynomial (Fin 3 ⊕ Fin 3) F, p.totalDegree ≤ q*D ∧ ∀ j : C,
      eval (μ ∘ Sum.elim (b j.val) (a j.val)) p = if i.val = j.val then 1 else 0 := by
  obtain ⟨p,hd,he⟩ := h.deltas i
  refine ⟨map μ p,(ProjectiveTransport.totalDegree_map_le μ p).trans hd,?_⟩
  intro j; rw [← map_eval, he j]
  by_cases e : i.val = j.val <;> simp [e]
theorem nullsMap (h : PointReady a b C D q) {F : Type*} [Field F] (μ : ℝ →+* F)
    (T : Finset Z) (ht : T ⊆ C) (hn : ∀ i ∈ T, ∀ j ∈ T,
      (∑ l, (μ (a i l) - μ (a j l))^2) = ∑ l, (μ (b i l) - μ (b j l))^2) :
    T.card ≤ D^2 := by
  apply h.nulls T ht
  intro i hi j hj
  exact μ.injective (by simpa only [map_sum,map_pow,map_sub] using hn i hi j hj)
end PointReady
private theorem product_mass {A B : Type*} {X : Finset A} {Y : Finset B} {C : Finset (A × B)}
    {D : ℕ} (hx : X.card^2 ≤ D^3) (hy : Y.card^2 ≤ D^3) (hc : C ⊆ X ×ˢ Y) : C.card ≤ D^3 := by
  have h := Finset.card_le_card hc
  rw [Finset.card_product] at h
  rcases le_total X.card Y.card with hl | hr
  · exact h.trans ((Nat.mul_le_mul_right _ hl).trans (by simpa only [sq] using hy))
  · exact h.trans ((Nat.mul_le_mul_left _ hr).trans (by simpa only [sq] using hx))
private theorem endpoint_card {n D : ℕ} (hD : 0 < D) (h : n^2 ≤ D^3) : n ≤ D^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc n^2 ≤ D^3 := h
       _ ≤ D^4 := Nat.pow_le_pow_right hD (by decide)
       _ = (D^2)^2 := by ring
private theorem card_of_chords {V : Type*} [MetricSpace V] {X Y : Finset V} {T : Finset (V × V)}
    (ht : T ⊆ X ×ˢ Y) (h : ∀ i ∈ T, ∀ j ∈ T, dist i.1 j.1 = dist i.2 j.2) : T.card ≤ X.card := by
  apply Finset.card_le_card_of_injOn Prod.fst (fun _ hi => (Finset.mem_product.mp (ht hi)).1)
  intro i hi j hj he
  exact Prod.ext he (dist_eq_zero.mp (by rw [← h i hi j hj, he, dist_self]))
private theorem selects_iff_deltas {A σ K : Type*} [Field K] (z : A → σ → K) (X : Finset A) (D : ℕ) :
    Selects z X D ↔ Deltas z D X := by
  constructor
  · intro hs i
    obtain ⟨p,hd,h1,h0⟩ := hs i.val i.property
    refine ⟨p,hd,fun j => ?_⟩
    by_cases e : j.val = i.val
    · simpa [e] using h1
    · simpa [e] using h0 j.val j.property e
  · intro hs x hx
    obtain ⟨p,hd,he⟩ := hs ⟨x,hx⟩
    exact ⟨p,hd,by simpa using he ⟨x,hx⟩,fun y hy hn => by simpa [hn] using he ⟨y,hy⟩⟩
private theorem selects_product {A B σ τ K : Type*} [Field K] {x : A → σ → K} {y : B → τ → K}
    {X : Finset A} {Y : Finset B} {C : Finset (A × B)} {m n : ℕ}
    (hx : Selects x X m) (hy : Selects y Y n) (hc : C ⊆ X ×ˢ Y) :
    Selects (fun z : A × B => Sum.elim (y z.2) (x z.1)) C (m+n) := by
  intro i hi
  obtain ⟨hix,hiy⟩ := Finset.mem_product.mp (hc hi)
  obtain ⟨f,hf,hf1,hf0⟩ := hx _ hix
  obtain ⟨g,hg,hg1,hg0⟩ := hy _ hiy
  refine ⟨rename Sum.inr f * rename Sum.inl g,(totalDegree_mul _ _).trans
    (Nat.add_le_add ((totalDegree_rename_le _ _).trans hf) ((totalDegree_rename_le _ _).trans hg)),?_,?_⟩
  · rw [map_mul,eval_rename,eval_rename]
    change eval (x i.1) f * eval (y i.2) g = 1
    simp [hf1,hg1]
  · intro j hj hji
    obtain ⟨hjx,hjy⟩ := Finset.mem_product.mp (hc hj)
    rw [map_mul,eval_rename,eval_rename]
    change eval (x j.1) f * eval (y j.2) g = 0
    by_cases ex : j.1 = i.1
    · exact mul_eq_zero_of_right _ (hg0 _ hjy (fun ey => hji (Prod.ext ex ey)))
    · exact mul_eq_zero_of_left (hf0 _ hjx ex) _
private theorem real_tests {Z : Type*} {a b : Z → Fin 3 → ℝ} {C : Finset Z} {D q : ℕ}
    (h : Selects (fun z => Sum.elim (b z) (a z)) C (q*D)) (i : C) :
    ∃ p : MvPolynomial (Fin 3 ⊕ Fin 3) ℝ, p.totalDegree ≤ q*D ∧ ∀ j : C,
      eval (Sum.elim (b j.val) (a j.val)) p = if i.val = j.val then 1 else 0 := by
  obtain ⟨p,hd,he⟩ := (selects_iff_deltas _ _ _).mp h i
  exact ⟨p,hd,fun j => by simpa only [eq_comm (a := j.val) (b := i.val)] using he j⟩
theorem euPointReady {D : ℕ} (hD : 0 < D) {X Y : Finset Euclidean3}
    (hx : Deltas (fun x : Euclidean3 => x.ofLp) D X) (nx : X.card^2 ≤ D^3)
    (hy : Deltas (fun y : Euclidean3 => y.ofLp) D Y) (ny : Y.card^2 ≤ D^3)
    (C : Finset (Euclidean3 × Euclidean3)) (hc : C ⊆ X ×ˢ Y) :
    PointReady (fun z : Euclidean3 × Euclidean3 => z.1.ofLp) (fun z => z.2.ofLp) C D 2 := by
  refine ⟨product_mass nx ny hc, ?_, fun T ht hn => ?_⟩
  · apply real_tests (a := fun z : Euclidean3 × Euclidean3 => z.1.ofLp) (b := fun z => z.2.ofLp)
      (C := C) (D := D) (q := 2)
    simpa only [two_mul] using selects_product ((selects_iff_deltas _ _ _).mpr hx)
      ((selects_iff_deltas _ _ _).mpr hy) hc
  · apply (card_of_chords (ht.trans hc) ?_).trans (endpoint_card hD nx)
    intro i hi j hj
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_eq_norm,dist_eq_norm,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    exact hn i hi j hj
theorem witt_pack_swap (R : Frame 3) (p : Euclidean4 × Euclidean4) :
    (Sum.elim (wittTarget R R p) (wittSource R R p)) ∘ Sum.swap = pairPoint R p := by
  funext j; cases j <;> rfl
theorem witt_null_iff_chord {P : Finset Euclidean4} (hp : UnitCloud P) {R : Frame 3} (hr : Good R P)
    {i j : Euclidean4 × Euclidean4} (hi : i ∈ P ×ˢ P) (hj : j ∈ P ×ˢ P) :
    ((∑ l, (wittSource R R i l - wittSource R R j l)^2) =
      ∑ l, (wittTarget R R i l - wittTarget R R j l)^2) ↔ dist i.1 j.1 = dist i.2 j.2 := by
  rw [chord_iff_null hp hr hi hj, WittStereographic.flatQuad, sub_eq_zero, B_apply, B_apply]
  simp only [sq]; rfl
theorem sphPointReadyAt {P X Y : Finset Euclidean4} (hp : UnitCloud P) {R : Frame 3} (hr : Good R P)
    (S U : Frame 3) (hX : X ⊆ P) (hY : Y ⊆ P)
    (hS : ∀ x ∈ X, S x 0 ≠ 0) (hU : ∀ y ∈ Y, U y 0 ≠ 0) {D : ℕ} (hD : 0 < D)
    (hx : Deltas (site S) D X) (nx : X.card^2 ≤ D^3)
    (hy : Deltas (site U) D Y) (ny : Y.card^2 ≤ D^3)
    (C : Finset (Euclidean4 × Euclidean4)) (hc : C ⊆ X ×ˢ Y) :
    PointReady (wittSource R R) (wittTarget R R) C D 4 := by
  have hsel := selects_pair hp hX hY hr S U hS hU ((selects_iff_deltas _ _ _).mpr hx)
    ((selects_iff_deltas _ _ _).mpr hy) C hc
  refine ⟨product_mass nx ny hc, ?_, fun T ht hnull => ?_⟩
  · intro i
    obtain ⟨p,hd,he⟩ := (selects_iff_deltas _ _ _).mp hsel i
    refine ⟨rename Sum.swap p,(totalDegree_rename_le _ p).trans (by omega),fun j => ?_⟩
    rw [eval_rename,witt_pack_swap,he j,eq_comm (a := j.val) (b := i.val)]
  · apply (card_of_chords (ht.trans hc) ?_).trans (endpoint_card hD nx)
    have hm {i} (hi : i ∈ T) : i ∈ P ×ˢ P := by
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (hc (ht hi))
      exact Finset.mem_product.mpr ⟨hX h₁,hY h₂⟩
    exact fun i hi j hj => (witt_null_iff_chord hp hr (hm hi) (hm hj)).mp (hnull i hi j hj)
theorem sphPointReady {P : Finset Euclidean4} (hp : UnitCloud P) (hn : NoAntipodes P) :
    ∃ R : Frame 3, Good R P ∧ ∀ (S : Frame 3) (D : ℕ), 0 < D →
      ∀ X ⊆ P, (∀ x ∈ X, S x 0 ≠ 0) → Deltas (site S) D X → X.card^2 ≤ D^3 →
      ∀ Y ⊆ P, (∀ y ∈ Y, S y 0 ≠ 0) → Deltas (site S) D Y → Y.card^2 ≤ D^3 →
      ∀ C ⊆ X ×ˢ Y, PointReady (wittSource R R) (wittTarget R R) C D 4 := by
  obtain ⟨R,hR⟩ := exists_good P hp hn
  exact ⟨R,hR,fun S _ hD _ hX hS hx nx _ hY hU hy ny => sphPointReadyAt hp hR S S hX hY hS hU hD hx nx hy ny⟩
theorem physicalPointReady :
    (∀ (D : ℕ), 0 < D → ∀ X : Finset Euclidean3, Deltas (fun x : Euclidean3 => x.ofLp) D X →
      X.card^2 ≤ D^3 → ∀ Y : Finset Euclidean3, Deltas (fun y : Euclidean3 => y.ofLp) D Y →
      Y.card^2 ≤ D^3 → ∀ C ⊆ X ×ˢ Y,
      PointReady (fun z : Euclidean3 × Euclidean3 => z.1.ofLp) (fun z => z.2.ofLp) C D 4) ∧
    (∀ (P : Finset Euclidean4), UnitCloud P → NoAntipodes P → ∀ S : Frame 3, (∀ x ∈ P, S x 0 ≠ 0) →
      ∃ L R : Frame 3, (∀ x ∈ P, ∀ y ∈ P, L x 0 + R y 0 ≠ 0) ∧ ∀ (D : ℕ), 0 < D →
      ∀ X ⊆ P, Deltas (site S) D X → X.card^2 ≤ D^3 →
      ∀ Y ⊆ P, Deltas (site S) D Y → Y.card^2 ≤ D^3 →
      ∀ C ⊆ X ×ˢ Y, PointReady (wittSource L R) (wittTarget L R) C D 4) := by
  constructor
  · exact fun _ hD _ hx nx _ hy ny C hc => (euPointReady hD hx nx hy ny C hc).mono_degree (by decide)
  · intro P hp hn S hs
    obtain ⟨R,hr,h⟩ := sphPointReady hp hn
    exact ⟨R,R,hr.pair,fun D hD X hX hx nx Y hY hy ny =>
      h S D hD X hX (fun x hx' => hs x (hX hx')) hx nx Y hY (fun y hy' => hs y (hY hy')) hy ny⟩
private theorem packet_noAntipodes {X : Finset Euclidean4} (S : Frame 3)
    (hs : ∀ x ∈ X, S x 0 ≠ 0) {D : ℕ} (hx : Deltas (site S) D X) : NoAntipodes X := by
  intro x hxx hnx
  have hn : -x ≠ x := by
    intro e
    have h := congrArg (fun z : Euclidean4 => S z 0) e
    simp only [map_neg, PiLp.neg_apply] at h
    exact hs x hxx (by linarith)
  have es : site S (-x) = site S x := by ext j; simp [site]
  obtain ⟨p,_,h1,h0⟩ := (selects_iff_deltas _ _ _).mpr hx x hxx
  simpa [es,h1] using h0 (-x) hnx hn
open scoped Quaternion in
private theorem avoid_cross_antipodes (X Y : Finset Euclidean4) (hY : UnitCloud Y) :
    ∃ K : Frame 3, ∀ x ∈ X, ∀ y ∈ Y, K y ≠ -x := by
  classical
  let bad (z : Euclidean4 × Euclidean4) := quatFour (-z.1) * (quatFour z.2)⁻¹
  let slope (q : ℍ) := q.imI / q.re
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((X ×ˢ Y).image (slope ∘ bad))
  let v : ℍ := ⟨1,t,0,0⟩
  have hv : v ≠ 0 := fun h => one_ne_zero (congrArg (fun z : ℍ => z.re) h)
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,hv]
  have hu' : u ≠ 0 := by intro he; simp [he] at hu
  let Q : ℍ ≃ₗᵢ[ℝ] ℍ := {
    toLinearEquiv := Units.mulLeftLinearEquiv ℝ ℍ (Units.mk0 u hu')
    norm_map' z := by change ‖u*z‖ = ‖z‖; rw [norm_mul, hu, one_mul] }
  let K := (quatFour.trans Q).trans quatFour.symm
  have hs : slope u = t := by
    change (‖v‖⁻¹*t)/(‖v‖⁻¹*1) = t
    field_simp [norm_ne_zero_iff.mpr hv]
  refine ⟨K,fun x hx y hy h => ?_⟩
  have hy0 : quatFour y ≠ 0 := by
    intro he; have hh := congrArg norm he; simp [hY y hy] at hh
  have he : u*quatFour y = quatFour (-x) := by
    change Q (quatFour y) = quatFour (-x)
    simpa only [K,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply] using congrArg quatFour h
  have heb : bad (x,y) = u := by
    change quatFour (-x) * (quatFour y)⁻¹ = u
    rw [← he,mul_assoc,mul_inv_cancel₀ hy0,mul_one]
  exact ht (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,(congrArg slope heb).trans hs⟩)
theorem sphLocalPointReady {X Y : Finset Euclidean4} (huX : UnitCloud X) (huY : UnitCloud Y)
    (S : Frame 3) (hSx : ∀ x ∈ X, S x 0 ≠ 0) (hSy : ∀ y ∈ Y, S y 0 ≠ 0)
    {D : ℕ} (hD : 0 < D) (hx : Deltas (site S) D X) (nx : X.card^2 ≤ D^3)
    (hy : Deltas (site S) D Y) (ny : Y.card^2 ≤ D^3) :
    ∃ L R : Frame 3, (∀ x ∈ X, ∀ y ∈ Y, L x 0 + R y 0 ≠ 0) ∧
      ∀ C ⊆ X ×ˢ Y, PointReady (wittSource L R) (wittTarget L R) C D 4 := by
  classical
  obtain ⟨K,hK⟩ := avoid_cross_antipodes X Y huY
  let e : Euclidean4 ↪ Euclidean4 := K.toLinearEquiv.toEquiv.toEmbedding
  let Y' := Y.map e
  let P := X ∪ Y'
  let U := K.symm.trans S
  have sx : X ⊆ P := Finset.subset_union_left
  have sy : Y' ⊆ P := Finset.subset_union_right
  have hY' {y} (hy' : y ∈ Y) : e y ∈ Y' := Finset.mem_map_of_mem e hy'
  have hup : UnitCloud P := by
    intro p h
    rcases Finset.mem_union.mp h with ha | hb
    · exact huX p ha
    · obtain ⟨y,hyy,rfl⟩ := Finset.mem_map.mp hb
      exact (K.norm_map y).trans (huY y hyy)
  have hnp : NoAntipodes P := by
    intro p hp hnp
    rcases Finset.mem_union.mp hp with ha | hb
    · rcases Finset.mem_union.mp hnp with hc | hd
      · exact packet_noAntipodes S hSx hx p ha hc
      · obtain ⟨y,hyy,h⟩ := Finset.mem_map.mp hd
        exact hK p ha y hyy h
    · obtain ⟨y,hyy,rfl⟩ := Finset.mem_map.mp hb
      rcases Finset.mem_union.mp hnp with hc | hd
      · exact hK (-(e y)) hc y hyy (neg_neg _).symm
      · obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hd
        have he' : z = -y := K.injective (he.trans (map_neg K y).symm)
        exact packet_noAntipodes S hSy hy y hyy (he' ▸ hz)
  obtain ⟨L,hL⟩ := exists_good P hup hnp
  have hupen : ∀ y ∈ Y', U y 0 ≠ 0 := by
    intro y h
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp h
    change S (K.symm (K z)) 0 ≠ 0
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hSy z hz
  have hsite (y : Euclidean4) : site U (e y) = site S y := by
    change site (K.symm.trans S) (K y) = _
    simp [site]
  have hsel : Deltas (site U) D Y' := by
    intro i
    obtain ⟨y,hyy,ey⟩ := Finset.mem_map.mp i.property
    obtain ⟨p,hd,he⟩ := hy ⟨y,hyy⟩
    refine ⟨p,hd,fun j => ?_⟩
    obtain ⟨z,hz,ez⟩ := Finset.mem_map.mp j.property
    rw [← ey,← ez,hsite,e.injective.eq_iff]
    exact he ⟨z,hz⟩
  refine ⟨L,K.trans L,fun x hxx y hyy => hL.pair x (sx hxx) (e y) (sy (hY' hyy)),fun C hc => ?_⟩
  let ρ := (Function.Embedding.refl Euclidean4).prodMap e
  have hc' : C.map ρ ⊆ X ×ˢ Y' := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨zx,zy⟩ := Finset.mem_product.mp (hc hz)
    exact Finset.mem_product.mpr ⟨zx,hY' zy⟩
  have hh := sphPointReadyAt hup hL S U sx sy hSx hupen hD hx nx hsel
    (by simpa only [Y',Finset.card_map] using ny) (C.map ρ) hc'
  exact hh.comap ρ C
theorem localPointReady (D : ℕ) (hD : 0 < D) :
    (∀ X Y : Finset Euclidean3, Deltas (fun x : Euclidean3 => x.ofLp) D X → X.card^2 ≤ D^3 →
      Deltas (fun y : Euclidean3 => y.ofLp) D Y → Y.card^2 ≤ D^3 → ∀ C ⊆ X ×ˢ Y,
      PointReady (fun z : Euclidean3 × Euclidean3 => z.1.ofLp) (fun z => z.2.ofLp) C D 4) ∧
    (∀ (S : Frame 3) (X Y : Finset Euclidean4), UnitCloud X → UnitCloud Y →
      (∀ x ∈ X, S x 0 ≠ 0) → (∀ y ∈ Y, S y 0 ≠ 0) → Deltas (site S) D X → X.card^2 ≤ D^3 →
      Deltas (site S) D Y → Y.card^2 ≤ D^3 → ∃ L R : Frame 3,
      (∀ x ∈ X, ∀ y ∈ Y, L x 0 + R y 0 ≠ 0) ∧
      ∀ C ⊆ X ×ˢ Y, PointReady (wittSource L R) (wittTarget L R) C D 4) :=
  ⟨fun X Y hx nx => physicalPointReady.1 D hD X hx nx Y,
   fun S _ _ huX huY hSx hSy => sphLocalPointReady huX huY S hSx hSy hD⟩
end Erdos1083.MotionMoment3
end
end File_PointCloudInputs

section File_LocalProjectedRank
/-  # A single projected point-rank theorem suffices for all the local motion estimates -/
noncomputable section
open scoped Matrix Quaternion
open MvPolynomial
attribute [local instance low] Classical.propDecidable
namespace Erdos1083.MotionMoment3
open StudyPackets Hilbert BaseSupport CayleyCenter PolynomialPackets SphericalCoordinates
abbrev translatedHilbert {F : Type} [Field F] (μ : ℝ →+* F)
    (t : Fin 3) (s : Bool) (u : Edge 3 → F) {Z : Type*} (a b : Z → Fin 3 → ℝ) (T : Finset Z) (D : ℕ) :=
  imageHilbert (cloud (fun i : T => RealFrame.visible μ
    (cayley u * Matrix.diagonal (fun i => if i = t then (if s then (-1 : F) else 1) else 1))
    (a i) (b i))) D
theorem PointReady.regular {Z : Type*} {a b : Z → Fin 3 → ℝ} {C : Finset Z} {D q : ℕ}
    (h : PointReady a b C D q) {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    (μ : ℝ →+* F) (φ : MvPolynomial (Fin 3 ⊕ Fin 3) F →ₐ[F] R) (B : Finset Z) (hB : B ⊆ C)
    (hker : ∀ i ∈ B, RingHom.ker φ ≤ RingHom.ker (aeval (μ ∘ Sum.elim (b i) (a i)))) :
    B.card ≤ imageHilbert φ (q*D) := by
  classical
  choose p hdeg hval using (h.restrict hB).mapDeltas μ
  let v (i : B) : filteredImage φ (q*D) :=
    ⟨φ (p i), ⟨p i,(mem_restrictTotalDegree ..).mpr (hdeg i),rfl⟩⟩
  have hv : LinearIndependent F v := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
    have hw : (∑ j : B, g j • p j) ∈ RingHom.ker φ := by
      change φ (∑ j : B, g j • p j) = 0
      rw [map_sum]; simp only [map_smul]
      have hh := congrArg Subtype.val hg
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero, v] using hh
    have hh := hker i i.property hw
    change (aeval (μ ∘ Sum.elim (b i.val) (a i.val))) (∑ j : B, g j • p j) = 0 at hh
    have hδ (j : B) : aeval (μ ∘ Sum.elim (b i.val) (a i.val)) (p j) = if j=i then 1 else 0 := by
      rw [congrFun (aeval_eq_eval _)]; simpa using hval j i
    simpa only [map_sum,map_smul,hδ,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true] using hh
  exact (Fintype.card_coe B).symm.le.trans hv.fintype_card_le_finrank
def LocalProjectionLaw (F : Type) [Field F] (μ : ℝ→+*F) (t : Fin 3) (u : Edge 3 → F)
    (k L : ℕ) := ∀ (Z : Type) (a b : Z → Fin 3 → ℝ) (T : Finset Z) (D : ℕ),
      0<D → PointReady a b T D 4 → ∀ s : Bool, T.card ≤ k*translatedHilbert μ t s u a b T (L*D)
theorem LocalProjectionLaw.split {K F : Type} [Field K] [Field F] [Algebra ℝ K] [Algebra K F]
    {t : Fin 3} {u : Edge 3 → F} {k L : ℕ}
    (h : LocalProjectionLaw F ((algebraMap K F).comp (algebraMap ℝ K)) t u k L)
    (hu : AlgebraicIndependent K u) {Z : Type} {a b : Z → Fin 3 → ℝ} {T : Finset Z} {D : ℕ}
    (hd : 0<D) (hT : PointReady a b T D 4) (s : Bool) : SignedSplit a b T s k (L*D) := by
  exact signedSplit_of_towerRank a b T s k (L*D) t u hu (fun C hC => h Z a b C D hd (hT.restrict hC) s)
theorem LocalProjectionLaw.both {K F : Type} [Field K] [Field F] [Algebra ℝ K] [Algebra K F]
    {t : Fin 3} {u : Edge 3 → F} {k L : ℕ}
    (h : LocalProjectionLaw F ((algebraMap K F).comp (algebraMap ℝ K)) t u k L)
    (hu : AlgebraicIndependent K u) :
    (∀ P : Finset Euclidean3, EuLocalRank P (Deltas (fun x : Euclidean3 => x.ofLp)) k L) ∧
    (∀ (P : Finset Euclidean4) (S : Frame 3), UnitCloud P → (∀ p ∈ P, S p 0≠0) →
      SphLocalRank P (Deltas (site S)) k L) := by
  constructor
  · intro _ D hd X _ hx nx Y _ hy ny s
    exact h.split hu hd ((localPointReady D hd).1 X Y hx nx hy ny _ (Finset.Subset.refl _)) s
  · intro P S hp hs D hd X hXP hx nx Y hYP hy ny
    obtain ⟨L',R',hden,hr⟩ := (localPointReady D hd).2 S X Y (fun p hX => hp p (hXP hX))
      (fun p hY => hp p (hYP hY)) (fun p hX => hs p (hXP hX)) (fun p hY => hs p (hYP hY)) hx nx hy ny
    refine ⟨L',R',hden,fun s => h.split hu hd (hr _ (Finset.Subset.refl _)) s⟩
end Erdos1083.MotionMoment3
end
end File_LocalProjectedRank

section File_LocalCloudCharge
/-  # Physical hypotheses for projected-charge bounds on local rich-motion packets -/
noncomputable section
open scoped Matrix
namespace Erdos1083.MotionMoment3
open CayleyCenter CloudCharge Hilbert BaseSupport
variable {Z : Type*} {a b : Z → Fin 3 → ℝ} {T : Finset Z} {D q : ℕ}
theorem PointReady.pointReg (h : PointReady a b T D q) {k K : Type} [Field k] [Field K]
    [Algebra k K] (ι : ℝ →+* k) :
    CloudCharge.PointReg (K := K) T (fun z => ι ∘ a z) (fun z => ι ∘ b z) (q * D) 1 := by
  intro B hB A _ _ φ hker
  rw [one_mul]
  apply h.regular ((algebraMap k K).comp ι) φ B hB
  intro z hz
  have he : ((algebraMap k K).comp ι) ∘ Sum.elim (b z) (a z) =
      algebraMap k K ∘ Sum.elim (ι ∘ b z) (ι ∘ a z) := by
    funext v; cases v <;> rfl
  rw [he]; exact hker z hz
theorem PointReady.pointClip (h : PointReady a b T D q) {k : Type} [Field k] (ι : ℝ →+* k) :
    CloudCharge.PointClip T (fun z => ι ∘ a z) (fun z => ι ∘ b z) D 1 := by
  intro B hB hn
  simpa only [one_mul, show 3-1=2 from rfl] using h.nullsMap ι B hB hn
theorem localProjectionLaw_of_pointCharge {k K : Type} [Field k] [Field K] [Algebra k K]
    (ι : ℝ →+* k) (t : Fin 3) (u : Edge 3 → K) (fee : ℕ)
    (h : ∀ (Z : Type) (a b : Z → Fin 3 → k) (T : Finset Z) (D : ℕ), 0 < D →
      T.card ≤ D^3 → CloudCharge.PointReg (K := K) T a b (4 * D) 1 →
      CloudCharge.PointClip T a b D 1 → ∀ s : Bool,
      T.card ≤ fee * imageHilbert (cloud (fun z : T => (algebraMap k K ∘ b z) -
        (cayley u * Matrix.diagonal (fun j => if j = t then (if s then (-1 : K) else 1) else 1)) *ᵥ
          (algebraMap k K ∘ a z))) D) :
    LocalProjectionLaw K ((algebraMap k K).comp ι) t u fee 1 := by
  intro Z a b T D hd hT s
  simpa only [one_mul, translatedHilbert, RealFrame.visible, RingHom.coe_comp, Function.comp_assoc] using h Z _ _ T D hd hT.mass (hT.pointReg ι) (hT.pointClip ι) s
end Erdos1083.MotionMoment3
end
end File_LocalCloudCharge

section File_CanonicalStudyRanks
/-  # Three-dimensional motion specialization of a signed Cayley point bound -/
noncomputable section
open scoped Matrix
namespace Erdos1083.MotionMoment3
open Hilbert BaseSupport CloudCharge StudyPackets SphericalCoordinates PolynomialPackets
local notation "K₃" => CanonicalFrameField.F ℂ (CayleyCenter.Edge 3)
local notation "u₃" => CanonicalFrameField.u ℂ (CayleyCenter.Edge 3)
local notation "μ" => algebraMap ℂ K₃
theorem localRanks_of_canonicalPoint (fee : ℕ)
    (h : ∀ (sgn : K₃), sgn = 1 ∨ sgn = -1 → ∀ {Z : Type} (T : Finset Z)
      (a b : Z → Fin 3 → ℂ) {D : ℕ}, 0 < D → T.card ≤ 1 * D^3 →
      PointReg (K := K₃) T a b (4 * D) 1 → PointClip T a b D 1 →
      T.card ≤ fee * max 1 1 * imageHilbert (cloud fun i : T =>
        (μ ∘ b i) - (MixedFrameField.signedCayley (0 : Fin 3) sgn u₃) *ᵥ (μ ∘ a i)) D) :
    (∀ P : Finset Euclidean3, EuLocalRank P (Deltas (fun x : Euclidean3 => x.ofLp)) fee 1) ∧
    (∀ (P : Finset Euclidean4) (S : Frame 3), UnitCloud P → (∀ p ∈ P, S p 0 ≠ 0) →
      SphLocalRank P (Deltas (site S)) fee 1) := by
  have hp : LocalProjectionLaw K₃ ((algebraMap ℂ K₃).comp (algebraMap ℝ ℂ)) 0 u₃ fee 1 := by
    refine localProjectionLaw_of_pointCharge (algebraMap ℝ ℂ) (0 : Fin 3) u₃ fee ?_
    intro Z a b T D hd hmass hreg hclip sign
    let sgn : K₃ := if sign then -1 else 1
    have hs : sgn = 1 ∨ sgn = -1 := by cases sign <;> simp [sgn]
    simpa only [max_self,mul_one,MixedFrameField.signedCayley,sgn] using
      h sgn hs T a b hd (by simpa only [one_mul] using hmass) hreg hclip
  exact hp.both (CanonicalFrameField.uIndependent ℂ _)
end Erdos1083.MotionMoment3
end
end File_CanonicalStudyRanks

section File_MotionMomentPackets
/-  # Physical polynomial packets for the rich-motion quadratic moment -/
namespace Erdos1083.PolynomialPackets
open Finset Module Submodule
variable {E σ K : Type*} [Field K] [Fintype σ]
theorem packets_of_rows (P : Finset E) (z : E → σ → K) (B : ℝ) (c : ℕ) (hc : 0 < c)
    (hd : ∀(D k : ℕ), 0 < D → 0 < k → B ≤ (k:ℝ)*D → ∀T ⊆ P, T.card ≤ 2*k*D^2 →
      T.card ≤ c*k*finrank K (span K ((fun i => BaseSupport.row D (z i)) '' (T:Set E)))) :
    MotionMoment3.Packets P (Deltas z) B c := partition_of_row_bound P z B c hc hd
section
open MvPolynomial
attribute [local instance] Classical.propDecidable
end
end Erdos1083.PolynomialPackets
end File_MotionMomentPackets

