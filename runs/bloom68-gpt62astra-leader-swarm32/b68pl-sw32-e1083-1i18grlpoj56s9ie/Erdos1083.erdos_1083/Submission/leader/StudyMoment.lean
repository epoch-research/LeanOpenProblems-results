import Submission.MotionBatches
import Submission.MotionMoment3

/-! # From real quaternion rank certificates to the physical local estimate in the moment bound -/
noncomputable section
open scoped Quaternion
attribute [local instance low] Classical.propDecidable
namespace Erdos1083.MotionMoment3
open ClosureCount ColoredLocalization StudyPackets
variable {V G : Type*}

/-- Pair labels in an ordered product with the physical matching relation. -/
def matched (f : G → V → V) (u : V×V) (g : G) := u.2=f g u.1

lemma product_degree (f : G → V → V) (X Y : Finset V) (g : G) :
    deg (matched f) (X×ˢY) g = mass (f g) X Y := by
  apply Finset.card_bij (fun u _ => u.1)
  · intro u hu
    obtain ⟨hxy,he⟩ := Finset.mem_filter.mp hu
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact Finset.mem_filter.mpr ⟨hx,(show u.2=f g u.1 from he) ▸ hy⟩
  · intro x hx y hy he
    apply Prod.ext he
    exact (Finset.mem_filter.mp hx).2.trans ((congrArg (f g) he).trans (Finset.mem_filter.mp hy).2.symm)
  · intro x hx
    obtain ⟨hX,hY⟩ := Finset.mem_filter.mp hx
    exact ⟨(x,f g x),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hX,hY⟩,rfl⟩,rfl⟩

/-- Degree orbits of pairs covering a bounded-size local rank-regular cloud. -/
def PhysicalClosure (P : Finset V) (I : ℕ → Finset V → Prop) (M : Finset G) (f : G → V → V)
    (k p : ℕ) := ∀ (D : ℕ), 0<D → ∀ X ⊆ P, I D X → X.card^2 ≤ D^3 →
      ∀ Y ⊆ P, I D Y → Y.card^2 ≤ D^3 → HasClosure (matched f) (X×ˢY) M k (p*D)

/-- The actual local-incidence endpoint. The only size loss is the `|P|^(2ε)` factor: the
threshold constant `a` is independent of `P,D` and of both physical clouds. -/
theorem localEstimate_of_physicalClosure (k p : ℕ) (hp : 0 < p) {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℕ, 1≤a ∧ ∀ (P : Finset V) (I : ℕ→Finset V→Prop) (M : Finset G) (f:G→V→V),
      PhysicalClosure P I M f k p → LocalEstimate P I M f a ((a:ℝ)*(P.card:ℝ)^(2*ε)) := by
  classical
  obtain ⟨b,_,h⟩ := bound_tail (α := V×V) (β := G) k hε
  let a := 4*b*p+1
  refine ⟨a,by dsimp [a]; omega,?_⟩
  intro P I M f hc D hD X hX hiX hnX Y hY hiY hnY
  have hT := h (matched f) (X×ˢY) M (p*D) (Nat.mul_pos hp hD) (hc D hD X hX hiX hnX Y hY hiY hnY)
  have hlow : 2*b*(p*D)< a*D := by
    rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_le_mul_right p (Nat.mul_le_mul_right b (by decide : 2≤4))).trans_lt (Nat.lt_succ_self _)) hD
  have hsub : M.filter (fun g => (a:ℝ)*D ≤ (mass (f g) X Y : ℝ)) ⊆
      M.filter (fun g => 2*b*(p*D) < mass (f g) X Y) := by
    intro g hg
    obtain ⟨hg,hgt⟩ := Finset.mem_filter.mp hg
    exact Finset.mem_filter.mpr ⟨hg,hlow.trans_le (by exact_mod_cast hgt)⟩
  have hR : richMass M f X Y ((a:ℝ)*D) ≤ (tail (matched f) (X×ˢY) M (2*b*(p*D)):ℝ) := by
    unfold richMass tail
    simp only [product_degree,Nat.cast_sum]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro _ _ _; positivity
  have hxy : (X.card:ℝ)*Y.card ≤ (P.card:ℝ)^(2:ℝ) := by
    rw [Real.rpow_two,pow_two]; gcongr
  have hbnd : ((X.card:ℝ)*Y.card)^(1+ε) ≤ ((X.card:ℝ)*Y.card)*(P.card:ℝ)^(2*ε) := by
    rw [Real.rpow_add_of_nonneg (by positivity) zero_le_one hε.le,Real.rpow_one,Real.rpow_mul (by positivity)]
    gcongr
  apply (hR.trans hT).trans
  simp only [Finset.card_product,Nat.cast_mul]
  calc 4*(b:ℝ)*(p*D)*((X.card:ℝ)*Y.card)^(1+ε)
      ≤ 4*(b:ℝ)*(p*D)*(((X.card:ℝ)*Y.card)*(P.card:ℝ)^(2*ε)) := by gcongr
    _ ≤ ((a:ℝ)*(P.card:ℝ)^(2*ε)*D)*(X.card*Y.card) := by
      have ha : 4*(b:ℝ)*p ≤ a := by exact_mod_cast (show 4*b*p≤a by dsimp [a]; omega)
      calc _ = (4*(b:ℝ)*p)*((P.card:ℝ)^(2*ε)*D*(X.card*Y.card)) := by ring
           _ ≤ (a:ℝ)*((P.card:ℝ)^(2*ε)*D*(X.card*Y.card)) := by gcongr
           _ = _ := by ring

end Erdos1083.MotionMoment3

namespace Erdos1083.StudyPackets
open scoped Matrix

/-- One explicit sign of physical source coordinates. -/
def signedThree (s : Bool) (x : Fin 3 → ℝ) : Fin 3 → ℝ := if s then -x else x

@[simp] lemma xyz_vecQ (x : Euclidean3) : xyz (vecQ x) = x.ofLp := by
  ext i; fin_cases i <;> rfl

@[simp] lemma xyz_euSource_vecQ (s : Bool) (x : Euclidean3) :
    xyz (euSource s (vecQ x)) = signedThree s x.ofLp := by cases s <;> simp [euSource,signedThree]

/-- Fixed-map choice for the interpolation in the positive or negative determinant component.
The conditional is on the source sign only; the visible interpolants are in the physical basis. -/
def SignedSplit {Z : Type*} (a b : Z → Fin 3 → ℝ) (U : Finset Z) (sign : Bool) (k D : ℕ) :=
  ∀ C ⊆ U, ∃ A ⊆ C, C.card ≤ k*A.card ∧ ∃ M : Matrix (Fin 3) (Fin 3) ℝ,
    Mᵀ*M=1 ∧ M.det=(if sign then -1 else 1) ∧ ∃ P : A → MvPolynomial (Fin 3) ℝ,
    (∀ i, (P i).totalDegree ≤ D) ∧ ∀ i j : A,
      MvPolynomial.eval (b i-M *ᵥ a i) (P j) = if i.val=j.val then 1 else 0

theorem matrixTranslatedSplit_signed {Z : Type*} {a b : Z → Fin 3 → ℝ} {U : Finset Z} {k D : ℕ}
    (s : Bool) (h : SignedSplit a b U s k D) : MatrixTranslatedSplit (signedThree s ∘ a) b U k D := by
  intro C hC
  obtain ⟨A,hA,hc,M,hM,hdet,P,hP,hδ⟩ := h C hC
  cases s
  · exact ⟨A,hA,hc,M,hM,hdet,P,hP,hδ⟩
  · refine ⟨A,hA,hc,-M,?_,?_,P,hP,?_⟩
    · simpa using hM
    · simp only [if_true] at hdet; rw [Matrix.det_neg,hdet]; norm_num
    · intro i j; simpa [signedThree,Matrix.neg_mulVec,Matrix.mulVec_neg] using hδ i j
end Erdos1083.StudyPackets

namespace Erdos1083.MotionMoment3
open ClosureCount ColoredLocalization StudyPackets

/-- Euclidean physical interpolation on each ordered local product, in each orthogonal component. -/
def EuLocalRank (P : Finset Euclidean3) (I : ℕ → Finset Euclidean3 → Prop) (k q : ℕ) :=
  ∀ (D : ℕ), 0<D → ∀ X ⊆ P, I D X → X.card^2 ≤ D^3 → ∀ Y ⊆ P, I D Y → Y.card^2 ≤ D^3 →
    ∀ s : Bool, SignedSplit (fun z : Euclidean3×Euclidean3 => z.1.ofLp) (fun z => z.2.ofLp) (X×ˢY) s k (q*D)

theorem euPhysicalClosure (P : Finset Euclidean3) (I : ℕ → Finset Euclidean3 → Prop)
    (M : Finset (Euclidean3 ≃ᵃⁱ[ℝ] Euclidean3)) {k q : ℕ} (h : EuLocalRank P I k q) :
    PhysicalClosure P I M (fun g => g) (2*(k*14641)) (4*q) := by
  intro D hD X hX hiX hnX Y hY hiY hnY
  have hs := h D hD X hX hiX hnX Y hY hiY hnY
  have hc := eu_affine_hasClosure (a:=Prod.fst) (b:=Prod.snd) (X×ˢY) M (k:=k) (D:=q*D)
    (fun _ _ _ _ hh => hh) (fun s => by
       simpa only [Function.comp_def,xyz_vecQ,xyz_euSource_vecQ] using matrixTranslatedSplit_signed s (hs s))
  rw [show 4*q*D = 2*(2*(q*D)) by ring]; exact hc

/-- Physical Witt coordinates in Euclidean four-space after two independent orthogonal rotations. -/
def wittSource (L R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (z : Euclidean4×Euclidean4) : Fin 3 → ℝ :=
  fun j => (L z.1 0+R z.2 0)⁻¹ * L z.1 j.succ

def wittTarget (L R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4) (z : Euclidean4×Euclidean4) : Fin 3 → ℝ :=
  fun j => (L z.1 0+R z.2 0)⁻¹ * R z.2 j.succ

/-- The spherical rank certificate in each local cloud. The two real frames may be chosen afresh
on each cloud pair; actual motions will be conjugated by these frames. -/
def SphLocalRank (P : Finset Euclidean4) (I : ℕ → Finset Euclidean4 → Prop) (k q : ℕ) :=
  ∀ (D : ℕ), 0<D → ∀ X ⊆ P, I D X → X.card^2 ≤ D^3 → ∀ Y ⊆ P, I D Y → Y.card^2 ≤ D^3 →
    ∃ L R : Euclidean4 ≃ₗᵢ[ℝ] Euclidean4, (∀ x ∈ X, ∀ y ∈ Y, L x 0+R y 0 ≠ 0) ∧
      ∀ s : Bool, SignedSplit (wittSource L R) (wittTarget L R) (X×ˢY) s k (q*D)

theorem sphPhysicalClosure (P : Finset Euclidean4) (I : ℕ → Finset Euclidean4 → Prop)
    (M : Finset (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)) {k q : ℕ}
    (hu : ∀ z ∈ P, ‖z‖=1) (hn : ∀ x ∈ P, ∀ y ∈ P, x ≠ -y) (h : SphLocalRank P I k q) :
    PhysicalClosure P I M (fun g => g) (2*(k*14641)) (4*q) := by
  intro D hD X hX hiX hnX Y hY hiY hnY
  obtain ⟨L,R,hden,hs⟩ := h D hD X hX hiX hnX Y hY hiY hnY
  have hc := sph_linear_hasClosure (a:=Prod.fst) (b:=Prod.snd) (X×ˢY) M (k:=k) (D:=q*D)
    (L.trans quatFour) (R.trans quatFour) (fun _ _ _ _ hh => hh)
    (fun i hi => hu i.1 (hX (Finset.mem_product.mp hi).1))
    (fun i hi => hu i.2 (hY (Finset.mem_product.mp hi).2))
    (fun i hi j hj => hn i.1 (hX (Finset.mem_product.mp hi).1) j.1 (hX (Finset.mem_product.mp hj).1))
    (fun i hi => hden i.1 (Finset.mem_product.mp hi).1 i.2 (Finset.mem_product.mp hi).2) (fun s => by
      have heq : (fun z : Euclidean4×Euclidean4 => xyz (chartSrc (sphSource s (quatFour (L z.1))) (quatFour (R z.2)))) = signedThree s ∘ wittSource L R := by
        funext z j; rw [xyz_chartSrc_frame]; cases s <;> simp [signedThree,wittSource]
      simp only [LinearIsometryEquiv.trans_apply,heq,xyz_chartTgt_frame]
      exact matrixTranslatedSplit_signed s (hs s))
  rw [show 4*q*D = 2*(2*(q*D)) by ring]; exact hc
end Erdos1083.MotionMoment3

namespace Erdos1083.MotionMoment3
open ClosureCount ColoredLocalization StudyPackets

/-- The `LocalEstimate` statement used by `high_moment`, on actual unparameterized affine motions. -/
theorem euLocalEstimate (k q : ℕ) (hq : 0 < q) {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℕ, 1≤a ∧ ∀ (P : Finset Euclidean3) (I : ℕ→Finset Euclidean3→Prop)
      (M : Finset (Euclidean3 ≃ᵃⁱ[ℝ] Euclidean3)), EuLocalRank P I k q →
      LocalEstimate P I M (fun g => g) a ((a:ℝ)*(P.card:ℝ)^(2*ε)) := by
  obtain ⟨a,ha,H⟩ := localEstimate_of_physicalClosure (V:=Euclidean3) (G:=Euclidean3 ≃ᵃⁱ[ℝ] Euclidean3)
    (2*(k*14641)) (4*q) (by positivity) hε
  exact ⟨a,ha,fun P I M h => H P I M _ (euPhysicalClosure P I M h)⟩

/-- The same `LocalEstimate` on actual unparameterized orthogonal maps of the three-sphere. -/
theorem sphLocalEstimate (k q : ℕ) (hq : 0 < q) {ε : ℝ} (hε : 0<ε) :
    ∃ a : ℕ, 1≤a ∧ ∀ (P : Finset Euclidean4) (I : ℕ→Finset Euclidean4→Prop)
      (M : Finset (Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)), (∀ z ∈ P, ‖z‖=1) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ -y) → SphLocalRank P I k q →
      LocalEstimate P I M (fun g => g) a ((a:ℝ)*(P.card:ℝ)^(2*ε)) := by
  obtain ⟨a,ha,H⟩ := localEstimate_of_physicalClosure (V:=Euclidean4) (G:=Euclidean4 ≃ₗᵢ[ℝ] Euclidean4)
    (2*(k*14641)) (4*q) (by positivity) hε
  exact ⟨a,ha,fun P I M hu hn h => H P I M _ (sphPhysicalClosure P I M hu hn h)⟩

/-- Transport a local estimate to a faithfully indexed finite list of motions. -/
theorem LocalEstimate.pull_index {V G H : Type*} {P : Finset V} {I : ℕ→Finset V→Prop}
    {M : Finset G} (j : G → H) {f : H→V→V} {a z : ℝ}
    (hj : Set.InjOn j M) (h : LocalEstimate P I (M.image j) f a z) :
    LocalEstimate P I M (f ∘ j) a z := by
  intro D hD X hX hiX hnX Y hY hiY hnY
  have he := h D hD X hX hiX hnX Y hY hiY hnY
  simpa only [richMass,Finset.sum_filter,Finset.sum_image hj,Function.comp_apply] using he
end Erdos1083.MotionMoment3
