import Mathlib

/-! # From equal-distance packets to projected angular walls

For two split vectors `x,y` the Householder packet is an affine graph in the
orientation parameter `v`. A polynomial containing the target packets induces
on a separated source packet a nonzero polynomial. After homogenizing, its
zeros contain the *entire projected rays* of all incident targets. Multiplying
by the first coordinate accounts for all directions on the boundary of the
orientation chart, so no hypotheses on individual label coordinates are needed.
Everything works over an arbitrary infinite field, including the generic frame
coefficient field (only the passage from actual Euclidean distances uses `ℝ`). -/

noncomputable section
namespace Erdos1083.HouseholderWalls
open MvPolynomial
open scoped BigOperators Matrix

variable {K : Type*} [Field K] {d : ℕ}

abbrev Site (d : ℕ) (K : Type*) := Fin (d+1) → K
abbrev Orient (d : ℕ) (K : Type*) := Fin d → K
abbrev Var (d : ℕ) := Fin d ⊕ Fin (d+1)

/-- The affine part of a packet; the variables are packed as `Sum.elim v(...)`. -/
def ordinate (w u : Site d K) (v : Orient d K) : Site d K :=
  Fin.cons (u 0 + ∑ j, u j.succ * v j) (fun j ↦ w j.succ - w 0 * v j)

def sheet (w u : Site d K) (v : Orient d K) : Var d → K :=
  Sum.elim v (ordinate w u v)

/-- Flip the distinguished coordinate of the source frame. Thus the global
point/label rank and the angular direction rank are tested in opposite parities. -/
def flip (x : Site d K) : Site d K := Fin.cons (-x 0) (Fin.tail x)

theorem ordinate_zero (x y : Site d K) : ordinate (y-x) (y+x) 0 = y-flip x := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [ordinate,flip,Fin.tail_def]

/-- The quadratic norm used over a split coefficient field. -/
def normSq (x : Site d K) : K := ∑ i, x i ^ 2

/-- With `w=y-x` and `u=y+x`, this is the split equal-length equation. -/
def Touch (w u W U : Site d K) : Prop := ∑ i, (U i-u i)*(W i-w i) = 0

lemma touch_of_normSq_eq (x y x' y' : Site d K)
    (he : normSq (y'-y) = normSq (x'-x)) : Touch (y-x) (y+x) (y'-x') (y'+x') := by
  unfold normSq at he
  unfold Touch
  convert sub_eq_zero.mpr he using 1
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _; simp only [Pi.add_apply,Pi.sub_apply]; ring

def slope (s : Site d K) : Orient d K := fun j ↦ s j.succ / s 0

private lemma coordinate_times (s : Site d K) (hs : s 0 ≠ 0) (j : Fin d) :
    slope s j * s 0 = s j.succ := div_mul_cancel₀ _ hs

/-- Actual meeting in the affine parameter away from the distinguished boundary. -/
lemma sheet_slope_eq (w u W U : Site d K) (h : Touch w u W U) (h₀ : (W-w) 0 ≠ 0) :
    sheet w u (slope (W-w)) = sheet W U (slope (W-w)) := by
  have hs (i : Fin d) : slope (W-w) i * (W 0-w 0) = W i.succ-w i.succ :=
    coordinate_times (W-w) h₀ i
  have hz : (U 0 - u 0 + ∑ i : Fin d, (U i.succ-u i.succ)*slope (W-w) i) *
      (W 0 - w 0) = 0 := by
    unfold Touch at h
    rw [Fin.sum_univ_succ] at h
    rw [add_mul,Finset.sum_mul]
    simpa only [mul_assoc,hs] using h
  have haz := (mul_eq_zero.mp hz).resolve_right h₀
  funext i
  rcases i with j | j
  · rfl
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · change u 0 + ∑ i, u i.succ * slope (W-w) i = U 0 + ∑ i, U i.succ * slope (W-w) i
      simp_rw [sub_mul,Finset.sum_sub_distrib] at haz
      linear_combination -haz
    · change w k.succ - w 0 * slope (W-w) k = W k.succ - W 0 * slope (W-w) k
      linear_combination hs k

/-- Polynomial coordinates of the packet, affine in the orientation. -/
def graphVar (w u : Site d K) : Var d → MvPolynomial (Fin d) K :=
  Sum.elim X (Fin.cons (C (u 0) + ∑ j, C (u j.succ) * X j)
    (fun j ↦ C (w j.succ) - C (w 0) * X j))

@[simp] lemma eval_graphVar (w u : Site d K) (v : Orient d K) (i : Var d) :
    eval v (graphVar w u i) = sheet w u v i := by
  rcases i with j | j
  · simp [graphVar,sheet]
  · refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [graphVar,sheet,ordinate]

lemma graphVar_degree (w u : Site d K) (i : Var d) : (graphVar w u i).totalDegree ≤ 1 := by
  have hcx (c : K) (j : Fin d) : (C c * X j).totalDegree ≤ 1 :=
    (totalDegree_mul _ _).trans (by simp)
  rcases i with j | j
  · simp [graphVar]
  · refine Fin.cases ?_ (fun k ↦ ?_) j
    · dsimp [graphVar]
      exact (totalDegree_add _ _).trans (max_le (by simp)
        (totalDegree_finsetSum_le fun j _ ↦ hcx _ j))
    · dsimp [graphVar]
      exact (totalDegree_sub _ _).trans (max_le (by simp) (hcx _ _))

/-- Restriction to the graph of a single label. -/
def restrict (w u : Site d K) := bind₁ (graphVar w u)

lemma eval_restrict (w u : Site d K) (v : Orient d K) (p : MvPolynomial (Var d) K) :
    eval v (restrict w u p) = eval (sheet w u v) p := by
  change eval₂Hom (RingHom.id K) v (bind₁ _ p) = _
  rw [eval₂Hom_bind₁]
  exact congrArg (fun f : Var d → K ↦ eval f p) (funext (fun i ↦ eval_graphVar w u v i))

lemma degree_restrict (w u : Site d K) (p : MvPolynomial (Var d) K) :
    (restrict w u p).totalDegree ≤ p.totalDegree := by
  change (eval₂ C (graphVar w u) p).totalDegree ≤ _
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro a ha
  calc
    _ ≤ (C (coeff a p) : MvPolynomial (Fin d) K).totalDegree +
        (∏ i ∈ a.support, graphVar w u i ^ a i).totalDegree := totalDegree_mul _ _
    _ ≤ ∑ i ∈ a.support, a i := by
      rw [totalDegree_C,zero_add]
      refine (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      exact (totalDegree_pow ..).trans (by
        simpa only [mul_one] using Nat.mul_le_mul_left (a i) (graphVar_degree w u i))
    _ ≤ _ := le_totalDegree ha

/-- Homogenize with a marked first coordinate. The extra factor deliberately
puts the full boundary of the affine angular chart in the zero locus. -/
def toWall (p : MvPolynomial (Fin d) K) (D : ℕ) : MvPolynomial (Fin (d+1)) K :=
  X 0 * ∑ a ∈ p.support, X 0 ^ (D - ∑ i ∈ a.support, a i) *
    (C (coeff a p) * ∏ i ∈ a.support, X i.succ ^ a i)

lemma homogeneous_toWall (p : MvPolynomial (Fin d) K) {D : ℕ} (hD : p.totalDegree ≤ D) :
    (toWall p D).IsHomogeneous (D+1) := by
  unfold toWall
  rw [Nat.add_comm D 1]
  apply (isHomogeneous_X K (0 : Fin (d+1))).mul
  apply IsHomogeneous.sum
  intro a ha
  have haD : ∑ i ∈ a.support, a i ≤ D := (le_totalDegree ha).trans hD
  convert (isHomogeneous_X_pow (R:=K) (0 : Fin (d+1)) (D - ∑ i ∈ a.support, a i)).mul
    ((IsHomogeneous.prod a.support _ _ (fun i _ ↦ isHomogeneous_X_pow (R:=K) i.succ (a i))).C_mul
      (coeff a p)) using 1
  omega

lemma eval_toWall (p : MvPolynomial (Fin d) K) {D : ℕ} (hD : p.totalDegree ≤ D)
    (t : K) (v : Orient d K) :
    eval (Fin.cons t (t • v)) (toWall p D) = t^(D+1) * eval v p := by
  rw [toWall,map_mul,eval_X,Fin.cons_zero,map_sum,eval_eq v p,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have haD : ∑ i ∈ a.support, a i ≤ D := (le_totalDegree ha).trans hD
  simp only [map_mul,map_pow,eval_X,Fin.cons_zero,eval_C,map_prod,Fin.cons_succ,Pi.smul_apply,
    smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [pow_succ]
  calc
    _ = (t^(D - ∑ i ∈ a.support, a i)*t^(∑ i ∈ a.support, a i))*t *
      (coeff a p * ∏ i ∈ a.support, v i ^ a i) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel haD]

lemma eval_toWall_boundary (p : MvPolynomial (Fin d) K) (D : ℕ) {v : Site d K} (hv : v 0=0) :
    eval v (toWall p D) = 0 := by simp [toWall,hv]

lemma toWall_ne_zero [Infinite K] (p : MvPolynomial (Fin d) K) {D : ℕ}
    (hp : p ≠ 0) (hD : p.totalDegree ≤ D) : toWall p D ≠ 0 := by
  intro h
  apply hp; apply MvPolynomial.funext; intro v
  have hv := eval_toWall p hD 1 v
  simpa [h] using hv.symm

/-- The polynomial restricted along a line through the origin. -/
def onRay (v : Site d K) : MvPolynomial (Fin (d+1)) K →ₐ[K] Polynomial K :=
  aeval fun i ↦ Polynomial.C (v i) * Polynomial.X

lemma onRay_eq_zero_of_eval [Infinite K] {v : Site d K} (p : MvPolynomial (Fin (d+1)) K)
    (h : ∀ t : K, eval (t • v) p = 0) : onRay v p = 0 := by
  apply Polynomial.funext; intro t
  change Polynomial.eval t (eval₂ Polynomial.C (fun i ↦ Polynomial.C (v i) * Polynomial.X) p) = _
  have ht := h t
  rw [eval_eq] at ht
  rw [eval₂_eq]
  simpa only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_zero,Polynomial.eval_prod,Polynomial.eval_pow,Pi.smul_apply,smul_eq_mul,
    mul_comm t (v _)] using ht

/-- A wall which vanishes on some target packets but not on the current one
produces a single nonzero equation killing all projected target lines. -/
theorem crossing_wall [Infinite K] (w u : Site d K) (p : MvPolynomial (Var d) K)
    {D : ℕ} (hD : p.totalDegree ≤ D) (hred : restrict w u p ≠ 0) :
    ∃ f : MvPolynomial (Fin (d+1)) K, f ≠ 0 ∧ f.IsHomogeneous (D+1) ∧
      ∀ W U : Site d K, restrict W U p = 0 → Touch w u W U → onRay (W-w) f = 0 := by
  let r := restrict w u p
  have hr : r.totalDegree ≤ D := (degree_restrict w u p).trans hD
  refine ⟨toWall r D,toWall_ne_zero _ hred hr,homogeneous_toWall _ hr,?_⟩
  intro W U hz hWU
  apply onRay_eq_zero_of_eval
  intro t
  let s := W-w
  by_cases h₀ : s 0=0
  · exact eval_toWall_boundary r D (by change t * s 0 = 0; simp [h₀])
  · let v := slope s
    have he : t • (W-w) = Fin.cons (t*s 0) ((t*s 0) • v) := by
      funext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      change t * s j.succ = t*s 0 * v j
      have hw := coordinate_times s h₀ j
      change v j * s 0 = s j.succ at hw
      rw [← hw]; ring
    have hpt := sheet_slope_eq w u W U hWU h₀
    change sheet w u v = sheet W U v at hpt
    have hx : eval v r = 0 := by
      rw [show r = restrict w u p from rfl,eval_restrict,hpt,← eval_restrict,hz,map_zero]
    rw [he, eval_toWall r hr, hx, mul_zero]

variable {ι : Type*}

/-- Closed packets at total degree `D` relative to a finite target set. -/
def InClosure (w u : ι → Site d K) (D : ℕ) (B : Finset ι) (z : ι) : Prop :=
  ∀ p : MvPolynomial (Var d) K, p.totalDegree ≤ D →
    (∀ b ∈ B, restrict (w b) (u b) p = 0) → restrict (w z) (u z) p = 0

/-- The crossing lemma in the root-based packet-closure interface. -/
theorem wall_of_not_inClosure [Infinite K] {w u : ι → Site d K} {D : ℕ} {B : Finset ι}
    {z : ι} (hz : ¬InClosure w u D B z) :
    ∃ f : MvPolynomial (Fin (d+1)) K, f ≠ 0 ∧ f.IsHomogeneous (D+1) ∧
      ∀ b ∈ B, Touch (w z) (u z) (w b) (u b) → onRay (w b - w z) f = 0 := by
  classical
  rw [InClosure] at hz
  push Not at hz
  obtain ⟨p,hD,hB,hred⟩ := hz
  obtain ⟨f,hf,hh,h⟩ := crossing_wall (w z) (u z) p hD hred
  exact ⟨f,hf,hh,fun b hb ↦ h (w b) (u b) (hB _ hb)⟩

/-- Matrix orthogonality preserves the split quadratic forms; validity does
not need a positive-definite ordering on the coefficient field. -/
lemma normSq_mulVec (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (hM : Mᵀ*M=1)
    (x : Site d K) : normSq (M *ᵥ x) = normSq x := by
  simp only [normSq,sq]
  change (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,hM,Matrix.one_mulVec]

/-- Lift any equal-length edge, after applying the generic orthogonal source frame. -/
lemma touch_of_rotated_eq (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (hM : Mᵀ*M=1)
    (x y x' y' : Site d K) (he : normSq (y'-y) = normSq (x'-x)) :
    Touch (y-M *ᵥ x) (y+M *ᵥ x) (y'-M *ᵥ x') (y'+M *ᵥ x') := by
  apply touch_of_normSq_eq
  simpa only [← Matrix.mulVec_sub,normSq_mulVec M hM] using he

/-- An angular weighted-cap input on actual eligible neighbors. The total-degree
condition is enough: projective homogeneity is already certified by `crossing_wall`.
Indices, and hence coincident directions if present, are counted with their multiplicities. -/
def AngularCap (U : Finset ι) (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (x y : ι → Site d K)
    (R : ι → ι → Prop) (D b : ℕ) : Prop :=
  ∀ z ∈ U, ∀ A ⊆ U, (∀ t ∈ A, R z t) → ∀ f : MvPolynomial (Fin (d+1)) K,
    f ≠ 0 → f.totalDegree ≤ D →
    (∀ t ∈ A, onRay ((y t-y z) - M *ᵥ (x t-x z)) f = 0) → A.card ≤ b

/-- The heavy rows to an arbitrary target `B` are all in its packet-closure.
Thus no completeness or reciprocity assumptions on the accepted graph are needed.
Applies over the true generic frame field using only rank of its translated
point packets and the angular cap on the *same frame* and the given accepted rows. -/
theorem large_rows_le [Infinite K] (U : Finset ι)
    (M : Matrix (Fin (d+1)) (Fin (d+1)) K) (hM : Mᵀ*M=1) (x y : ι → Site d K)
    (R : ι → ι → Prop) [DecidableRel R] (D b c : ℕ)
    (he : ∀ z ∈ U, ∀ t ∈ U, R z t → normSq (y t-y z) = normSq (x t-x z))
    (hcap : AngularCap U M x y R (D+1) b)
    (B : Finset ι) (hB : B ⊆ U)
    (hc : ∀ Z ⊆ U, (∀ z ∈ Z, InClosure (fun z ↦ y z-M *ᵥ x z)
        (fun z ↦ y z+M *ᵥ x z) D B z) → Z.card ≤ c*B.card) :
    (U.filter (fun z ↦ b < (B.filter (R z)).card)).card ≤ c*B.card := by
  classical
  apply hc _ (Finset.filter_subset _ _)
  intro z hz
  obtain ⟨hzU,hr⟩ := Finset.mem_filter.mp hz
  by_contra hn
  obtain ⟨f,hf,hhom,hwall⟩ := wall_of_not_inClosure hn
  let A := B.filter (R z)
  have hAU : A ⊆ U := (Finset.filter_subset _ _).trans hB
  have ha : A.card ≤ b := by
    apply hcap z hzU A hAU (fun _ hp ↦ (Finset.mem_filter.mp hp).2) f hf hhom.totalDegree_le
    intro t ht
    obtain ⟨htB,htR⟩ := Finset.mem_filter.mp ht
    have ht' := hwall t htB (touch_of_rotated_eq M hM (x z) (y z) (x t) (y t) (he _ hzU _ (hB htB) htR))
    rwa [Matrix.mulVec_sub,show (y t-y z)-(M *ᵥ x t-M *ᵥ x z)=
      (y t-M *ᵥ x t)-(y z-M *ᵥ x z) by abel]
  exact (Nat.not_lt.mpr ha) hr

end Erdos1083.HouseholderWalls
