import Submission.PolynomialFrameDerivation
import Submission.DifferentialDescent

/-! The moving translation chart for points and whole angular rays, in any dimensions.
On intrinsic coordinates `(b,a)` put `(t,y) = (b−M a,a)` for a matrix over the frame field.
This is a triangular polynomial automorphism; a coefficient derivative applied at intrinsically
fixed directions changes the chart variables with velocities `(-(dM)y, 0)`.
-/

namespace Erdos1083.TranslationFrame
open MvPolynomial FrameDerivation
noncomputable section

variable {A B K k : Type*} [Field K] [Fintype A]
abbrev Pol (A B K : Type*) [CommSemiring K] := MvPolynomial (B ⊕ A) K

/-- Linear combination of hidden (right-tagged) variables. -/
def hiddenLinear (c : A → K) : Pol A B K := ∑ j, C (c j) * X (.inr j)

@[simp] theorem hiddenLinear_neg (c : A → K) :
    hiddenLinear (B := B) (-c) = -hiddenLinear c := by simp [hiddenLinear, Finset.sum_neg_distrib]

/-- The map that turns an intrinsic expression into chart coordinates: `b=t+M y`. -/
def shear (M : B → A → K) : Pol A B K →ₐ[K] Pol A B K :=
  aeval (Sum.elim (fun i ↦ X (.inl i) + hiddenLinear (M i)) (fun j ↦ X (.inr j)))

@[simp] theorem shear_hidden (M : B → A → K) (j : A) :
    shear M (X (.inr j)) = X (.inr j) := by simp [shear]

@[simp] theorem shear_visible (M : B → A → K) (i : B) :
    shear M (X (.inl i)) = X (.inl i) + hiddenLinear (M i) := by simp [shear]

@[simp] theorem shear_hiddenLinear (M : B → A → K) (c : A → K) :
    shear M (hiddenLinear c) = hiddenLinear c := by simp [hiddenLinear]

@[simp] theorem shear_neg_comp (M : B → A → K) :
    (shear M).comp (shear (-M)) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  rintro (i|j)
  · simp
  · simp

/-- The shear and its inverse; `shear (-M)` takes chart expressions back to intrinsic ones. -/
def equi (M : B → A → K) : Pol A B K ≃ₐ[K] Pol A B K :=
  AlgEquiv.ofAlgHom (shear M) (shear (-M)) (shear_neg_comp M)
    (by simpa only [neg_neg] using shear_neg_comp (-M))

variable [Field k] [Algebra k K]

/-- Frame derivative of `t` is `-dM y`, derivative of the physical coordinate `y` is zero. -/
def velocity (d : Derivation k K K) (M : B → A → K) : B ⊕ A → Pol A B K :=
  Sum.elim (fun i ↦ - hiddenLinear (fun j ↦ d (M i j))) (fun _ ↦ 0)

@[simp] theorem lift_hiddenLinear (d : Derivation k K K) (M : B → A → K) (c : A → K) :
    lift d (velocity d M) (hiddenLinear c) = hiddenLinear (fun j ↦ d (c j)) := by
  simp [hiddenLinear, Derivation.leibniz, velocity, mul_comm, smul_eq_mul]

/-- Intrinsic coefficient differentiation and the chart vector field are intertwined by the shear. -/
theorem commute_shear (d : Derivation k K K) (M : B → A → K) (p : Pol A B K) :
    lift d (velocity d M) (shear M p) = shear M (lift d 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    have hx : lift d (velocity d M) (shear M (X i)) = 0 := by
      cases i with
      | inl i => rw [shear_visible, map_add, lift_X, lift_hiddenLinear]; exact neg_add_cancel _
      | inr j => simp [velocity]
    simp [Derivation.leibniz, smul_eq_mul, hx, hp]


/-- Weight one on the visible `b−M a` coordinates and weight `R` on the hidden `a`. -/
def weight (A B : Type*) (R : ℕ) : B ⊕ A → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ R)

omit [Field k] [Algebra k K] in
lemma hiddenLinear_weight (R : ℕ) (c : A → K) :
    weightedTotalDegree (weight A B R) (hiddenLinear c) ≤ R := by
  classical
  apply Finset.sup_le
  intro m hm
  obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  change m ∈ (C (c j) * X (Sum.inr j : B ⊕ A)).support at h
  rw [← MvPolynomial.smul_eq_C_mul] at h
  have hi := MvPolynomial.support_smul h
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hi
  rw [hi, Finsupp.weight_single]
  simp [weight]

theorem weightedTotalDegree_frame (d : Derivation k K K) (M : B → A → K) (R : ℕ) (p : Pol A B K) :
    weightedTotalDegree (weight A B R) (lift d (velocity d M) p) ≤
      weightedTotalDegree (weight A B R) p + R := by
  apply weightedTotalDegree_lift
  rintro (i|j)
  · change weightedTotalDegree _ (-hiddenLinear _) ≤ 1 + R
    change _root_.Finset.sup ((-hiddenLinear (B:=B) (fun j ↦ d (M i j))).support) _ ≤ _
    rw [MvPolynomial.support_neg]
    exact (hiddenLinear_weight R _).trans (Nat.le_add_left ..)
  · simp [velocity, MvPolynomial.weightedTotalDegree_zero]

variable {F : Type*} [Field F] [Algebra K F]

/-- Evaluating at an intrinsic point `(b,a)` in moving coordinates. `F` may also be the
function field of an entire intrinsic ray; in that case its radial parameter is held fixed. -/
def sample (M : B → A → K) (a : A → F) (b : B → F) : B ⊕ A → F :=
  Sum.elim (fun i ↦ b i - ∑ j, algebraMap K F (M i j) * a j) a

@[simp] theorem eval_hiddenLinear (M : B → A → K) (a : A → F) (b : B → F) (c : A → K) :
    aeval (sample M a b) (hiddenLinear c) = ∑ j, algebraMap K F (c j) * a j := by
  simp [hiddenLinear, sample]

/-- The value of any intrinsic equation is preserved by changing both chart and point. -/
theorem eval_shear (M : B → A → K) (a : A → F) (b : B → F) (p : Pol A B K) :
    aeval (sample M a b) (shear M p) = aeval (Sum.elim b a) p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ i hp =>
    simp only [map_mul,hp]
    congr 1
    cases i with
    | inl i => rw [shear_visible, map_add, eval_hiddenLinear, aeval_X, aeval_X]; simp [sample]
    | inr j => simp [sample]

variable [Algebra k F] [IsScalarTower k K F]

theorem chain_rule_at_sample (d : Derivation k K K) (D : Derivation k F F)
    (hd : ∀ a : K, D (algebraMap K F a) = algebraMap K F (d a))
    (M : B → A → K) (a : A → F) (b : B → F)
    (ha : ∀ j, D (a j) = 0) (hb : ∀ i, D (b i) = 0) (p : Pol A B K) :
    aeval (sample M a b) (lift d (velocity d M) p) = D (aeval (sample M a b) p) := by
  apply chain_rule _ _ hd
  rintro (i|j)
  · change D (b i - ∑ j, algebraMap K F (M i j) * a j) = aeval (sample M a b) (-hiddenLinear (fun j ↦ d (M i j)))
    rw [map_neg]
    simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, hd, ha, hb, mul_zero,
      zero_add, zero_sub]
    rw [eval_hiddenLinear]
    simp only [mul_comm]
  · simp [sample, velocity, ha]

/-- Every stable translation-chart ideal comes from equations over the common constant
field after undoing the shear. The conclusion is an equality of ideals, not just of zero loci. -/
theorem invariant_chart_descends {τ : Type*} (ders : τ → Derivation k K K)
    (hker : ∀ c : K, (∀ i, ders i c = 0) → c ∈ Set.range (algebraMap k K))
    (M : B → A → K) (I : Ideal (Pol A B K))
    (hst : ∀ i p, p ∈ I → lift (ders i) (velocity (ders i) M) p ∈ I) :
    ∃ J : Ideal (Pol A B k), (J.map (MvPolynomial.map (algebraMap k K))).map (shear M) = I := by
  let P := I.comap (shear M)
  have hP : ∀ i p, p ∈ P → lift (ders i) 0 p ∈ P := by
    intro i p hp
    change shear M (lift (ders i) 0 p) ∈ I
    exact (commute_shear (ders i) M p) ▸ hst i (shear M p) hp
  let j := MvPolynomial.map (σ:=B⊕A) (algebraMap k K)
  refine ⟨P.comap j, ?_⟩
  have hmap := DifferentialDescent.ideal_map_comap_derivations ders hker
    (fun i ↦ lift (σ:=B⊕A) (ders i) 0) (fun i c ↦ lift_C _ _ _) (fun i x ↦ lift_X _ _ _) P hP
  change ((P.comap j).map j).map (shear M) = I
  rw [show (P.comap j).map j = P from hmap]
  exact Ideal.map_comap_of_surjective (shear M) (equi M).surjective I

end
end Erdos1083.TranslationFrame
