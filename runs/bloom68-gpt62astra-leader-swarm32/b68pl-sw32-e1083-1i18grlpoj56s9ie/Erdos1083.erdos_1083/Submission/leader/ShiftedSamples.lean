import Submission.KummerShift
import Submission.P21ParamSamples

/-! # Constant hidden-coordinate shift in actual moving-frame samples

Keep the visible chart `t=b-Ma` while changing hidden variables to `y=a-c`. The angular
version represents an entire ray by a single prime ideal. Its visible ideal is unshifted.
-/
namespace Erdos1083.ShiftedSamples
noncomputable section

open MvPolynomial FrameDerivation WeightedDescent KummerShift
open TranslationFrame (Pol hiddenLinear)
open scoped Classical

variable {k K H V ι τ : Type*} [Field k] [Field K] [Algebra k K]

/-- Pad a hidden-coordinate constant with zero in the visible coordinates. -/
abbrev constants (c : H → k) : V ⊕ H → k := Sum.elim 0 c
/-- The new coordinates carry ordinary translation in just the right-tagged variables. -/
abbrev plus (c : H → k) : Pol H V K →ₐ[K] Pol H V K := translate (algebraMap k K ∘ constants c)
/-- The inverse coordinate map. -/
abbrev minus (c : H → k) : Pol H V K →ₐ[K] Pol H V K := translate (-(algebraMap k K ∘ constants c))

@[simp] theorem plus_minus (c : H → k) (p : Pol H V K) : plus c (minus c p) = p :=
  DFunLike.congr_fun (translate_neg_comp (algebraMap k K ∘ constants c)) p

@[simp] theorem minus_plus (c : H → k) (p : Pol H V K) : minus c (plus c p) = p := by
  simpa only [neg_neg, AlgHom.comp_apply, AlgHom.id_apply] using
    DFunLike.congr_fun (translate_neg_comp (-(algebraMap k K ∘ constants c))) p

variable [Fintype H]

/-- Compose the shear with the constant hidden-coordinate translation. -/
def shear (M : V → H → K) (c : H → k) : Pol H V K →ₐ[K] Pol H V K :=
  (plus c).comp (TranslationFrame.shear M)

@[simp] theorem shear_hidden (M : V → H → K) (c : H → k) (i : H) :
    shear M c (X (.inr i)) = X (.inr i) + C (algebraMap k K (c i)) := by
  simp [shear, plus, constants]

@[simp] theorem shear_visible (M : V → H → K) (c : H → k) (j : V) :
    shear M c (X (.inl j)) = X (.inl j) + ∑ i, C (M j i) * (X (.inr i) + C (algebraMap k K (c i))) := by
  simp [shear, plus, constants, hiddenLinear]

theorem shear_eq_aeval (M : V → H → K) (c : H → k) :
    shear M c = aeval (Sum.elim (fun j => X (.inl j) + ∑ i, C (M j i) * (X (.inr i) + C (algebraMap k K (c i))))
      (fun i => X (.inr i) + C (algebraMap k K (c i)))) := by
  apply MvPolynomial.algHom_ext
  rintro (j | i) <;> simp

/-- The frame velocities in the shifted chart. -/
def velocity (d : Derivation k K K) (M : V → H → K) (c : H → k) : V ⊕ H → Pol H V K :=
  plus c ∘ TranslationFrame.velocity d M

@[simp] theorem velocity_hidden (d : Derivation k K K) (M : V → H → K) (c : H → k) (i : H) :
    velocity d M c (.inr i) = 0 := by simp [velocity, TranslationFrame.velocity]

@[simp] theorem velocity_visible (d : Derivation k K K) (M : V → H → K) (c : H → k) (j : V) :
    velocity d M c (.inl j) = -∑ i, C (d (M j i)) * (X (.inr i) + C (algebraMap k K (c i))) := by
  simp [velocity, plus, constants, TranslationFrame.velocity, hiddenLinear]

theorem commute (d : Derivation k K K) (M : V → H → K) (c : H → k) (p : Pol H V K) :
    lift d (velocity d M c) (plus c p) = plus c (lift d (TranslationFrame.velocity d M) p) :=
  commute_of_constant (constants c) _ _ (fun a => by simp) (fun i => by simp [velocity]) _

theorem undo_commute (d : Derivation k K K) (M : V → H → K) (c : H → k) (p : Pol H V K) :
    minus c (lift d (velocity d M c) p) = lift d (TranslationFrame.velocity d M) (minus c p) := by
  rw [← minus_plus c (lift d (TranslationFrame.velocity d M) (minus c p)), ← commute, plus_minus]

/-- Stability in the actual differential frame. -/
def Horizontal (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k) (P : Ideal (Pol H V K)) : Prop :=
  ∀ i p, p ∈ P → lift (ders i) (velocity (ders i) M c) p ∈ P

/-- Differential rigidity for the shifted chart: every horizontal ideal descends from
an intrinsic constant ideal by the shifted-shear map, not by a different frame. -/
theorem invariant_chart_descends (ders : ι → Derivation k K K)
    (hker : ∀ a : K, (∀ i, ders i a = 0) → a ∈ Set.range (algebraMap k K))
    (M : V → H → K) (c : H → k) (I : Ideal (Pol H V K)) (hst : Horizontal ders M c I) :
    ∃ J : Ideal (Pol H V k), (J.map (MvPolynomial.map (algebraMap k K))).map (shear M c) = I := by
  let T := plus (V:=V) (K:=K) c
  let P := I.comap T
  have hP : P21FrameSamples.Horizontal ders M P := by
    intro i p hp
    change plus c (lift (ders i) (TranslationFrame.velocity (ders i) M) p) ∈ I
    rw [← commute]
    exact hst i _ hp
  obtain ⟨J, hJ⟩ := TranslationFrame.invariant_chart_descends ders hker M P hP
  use J
  have hh := Ideal.map_map (I := J.map (MvPolynomial.map (σ:=V⊕H) (algebraMap k K)))
    (f := (TranslationFrame.shear M).toRingHom) (g := T.toRingHom)
  rw [← show ((J.map _).map (TranslationFrame.shear M)).map T = (J.map _).map (shear M c) from hh, hJ]
  exact Ideal.map_comap_of_surjective T (fun p => ⟨minus c p, plus_minus c _⟩) I

/-- The support weight used by the polynomial-frame estimates is exactly the ordinary
pullback degree used by `WeightedDescent`. -/
theorem deg_lift_eq_weightedTotalDegree {σ : Type*} [Fintype σ] (w : σ → ℕ)
    (hw : ∀ i, 0 < w i) (p : MvPolynomial σ K) :
    (KummerPieces.lift w p).totalDegree = weightedTotalDegree w p := by
  have hh (D : ℕ) : p ∈ KummerPieces.weightedSpace w 0 D ↔ weightedTotalDegree w p ≤ D := by
    change _ ↔ p.support.sup (Finsupp.weight w) ≤ D
    rw [Finset.sup_le_iff]
    have he (m : σ →₀ ℕ) : Finsupp.weight w m = ∑ i, w i * m i := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
      simp only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
    change (∀ m ∈ p.support, 0 + ∑ i, w i * m i ≤ D) ↔ _
    simp only [he, zero_add]
  exact Nat.le_antisymm ((KummerPieces.mem_weightedSpace_iff hw _ _).mp ((hh _).mpr le_rfl))
    ((hh _).mp ((KummerPieces.mem_weightedSpace_iff hw _ _).mpr le_rfl))

/-- A constant hidden shift does not worsen the frame-derivative budget. -/
theorem frame_degree [Fintype V] (d : Derivation k K K) (M : V → H → K) (c : H → k)
    (R : ℕ) (hR : 0 < R) (p : Pol H V K) :
    (KummerPieces.lift (TranslationFrame.weight H V R) (lift d (velocity d M c) p)).totalDegree ≤
      (KummerPieces.lift (TranslationFrame.weight H V R) p).totalDegree + R := by
  let w := TranslationFrame.weight H V R
  have hw : ∀ i, 0 < w i := fun i => Sum.recOn i (fun _ => Nat.zero_lt_one) (fun _ => hR)
  have hdg (q : Pol H V K) : (KummerPieces.lift w (plus c q)).totalDegree = (KummerPieces.lift w q).totalDegree :=
    shiftedLift_degree w hw _ q
  have h := TranslationFrame.weightedTotalDegree_frame d M R (minus c p)
  rw [← deg_lift_eq_weightedTotalDegree w hw, ← deg_lift_eq_weightedTotalDegree w hw] at h
  calc
    _ = (KummerPieces.lift w (plus c (lift d (TranslationFrame.velocity d M) (minus c p)))).totalDegree := by
      rw [← commute, plus_minus]
    _ ≤ (KummerPieces.lift w (minus c p)).totalDegree + R := (hdg _).trans_le h
    _ = _ := by rw [← hdg (minus c p), plus_minus]

/-- Move a genuine unshifted sample family through the hidden-coordinate shift. -/
def shiftSamples (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (s : Samples (Pol H V K) τ) (hf : ∀ z, P21FrameSamples.Horizontal ders M (s.ideal z)) :
    Samples (Pol H V K) τ where
  ideal z := (s.ideal z).comap (minus c)
  prime z := (s.prime z).comap _
  horizontal := Horizontal ders M c
  fixed z i p hp := by
    change minus c (lift (ders i) (velocity (ders i) M c) p) ∈ s.ideal z
    rw [undo_commute]
    exact hf z i _ hp

/-- Composing a shifted sample ideal with the visible inclusion is unaffected by shifting:
this is equality of ideals in the entire visible polynomial ring. -/
theorem comap_visible (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (s : Samples (Pol H V K) τ) (hf : ∀ z, P21FrameSamples.Horizontal ders M (s.ideal z)) (z : τ) :
    ((shiftSamples ders M c s hf).ideal z).comap (rename (Sum.inl : V → V ⊕ H)) =
      (s.ideal z).comap (rename (Sum.inl : V → V ⊕ H)) := by
  ext p
  change minus c (rename Sum.inl p) ∈ s.ideal z ↔ rename Sum.inl p ∈ s.ideal z
  rw [show minus c (rename Sum.inl p) = rename Sum.inl p from translate_fixes_rename _ _ (fun i => by simp [constants]) _]

/-- Uniform avoidance for any finite family, independent of the later component tree. -/
theorem exists_unramified [Infinite k] [Finite V] [Finite τ]
    (ders : ι → Derivation k K K) (M : V → H → K) (s : Samples (Pol H V K) τ)
    (hf : ∀ z, P21FrameSamples.Horizontal ders M (s.ideal z)) :
    ∃ c : H → k, ∀ z i, X (Sum.inr i) ∉ (shiftSamples ders M c s hf).ideal z := by
  obtain ⟨a, ha⟩ := KummerShift.exists_shift (k:=k) (σ:=V⊕H) s.ideal (fun z => (s.prime z).ne_top)
  refine ⟨fun _ => a, fun z i => ?_⟩
  change minus (fun _ : H => a) (X (.inr i)) ∉ s.ideal z
  simpa [minus, constants, sub_eq_add_neg] using ha z (Sum.inr i)

/-- Constant physical points in the frame shifted only in its hidden coordinates. -/
abbrev pointSamples (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (a : τ → H → k) (b : τ → V → k) : Samples (Pol H V K) τ :=
  shiftSamples ders M c (P21FrameSamples.pointSamples ders M a b) (P21FrameSamples.pointSamples ders M a b).fixed

/-- Polynomial-parametric samples, including all full rays. -/
abbrev paramSamples {ρ : Type*} (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (x : τ → V ⊕ H → MvPolynomial ρ k) : Samples (Pol H V K) τ :=
  shiftSamples ders M c (P21FrameSamples.paramSamples ders M x) (P21FrameSamples.paramSamples ders M x).fixed

/-- Every `λ u` on a given intrinsic ray is represented simultaneously. -/
abbrev raySamples (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (u : τ → V ⊕ H → k) : Samples (Pol H V K) τ :=
  paramSamples ders M c (fun z => P21FrameSamples.lineParams 0 (u z))

/-- Read the shifted chart at an actual constant or parametric point. -/
def chartPoint (M : V → H → K) (c : H → k) (a : H → K) (b : V → K) : V ⊕ H → K :=
  TranslationFrame.sample M a b - algebraMap k K ∘ constants c

@[simp] theorem chartPoint_hidden (M : V → H → K) (c : H → k) (a : H → K) (b : V → K) (i : H) :
    chartPoint M c a b (.inr i) = a i - algebraMap k K (c i) := rfl

@[simp] theorem chartPoint_visible (M : V → H → K) (c : H → k) (a : H → K) (b : V → K) (i : V) :
    chartPoint M c a b (.inl i) = b i - ∑ j, M i j * a j := by
  simp [chartPoint, TranslationFrame.sample, constants]

theorem eval_minus (M : V → H → K) (c : H → k) (a : H → K) (b : V → K) (p : Pol H V K) :
    aeval (TranslationFrame.sample M a b) (minus c p) = aeval (chartPoint M c a b) p := by
  rw [minus, eval_translate]
  congr 2
  funext i
  simp [chartPoint, sub_eq_add_neg]

/-- Point membership as actual evaluation at `(b−Ma,a−c)`. -/
theorem mem_point_iff (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (a : τ → H → k) (b : τ → V → k) (z : τ) (p : Pol H V K) :
    p ∈ (pointSamples ders M c a b).ideal z ↔
      aeval (chartPoint M c (algebraMap k K ∘ a z) (algebraMap k K ∘ b z)) p = 0 := by
  change aeval (TranslationFrame.sample M _ _) (minus c p) = 0 ↔ _
  rw [eval_minus]

/-- Whole-ray membership as vanishing at every point, including zero scale. -/
theorem mem_ray_iff [Infinite K] (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (u : τ → V ⊕ H → k) (z : τ) (p : Pol H V K) :
    p ∈ (raySamples ders M c u).ideal z ↔ ∀ t : K,
      aeval (chartPoint M c (fun i => algebraMap k K (u z (.inr i)) * t)
        (fun j => algebraMap k K (u z (.inl j)) * t)) p = 0 := by
  change minus c p ∈ (P21FrameSamples.lineSamples ders M 0 u).ideal z ↔ _
  rw [P21FrameSamples.mem_lineSamples_iff]
  simp only [eval_minus, P21FrameSamples.linePoint, Pi.zero_apply, map_zero, zero_add, Function.comp_def]

/-- Direct `ProjectedCharge.rank` kernel inclusion for the physical translated cloud. -/
theorem point_hker (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (a : τ → H → k) (b : τ → V → k) (E : Finset τ) : ∀ z ∈ E,
    RingHom.ker (BaseSupport.cloud (fun z : E => P21FrameSamples.visiblePoint M (a z) (b z))) ≤
      ((pointSamples ders M c a b).ideal z).comap (rename (Sum.inl : V → V ⊕ H)) := by
  intro z hz
  exact (P21FrameSamples.point_hker ders M a b E z hz).trans_eq
    (comap_visible ders M c _ (P21FrameSamples.pointSamples ders M a b).fixed z).symm

/-- Exact projected kernel for polynomial parametrizations (no change in the visible product). -/
theorem param_hker {ρ : Type*} (ders : ι → Derivation k K K) (M : V → H → K) (c : H → k)
    (x : τ → V ⊕ H → MvPolynomial ρ k) (E : Finset τ) : ∀ z ∈ E,
    RingHom.ker (P21FrameSamples.visibleProduct (fun z => P21FrameSamples.paramEval M (x z)) (rename (Sum.inl : V → V ⊕ H)) E) ≤
      ((paramSamples ders M c x).ideal z).comap (rename (Sum.inl : V → V ⊕ H)) := by
  intro z hz
  exact (P21FrameSamples.param_hker ders M x E z hz).trans_eq
    (comap_visible ders M c _ (P21FrameSamples.paramSamples ders M x).fixed z).symm

end
end Erdos1083.ShiftedSamples
