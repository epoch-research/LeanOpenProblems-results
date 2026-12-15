import Submission.SheetsAlgebra

/-!
# Continuing simple real sheets

The intermediate value theorem suffices to lift nearby parameters to roots
near a given simple root, simultaneously in all the fiber coordinates. This
works both for perturbing the defining equations and for transporting sign
patterns in the base.
-/

open MvPolynomial Filter Topology

namespace Erdos1083.Sheets

variable {A T F I ι : Type} [TopologicalSpace A]

/-- For finitely many open conditions on a parameter at zero we will choose
one common sufficiently small positive parameter. -/
theorem small_pos {P : ℝ → Prop} (h : ∀ᶠ a in 𝓝 (0 : ℝ), P a) : ∃ a > 0, P a := by
  have h' : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  exact (h'.and (h.filter_mono nhdsWithin_le_nhds)).exists

/-- On any given ball around a simple zero, the function takes both signs:
otherwise the zero would be an extremum. Both signs persist under small
changes of the parameter, so a zero persists too. -/
private theorem near_zero (g : A → ℝ → ℝ)
    (hc : Continuous (fun z : A × ℝ => g z.1 z.2)) {a : A} {b c r : ℝ}
    (hz : g a b = 0) (hd : HasDerivAt (g a) c b) (hne : c ≠ 0) (hr : 0 < r) :
    ∀ᶠ x in 𝓝 a, ∃ u, dist u b < r ∧ g x u = 0 := by
  have neg : ∃ u ∈ Metric.ball b r, g a u < 0 := by
    by_contra! h
    have hm : IsLocalMin (g a) b := by
      filter_upwards [Metric.ball_mem_nhds b hr] with u hu
      rw [hz]
      exact h u hu
    exact hne (hm.hasDerivAt_eq_zero hd)
  have pos : ∃ u ∈ Metric.ball b r, 0 < g a u := by
    by_contra! h
    have hm : IsLocalMax (g a) b := by
      filter_upwards [Metric.ball_mem_nhds b hr] with u hu
      rw [hz]
      exact h u hu
    exact hne (hm.hasDerivAt_eq_zero hd)
  obtain ⟨n, hn, hn'⟩ := neg
  obtain ⟨p, hp, hp'⟩ := pos
  have hneg : ∀ᶠ x in 𝓝 a, g x n < 0 :=
    (hc.comp (Continuous.prodMk_left n)).continuousAt.eventually_lt continuousAt_const hn'
  have hpos : ∀ᶠ x in 𝓝 a, 0 < g x p :=
    continuousAt_const.eventually_lt (hc.comp (Continuous.prodMk_left p)).continuousAt hp'
  filter_upwards [hneg, hpos] with x hx hx'
  have hcx : Continuous (g x) := hc.comp (Continuous.prodMk_right x)
  exact (convex_ball b r).isPreconnected.intermediate_value hn hp hcx.continuousOn ⟨hx.le, hx'.le⟩

/-- Lift into any neighborhood of a simultaneous simple solution. -/
private theorem near [Fintype F] (g : A → F → ℝ → ℝ)
    (hc : ∀ f, Continuous (fun z : A × ℝ => g z.1 f z.2)) {a : A} {y : F → ℝ}
    (hz : ∀ f, g a f (y f) = 0)
    (hd : ∀ f, ∃ c ≠ 0, HasDerivAt (g a f) c (y f)) (V : A × (F → ℝ) → Prop)
    (hV : ∀ᶠ z in 𝓝 (a, y), V z) :
    ∀ᶠ x in 𝓝 a, ∃ u, (∀ f, g x f (u f) = 0) ∧ V (x, u) := by
  obtain ⟨U, hU, W, hW, hsub⟩ := mem_nhds_prod_iff.mp (show {z | V z} ∈ 𝓝 (a, y) from hV)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hW
  have h : ∀ᶠ x in 𝓝 a, ∀ f, ∃ u, dist u (y f) < r ∧ g x f u = 0 := by
    refine eventually_all.mpr fun f => ?_
    obtain ⟨c, hc', hder⟩ := hd f
    exact near_zero (fun x => g x f) (hc f) (hz f) hder hc' hr
  filter_upwards [hU, h] with x hx hx'
  choose u hu hu' using hx'
  exact ⟨u, hu', hsub ⟨hx, hball ((dist_pi_lt_iff hr).mpr hu)⟩⟩

/-- Input to a scalar polynomial with base variables `T` and one fiber variable. -/
def arg (x : T → ℝ) (u : ℝ) : Option T → ℝ := fun i => Option.elim i u x

/-- A point on the given family of sheets. -/
def OnSheet (P : F → MvPolynomial (Option T) ℝ) (x : T → ℝ) (y : F → ℝ) : Prop :=
  ∀ f, eval (arg x (y f)) (P f) = 0

/-- All the chosen scalar roots are simple. -/
def Regular (P : F → MvPolynomial (Option T) ℝ) (x : T → ℝ) (y : F → ℝ) : Prop :=
  ∀ f, eval (arg x (y f)) (pderiv none (P f)) ≠ 0

/-- The two fiber points have the same strict signs. -/
def Agree (p : I → MvPolynomial F ℝ) (w y : F → ℝ) : Prop :=
  ∀ i, 0 < eval w (p i) * eval y (p i)

private theorem agree_near [Fintype I] {p : I → MvPolynomial F ℝ} {w : F → ℝ}
    {y : A → F → ℝ} (hc : Continuous y) {a : A} (h : Agree p w (y a)) :
    ∀ᶠ x in 𝓝 a, Agree p w (y x) := by
  unfold Agree
  exact eventually_all.mpr fun i => continuousAt_const.eventually_lt
    (continuous_const.mul ((p i).continuous_eval.comp hc)).continuousAt (h i)

private theorem cont_arg (P : MvPolynomial (Option T) ℝ)
    {x : A → T → ℝ} {u : A → ℝ} (hx : Continuous x) (hu : Continuous u) :
    Continuous (fun a => eval (arg (x a) (u a)) P) := by
  refine P.continuous_eval.comp (f := fun a => arg (x a) (u a)) (continuous_pi fun i => ?_)
  cases i with
  | none => exact hu
  | some i => exact (continuous_apply i).comp hx

private theorem deriv_arg (P : MvPolynomial (Option T) ℝ) (x : T → ℝ) (b : ℝ) :
    HasDerivAt (fun u => eval (arg x u) P) (eval (arg x b) (pderiv none P)) b := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const b a
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp =>
    have hX : HasDerivAt (fun u => arg x u i) (eval (arg x b) (pderiv none (X i))) b := by
      cases i with
      | none => simpa only [arg, Option.elim_none, pderiv_X_self, map_one] using hasDerivAt_id' b
      | some t =>
        simpa only [arg, Option.elim_some, pderiv_X_of_ne (Option.some_ne_none t), map_zero] using
          hasDerivAt_const b (x t)
    simpa only [pderiv_mul, map_add, map_mul, eval_X] using hp.fun_mul hX

/-- Insert the scalar polynomial in the ambient variables using fiber coordinate `f`. -/
noncomputable def up (f : F) (P : MvPolynomial (Option T) ℝ) : MvPolynomial (T ⊕ F) ℝ :=
  rename (fun i => Option.elim i (Sum.inr f) Sum.inl) P

theorem eval_up (f : F) (P : MvPolynomial (Option T) ℝ) (x : T → ℝ) (y : F → ℝ) :
    eval (Sum.elim x y) (up f P) = eval (arg x (y f)) P := by
  unfold up
  rw [eval_rename]
  congr 2
  funext i
  cases i <;> rfl

theorem degree_up (f : F) (P : MvPolynomial (Option T) ℝ) :
    (up f P).totalDegree ≤ P.totalDegree := totalDegree_rename_le _ _

private noncomputable def pert (d : ℕ) (P : F → MvPolynomial (Option T) ℝ) (a : ℝ) (f : F) :=
  P f - C a * X none ^ d

private theorem eval_pert (d : ℕ) (P : F → MvPolynomial (Option T) ℝ)
    (a : ℝ) (f : F) (x : T → ℝ) (b : ℝ) :
    eval (arg x b) (pert d P a f) = eval (arg x b) (P f) - a * b ^ d := by
  simp only [pert, map_sub, map_mul, map_pow, eval_C, eval_X, arg, Option.elim_none]

variable [Fintype F] [Fintype I]

private theorem near_pert (d : ℕ) (P : F → MvPolynomial (Option T) ℝ)
    (p : I → MvPolynomial F ℝ) (x : T → ℝ) (w : F → ℝ)
    (hw : OnSheet P x w) (hreg : Regular P x w) (hp : ∀ i, eval w (p i) ≠ 0) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ∃ y, OnSheet (pert d P a) x y ∧ Regular (pert d P a) x y ∧
      Agree p w y := by
  refine near (fun a f u => eval (arg x u) (pert d P a f)) ?_ (a := 0) (y := w) ?_ ?_
    (fun z => Regular (pert d P z.1) x z.2 ∧ Agree p w z.2) ?_
  · intro f
    simp only [eval_pert]
    exact (cont_arg _ continuous_const continuous_snd).sub
      (continuous_fst.mul (continuous_snd.pow d))
  · intro f
    simpa only [pert, map_zero, zero_mul, sub_zero] using hw f
  · intro f
    refine ⟨_, ?_, deriv_arg (pert d P 0 f) x (w f)⟩
    simpa only [pert, map_zero, zero_mul, sub_zero] using hreg f
  · apply Eventually.and
    · unfold Regular
      refine eventually_all.mpr fun f => ?_
      have hc : Continuous (fun z : ℝ × (F → ℝ) =>
          eval (arg x (z.2 f)) (pderiv none (pert d P z.1 f))) := by
        simp only [pert, map_sub, pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul, eval_C]
        have hf := (continuous_apply (A := fun _ : F => ℝ) f).comp
          (continuous_snd (X := ℝ))
        exact (cont_arg _ continuous_const hf).sub
          (continuous_fst.mul (cont_arg _ continuous_const hf))
      apply hc.continuousAt.eventually_ne
      simpa only [pert, map_zero, zero_mul, sub_zero] using hreg f
    · exact agree_near continuous_snd (fun i => mul_self_pos.mpr (hp i))

/-- Perturb the equations by one fixed multiple of `u ^ d`. This gives a
power system of lower degree on the right. The base samples stay fixed, and
nearby simple solutions in each fiber retain the prescribed signs. -/
theorem perturb [Fintype ι] {d : ℕ} (P : F → MvPolynomial (Option T) ℝ)
    (hP : ∀ f, (P f).totalDegree < d) (p : I → MvPolynomial F ℝ)
    (x : ι → T → ℝ) (w : ι → F → ℝ) (hw : ∀ a, OnSheet P (x a) (w a))
    (hreg : ∀ a, Regular P (x a) (w a)) (hp : ∀ a i, eval (w a) (p i) ≠ 0) :
    ∃ R : F → MvPolynomial (Option T) ℝ, (∀ f, (R f).totalDegree ≤ d) ∧
    ∃ q : F → MvPolynomial (T ⊕ F) ℝ, (∀ f, (q f).totalDegree < d) ∧
      (∀ z y, Sol d q z y ↔ OnSheet R z y) ∧
      ∀ i, ∃ y, OnSheet R (x i) y ∧ Regular R (x i) y ∧ Agree p (w i) y := by
  have h := eventually_all.mpr fun i => near_pert d P p (x i) (w i) (hw i) (hreg i) (hp i)
  obtain ⟨a, ha, hs⟩ := small_pos h
  refine ⟨pert d P a, fun f => ?_, fun f => C a⁻¹ * up f (P f), fun f => ?_, ?_, hs⟩
  · refine (totalDegree_sub _ _).trans (max_le (hP f).le ((totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add, totalDegree_X_pow]
  · refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
    rw [totalDegree_C, zero_add]
    exact lt_of_le_of_lt (degree_up _ _) (hP f)
  · intro z y
    unfold Sol OnSheet
    refine forall_congr' fun f => ?_
    rw [map_mul, eval_C, eval_up, eval_pert, sub_eq_zero, mul_comm a⁻¹,
      eq_mul_inv_iff_mul_eq₀ ha.ne', mul_comm _ a, eq_comm]

/-- Closedness of a projection when the eliminated variables lie in a compact set. -/
private theorem closed_proj {B : Type} [TopologicalSpace B] {K : Set B} {W : Set (A × B)}
    (hK : IsCompact K) (hW : IsClosed W) : IsClosed {x | ∃ y ∈ K, (x, y) ∈ W} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e : A × K → A × B := fun z => (z.1, z.2.val)
  have he : Continuous e := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h : {x | ∃ y ∈ K, (x, y) ∈ W} = Prod.fst '' (e ⁻¹' W) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨(x, ⟨y, hy⟩), hxy, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      exact ⟨y, y.property, hxy⟩
  rw [h]
  exact isClosedMap_fst_of_compactSpace _ (hW.preimage he)

omit [Fintype F] in
private theorem cont_joint (H : MvPolynomial (T ⊕ F) ℝ) :
    Continuous (fun z : (T → ℝ) × (F → ℝ) => eval (Sum.elim z.1 z.2) H) := by
  refine H.continuous_eval.comp (f := fun z : (T → ℝ) × (F → ℝ) =>
    Sum.elim z.1 z.2) (continuous_pi fun i => ?_)
  cases i with
  | inl t => exact (continuous_apply t).comp continuous_fst
  | inr f => exact (continuous_apply f).comp continuous_snd

/-- A strict sign condition on regular sheets is open in the base. -/
private theorem open_strict (P : F → MvPolynomial (Option T) ℝ) (p : I → MvPolynomial F ℝ)
    (w : F → ℝ) (H : MvPolynomial (T ⊕ F) ℝ) (ε : ℝ)
    (hreg : ∀ x y, ε < eval (Sum.elim x y) H → Regular P x y) :
    IsOpen {x | ∃ y, OnSheet P x y ∧ ε < eval (Sum.elim x y) H ∧ Agree p w y} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨y, hy, he, hp⟩
  let g (t : T → ℝ) (f : F) (u : ℝ) := eval (arg t u) (P f)
  have hc (f : F) : Continuous (fun z : (T → ℝ) × ℝ => g z.1 f z.2) :=
    cont_arg (P f) continuous_fst continuous_snd
  let V (z : (T → ℝ) × (F → ℝ)) := ε < eval (Sum.elim z.1 z.2) H ∧ Agree p w z.2
  have hv : ∀ᶠ z in 𝓝 (x, y), V z := by
    apply Eventually.and
    · exact continuousAt_const.eventually_lt (cont_joint H).continuousAt he
    · exact agree_near continuous_snd hp
  have hd (f : F) : ∃ c ≠ 0, HasDerivAt (g x f) c (y f) :=
    ⟨_, hreg x y he f, deriv_arg (P f) x (y f)⟩
  exact near g hc (a := x) (y := y) hy hd V hv

omit [Fintype F] [Fintype I] in
private theorem closed_weak (P : F → MvPolynomial (Option T) ℝ) (p : I → MvPolynomial F ℝ)
    (w : F → ℝ) (H : MvPolynomial (T ⊕ F) ℝ) (ε : ℝ) :
    IsClosed {z : (T → ℝ) × (F → ℝ) | OnSheet P z.1 z.2 ∧ ε ≤ eval (Sum.elim z.1 z.2) H ∧
      ∀ i, 0 ≤ eval w (p i) * eval z.2 (p i)} := by
  simp only [OnSheet, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun f => isClosed_eq ?_ continuous_const).inter
    ((isClosed_le continuous_const (cont_joint H)).inter (isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_const.mul ((p i).continuous_eval.comp continuous_snd))))
  exact cont_arg _ continuous_fst ((continuous_apply f).comp continuous_snd)

/-- Transport a strict sign condition over a connected set of parameters on
which `H` avoids the level `ε` on the sheets. Above this level we require
regularity, nonvanishing and compact containment. Thus the projected strict
condition is open, and taking its closure gives no new points in the set. -/
theorem transport (P : F → MvPolynomial (Option T) ℝ) (p : I → MvPolynomial F ℝ)
    (w : F → ℝ) (hw : ∀ i, eval w (p i) ≠ 0) (H : MvPolynomial (T ⊕ F) ℝ) (ε : ℝ)
    {K : Set (F → ℝ)} (hK : IsCompact K)
    (hgood : ∀ x y, ε < eval (Sum.elim x y) H →
      Regular P x y ∧ (∀ i, eval y (p i) ≠ 0) ∧ y ∈ K)
    {U : Set (T → ℝ)} (hU : IsPreconnected U)
    (havoid : ∀ x ∈ U, ∀ y, OnSheet P x y → eval (Sum.elim x y) H ≠ ε)
    {x₀ : T → ℝ} (hx₀ : x₀ ∈ U)
    (h₀ : ∃ y, OnSheet P x₀ y ∧ ε < eval (Sum.elim x₀ y) H ∧ Agree p w y)
    {x : T → ℝ} (hx : x ∈ U) :
    ∃ y, OnSheet P x y ∧ ε < eval (Sum.elim x y) H ∧ Agree p w y := by
  let V := {x | ∃ y, OnSheet P x y ∧ ε < eval (Sum.elim x y) H ∧ Agree p w y}
  let W := {z : (T → ℝ) × (F → ℝ) | OnSheet P z.1 z.2 ∧ ε ≤ eval (Sum.elim z.1 z.2) H ∧
    ∀ i, 0 ≤ eval w (p i) * eval z.2 (p i)}
  have hV : IsOpen V := open_strict P p w H ε (fun x y h => (hgood x y h).1)
  have hW : IsClosed W := closed_weak P p w H ε
  have hcl : closure V ⊆ {x | ∃ y ∈ K, (x, y) ∈ W} := by
    refine closure_minimal ?_ (closed_proj hK hW)
    rintro z ⟨y, hy, he, hp⟩
    exact ⟨y, (hgood z y he).2.2, hy, he.le, fun i => (hp i).le⟩
  refine hU.subset_of_closure_inter_subset hV ⟨x₀, hx₀, h₀⟩ ?_ hx
  rintro z ⟨hz, hz'⟩
  obtain ⟨y, _, hy, he, hp⟩ := hcl hz
  have he' := lt_of_le_of_ne he (havoid z hz' y hy).symm
  have hn := (hgood z y he').2.1
  exact ⟨y, hy, he', fun i => lt_of_le_of_ne (hp i) (mul_ne_zero (hw i) (hn i)).symm⟩

end Erdos1083.Sheets
