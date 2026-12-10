import Submission.Prepared21
import Submission.Angles7
import Submission.Drift7

/-! # Transverse retained clocks for the actual stationary pointer

At a good realization, name each row by the lattice site of a representative.
This gives the *same* ambient ID type in every sample, without endowing the
orbit labels with a Borel structure. Finite tests for the two-row counting
lemma are measurable because on a measurable conull subset they agree exactly
with tests of the measured pointer at one reroot. Outside that conull subset
use an empty diagram. -/
namespace Erdos101.Cut7
open MeasureTheory MeasurableSpace Filter Seed.Ordinal Drift7
open scoped Classical ENNReal
noncomputable section
universe u v w
variable {Ω : Type w} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (P : Pointer Ω (Fin 4) μ)

def vec (c : ℂ) : Vec := (c.re,c.im)

def vel (i : Fin 4) (x : Ω) := vec (P.chain.velocity i x)

def step (i : Fin 4) (x : Ω) (z : Pt) (n : ℕ) : Pt := z+P.chain.path i (n:ℤ) (P.shift z x)

def passes (i j : Fin 4) (K t r : ℕ) (y : Ω) : Prop :=
  (y ∈ P.hot ∧ vel P i y ≠ (0,0) ∧ Parallel (vel P i y) (vel P j y)) ∧
  Capped K (vel P i y) ∧ Capped K (vel P j y) ∧
    ∀ k < t, Close 0 (P.chain.path i k y) (vel P i y) k r ∧ Close 0 (P.chain.path j k y) (vel P j y) k r

lemma measurable_passes (i j : Fin 4) (K t r : ℕ) : MeasurableSet {x | passes P i j K t r x} := by
  have hv (i : Fin 4) : Measurable (P.chain.velocity i) := (P.chain.probe MeasurableSet.univ).drift_meas i
  have hp (i : Fin 4) (t : ℤ) : Measurable (P.chain.path i t) :=
    signed_meas (P.chain.mp i).measurable (P.chain.mp_neg i).measurable (P.chain.measurable_delta i) t
  have hm := P.hot_meas
  have hre (i : Fin 4) : Measurable (fun x => (P.chain.velocity i x).re) := Complex.measurable_re.comp (hv i)
  have him (i : Fin 4) : Measurable (fun x => (P.chain.velocity i x).im) := Complex.measurable_im.comp (hv i)
  apply Measurable.setOf
  unfold passes Capped vel Parallel Close vec
  simp only [Prod.mk_zero_zero, Prod.fst_zero, Prod.snd_zero, Int.cast_zero,sub_zero]
  fun_prop

lemma translate_close (z p : Pt) (v : Vec) (k : ℕ) (r : ℝ) :
    Close z (z+p) v k r ↔ Close 0 p v k r := by
  simp [Close, Int.cast_add]

variable {P} {x : Ω} {E : Type u} {Row : Fin 4 → Type v} (O : OrbitBase P x E Row)

/-- A real row's name is itself a rank vector. Off the occupied set neither
its name nor its velocity is used. -/
def rowId (i : Fin 4) (z : Pt) : Pt :=
  if h : z ∈ Set.range O.site then O.site ((Pointer.orbitFrame O).base ⟨i,O.row i h.choose⟩) else 0

lemma rowId_site (i : Fin 4) (e : E) :
    rowId O i (O.site e) = O.site ((Pointer.orbitFrame O).base ⟨i,O.row i e⟩) := by
  let h : O.site e ∈ Set.range O.site := ⟨e,rfl⟩
  have he : h.choose = e := O.inj h.choose_spec
  simp only [rowId,dif_pos h,he]

lemma step_site (i : Fin 4) (e : E) (k : ℕ) :
    step P i x (O.site e) k = O.site ((Pointer.orbitFrame O).track i e k) := by
  let M := Pointer.orbitFrame O
  change M.site e + P.chain.path i k (M.root e) = M.site (M.track i e _)
  rw [M.coord_track]; abel

lemma row_stable (i : Fin 4) (e : E) (k : ℕ) :
    rowId O i (step P i x (O.site e) k) = rowId O i (O.site e) := by
  let M := Pointer.orbitFrame O
  have hr : O.row i e = O.row i (M.track i e k) := (M.same_track ..).2 ⟨_, rfl⟩
  rw [step_site,rowId_site,rowId_site,←hr]

lemma step_inj (i : Fin 4) (e : E) : Function.Injective (step P i x (O.site e)) := by
  intro a b h
  rw [step_site,step_site] at h
  exact_mod_cast ((Pointer.orbitFrame O).mono_stamp i e).injective (congrArg (stamp i) h)

lemma read_velocity (i : Fin 4) (e : E) :
    vel P i (P.shift (rowId O i (O.site e)) x) = vel P i (P.shift (O.site e) x) := by
  rw [rowId_site]; apply congrArg vec
  let M := Pointer.orbitFrame O
  exact M.unary P.chain.velocity P.chain.velocity_shift i _ e (M.base_row ⟨i,O.row i e⟩)

/-- Honest two-role chart at this world, with a fixed ID type across all
realizations. No assertion that this chart map is measurable or equivariant. -/
def pairWeb (i j : Fin 4) (hij : i≠j) : Drift7.Web Pt Pt where
  hot := {z | P.shift z x ∈ P.hot}
  i := rowId O i
  j := rowId O j
  pair := by
    intro z hz u hu h
    obtain ⟨e,rfl⟩ := O.covers z hz; obtain ⟨f,rfl⟩ := O.covers u hu
    have aux (i : Fin 4) (h : rowId O i (O.site e) = rowId O i (O.site f)) : O.row i e = O.row i f := by
      let M := Pointer.orbitFrame O
      simp only [rowId_site] at h
      exact (M.base_row ⟨i,O.row i e⟩).symm.trans ((congrArg (M.row i) (O.inj h)).trans (M.base_row ⟨i,O.row i f⟩))
    exact congrArg O.site (O.cross hij (Prod.ext (aux i (congrArg Prod.fst h)) (aux j (congrArg Prod.snd h))))
  A := step P i x
  B := step P j x
  arow z hz := by obtain ⟨e,rfl⟩ := O.covers z hz; exact row_stable O i e
  brow z hz := by obtain ⟨e,rfl⟩ := O.covers z hz; exact row_stable O j e
  ainj z hz := by obtain ⟨e,rfl⟩ := O.covers z hz; exact step_inj O i e
  binj z hz := by obtain ⟨e,rfl⟩ := O.covers z hz; exact step_inj O j e
  v z := vel P i (P.shift z x)
  w z := vel P j (P.shift z x)

lemma test_iff (i j : Fin 4) (hij : i ≠ j) (K t r : ℕ) (z : Pt) :
    (pairWeb O i j hij).Test K t r z ↔ passes P i j K t r (P.shift z x) := by
  by_cases hz : P.shift z x ∈ P.hot
  · obtain ⟨e,rfl⟩ := O.covers z hz
    simp only [Drift7.Web.Test, Drift7.Web.Para, passes, pairWeb, Set.mem_ofPred, read_velocity, step, translate_close]
  · simp [Drift7.Web.Test,Drift7.Web.Para,pairWeb,passes,hz]

lemma para_iff (i j : Fin 4) (hij : i ≠ j) (z : Pt) :
    (pairWeb O i j hij).Para z ↔
      P.shift z x ∈ P.hot ∧ vel P i (P.shift z x) ≠ (0,0) ∧ Parallel (vel P i (P.shift z x)) (vel P j (P.shift z x)) := by
  by_cases hz : P.shift z x ∈ P.hot
  · obtain ⟨e,rfl⟩ := O.covers z hz
    simp only [Drift7.Web.Para,pairWeb,Set.mem_ofPred,read_velocity]
  · simp [Drift7.Web.Para,pairWeb,hz]

lemma drift_of_sublinear (a : ℤ → Pt) (v : ℂ)
    (h : ClockChange.Sublinear (fun n => ‖lattice (a n) - (n : ℂ)*v‖)) :
    HasDrift 0 (fun n : ℕ => a n) (vec v) := by
  intro ε hε
  obtain ⟨B,hB⟩ := h (ε/2) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*B/ε)] with n hn
  have hc := hB (n:ℤ)
  have h₁ := Complex.abs_re_le_norm (lattice (a (n:ℤ)) - (n:ℂ)*v)
  have h₂ := Complex.abs_im_le_norm (lattice (a (n:ℤ)) - (n:ℂ)*v)
  simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at hc
  have ht : ‖lattice (a (n:ℤ)) - (n:ℂ)*v‖ ≤ ε*n := by linarith only [hc,(div_le_iff₀ hε).mp hn]
  simpa [Close,vec,lattice,Complex.mul_re,Complex.mul_im] using And.intro (h₁.trans ht) (h₂.trans ht)

lemma nonzero_site (i : Fin 4) (e : E)
    (h : ClockChange.Sublinear (fun n => ‖lattice (P.chain.path i n (P.shift (O.site e) x)) - (n:ℂ)*P.chain.velocity i (P.shift (O.site e) x)‖)) :
    vel P i (P.shift (O.site e) x) ≠ (0,0) := by
  let M := Pointer.orbitFrame O
  intro he
  have hz : P.chain.velocity i (M.root e) = 0 := Complex.ext (congrArg Prod.fst he) (congrArg Prod.snd he)
  obtain ⟨B,hB⟩ := h (1/2) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*B)
  have ha := hB (n:ℤ)
  change ‖lattice (P.chain.path i (n:ℤ) (M.root e)) - _ * P.chain.velocity i (M.root e)‖ ≤ _ at ha
  rw [hz,mul_zero,sub_zero] at ha
  have hs := M.site_spread i e (n:ℤ)
  rw [←lattice_sub,←M.coord_track] at hs
  simp only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at ha hs
  linarith

/-- Certificates use no *measurable* labels or world-dependent types.  They
compare only the finite test, the root event, and the root rays. -/
structure Cert (P : Pointer Ω (Fin 4) μ) (i j : Fin 4) (x : Ω) (W : Drift7.Web Pt Pt) : Prop where
  test (K t r : ℕ) (z : Pt) : W.Test K t r z ↔ passes P i j K t r (P.shift z x)
  para : W.Para 0 ↔ x ∈ P.hot ∧ vel P i x ≠ (0,0) ∧ Parallel (vel P i x) (vel P j x)
  at_root : x ∈ P.hot → W.v (W.i 0) = vel P i x ∧ W.w (W.j 0) = vel P j x ∧
      W.A 0 = (fun k : ℕ => P.chain.path i k x) ∧ W.B 0 = (fun k : ℕ => P.chain.path j k x)

lemma pair_cert (i j : Fin 4) (hij : i ≠ j) : Cert P i j x (pairWeb O i j hij) := by
  refine ⟨test_iff O i j hij, by simpa only [P.zero] using para_iff O i j hij (0:Pt), ?_⟩
  intro h
  obtain ⟨e,he⟩ := O.covers 0 (by simpa only [P.zero] using h)
  refine ⟨?_,?_,?_,?_⟩
  · change vel P i (P.shift (rowId O i 0) x) = _; simpa only [he,P.zero] using read_velocity O i e
  · change vel P j (P.shift (rowId O j 0) x) = _; simpa only [he,P.zero] using read_velocity O j e
  · ext k : 1; simp [pairWeb,step,P.zero]
  · ext k : 1; simp [pairWeb,step,P.zero]

/-- A cold totalization for the exceptional measurable null set. -/
private def emptyWeb : Drift7.Web Pt Pt where
  hot := ∅
  i := id
  j := id
  pair := Set.injOn_empty _
  A := fun _ _ => 0
  B := fun _ _ => 0
  arow := fun _ h => False.elim h
  brow := fun _ h => False.elim h
  ainj := fun _ h => False.elim h
  binj := fun _ h => False.elim h
  v := fun _ => 0
  w := fun _ => 0

/-- Existence of an honest coherent clock atlas at one realization. Its site
and row-ID types may both vary with the world. -/
def AtlasAt (P : Pointer Ω (Fin 4) μ) (x : Ω) : Prop :=
  ∃ (E : Type u) (Row : Fin 4 → Type v), Nonempty (OrbitBase P x E Row)

variable (P)

/-- The pairwise stationary nonparallelity conclusion in terms of the original
complex velocities, rather than those of an auxiliary diagram. -/
theorem pair_transverse (hA : ∀ᵐ x ∂μ, AtlasAt.{u,v,w} P x) (i j : Fin 4) (hij : i ≠ j) :
    ∀ᵐ x ∂μ, x ∈ P.hot → wedge (P.chain.velocity i x) (P.chain.velocity j x) ≠ 0 := by
  classical
  let C (x : Ω) := ∃ W, Cert P i j x W
  have hc : ∀ᵐ x ∂μ, C x := hA.mono (fun x ⟨E,Row,⟨O⟩⟩ => ⟨_, pair_cert O i j hij⟩)
  obtain ⟨D,hd,hDm,hD0⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  have hC (x : Ω) (hx : x ∉ D) : C x := by_contra (fun h => hx (hd h))
  let W (x : Ω) := if h : x ∈ D then emptyWeb else (hC x h).choose
  have good (x : Ω) (hx : x ∉ D) : Cert P i j x (W x) := by
    simpa only [W,dif_neg hx] using (hC x hx).choose_spec
  have repr (K t r : ℕ) (z : Pt) : {x | (W x).Test K t r z} =
      (P.shift z ⁻¹' {y | passes P i j K t r y}) \ D := by
    ext x
    by_cases hd : x ∈ D
    · simp [W,hd,Drift7.Web.Test,Drift7.Web.Para,emptyWeb]
    · simpa only [Set.mem_ofPred,Set.mem_sdiff,Set.mem_preimage,hd,not_false_eq_true,and_true] using (good x hd).test K t r z
  have stat (K t r : ℕ) (z : Pt) : μ {x | (W x).Test K t r z} = μ {x | passes P i j K t r x} := by
    rw [repr,measure_sdiff_null hD0]; exact (P.station z).measure_preimage (measurable_passes P i j K t r).nullMeasurableSet
  have outside : ∀ᵐ x ∂μ, x ∉ D := by simpa [ae_iff] using hD0
  have hnull := Drift7.no_parallel μ W (fun K t r z => by
    rw [repr]; exact ((P.station z).measurable (measurable_passes P i j K t r)).diff hDm)
      (fun K t r z => (stat K t r z).trans (stat K t r (0,0)).symm) (by
        filter_upwards [outside,P.chain.ae_disp i,P.chain.ae_disp j] with x hx hi hj
        change (W x).Para 0 → HasDrift 0 ((W x).A 0) ((W x).v ((W x).i 0)) ∧ HasDrift 0 ((W x).B 0) ((W x).w ((W x).j 0))
        intro h
        obtain ⟨h₁,h₂,h₃,h₄⟩ := (good x hx).at_root ((good x hx).para.mp h).1
        rw [h₁,h₂,h₃,h₄]; exact ⟨drift_of_sublinear (fun t => P.chain.path i t x) (P.chain.velocity i x) hi,drift_of_sublinear (fun t => P.chain.path j t x) (P.chain.velocity j x) hj⟩)
  have avoid : ∀ᵐ x ∂μ, ¬(W x).Para 0 := by simpa [ae_iff,Prod.mk_zero_zero] using hnull
  filter_upwards [outside,avoid,hA,P.chain.ae_disp i] with x hx ha ⟨E,Row,⟨O⟩⟩ hi hhot he
  obtain ⟨e,he0⟩ := O.covers 0 (by simpa only [P.zero] using hhot)
  have hI := nonzero_site O i e (by simpa only [he0,P.zero] using hi)
  rw [he0,P.zero] at hI
  exact ha ((good x hx).para.mpr ⟨hhot,hI,sub_eq_zero.mp he⟩)

/-- All six pairs simultaneously, on the same family of hot worlds. -/
theorem transverse (hA : ∀ᵐ x ∂μ, AtlasAt.{u,v,w} P x) :
    ∀ᵐ x ∂μ, x ∈ P.hot → ∀ i j, i ≠ j → wedge (P.chain.velocity i x) (P.chain.velocity j x) ≠ 0 := by
  have aux (i j : Fin 4) : ∀ᵐ x ∂μ, x ∈ P.hot → i ≠ j → wedge (P.chain.velocity i x) (P.chain.velocity j x) ≠ 0 := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ hn => (hn h).elim
    · exact (pair_transverse P hA i j h).mono fun _ hh hh' _ => hh hh'
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (aux i)] with x hx hh i j h
  exact hx i j hh h

/-- Full pointer-cut endpoint.  Input `hA` only asserts honest *one-step*
coherence of the measured pointer, on almost every realization.  In particular
no lower probability for a separation or conditional-rate event is an input. -/
theorem exists_cut (hh : 0 < μ P.hot) (hA : ∀ᵐ x ∂μ, AtlasAt.{u,v,w} P x) :
    ∃ K : Set Ω, K ⊆ P.hot ∧ 0 < μ K ∧ Nonempty (P.Cut K) := by
  obtain ⟨K,θ,U,ρ,hK,hsub,hpos,hθ,hU,hρ,h₁,hb,ha⟩ := Angles7.exists_cut μ
    (fun i => invariants (P.chain.T i)) (fun i => invariants_le _) P.hot P.hot_meas hh
    P.chain.velocity (fun i => (P.chain.probe MeasurableSet.univ).drift_meas i) (transverse P hA)
  refine ⟨K,hsub,hpos,⟨⟨hK,θ,U,ρ,hθ,hU,hρ,h₁,?_,ha⟩⟩⟩
  simpa only [P.chain.rate_eq] using hb

end
end Erdos101.Cut7

#print axioms Erdos101.Cut7.transverse
#print axioms Erdos101.Cut7.exists_cut
