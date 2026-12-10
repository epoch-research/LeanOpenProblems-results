import Submission.OrdinarySuspend24
import Submission.CrossUI24

/-! On the physical model, the closed `A,B` strip rosters of the cut are masked on the
ORIGINAL names, not quotient-vector values. Actual joint occurrence anywhere suffices to make
both rates positive; no event at the origin, same-slope pair moments, or evaluation on a null
phase is needed. -/
noncomputable section
namespace E101MaskedCut24
open E101Ord24 Erdos101.Ordinary29 E101CrossUI24
open E101Susp24 (phase Phase point)
open Set Filter MeasureTheory Function Classical
open scoped Topology ENNReal E101Ord24
variable {X : Type*} [MeasurableSpace X]

/-- A potentially moving mask applied to the physical list of true names. -/
def ids (D : Layout X) (P : X → ℕ → Prop) (R : ℝ) (x : X) : Finset ℕ := (D.slab x R).filter (P x)

lemma mem_ids {D : Layout X} {P : X → ℕ → Prop} {R : ℝ} {x : X} {i : ℕ} :
    i ∈ ids D P R x ↔ i ∈ D.line x ∧ |D.b x i| ≤ R ∧ P x i := by simp [ids,and_assoc]

lemma ids_meas (D : Layout X) {P : X → ℕ → Prop} (hP : ∀ i,MeasurableSet {x|P x i}) (R : ℝ) : Measurable (ids D P R) := by
  apply measurable_finset_iff.mpr; intro i; apply measurableSet_setOfPred.mp
  simp only [ids,Finset.mem_filter]; exact ((D.measurable_slab R) (measurableSet_mem_finset i)).inter (hP i)

def cnt (D : Layout X) (P : X → ℕ → Prop) (n : ℕ) (x : X) := (ids D P n x).card
lemma cnt_meas (D : Layout X) {P : X → ℕ → Prop} (hP : ∀ i,MeasurableSet {x|P x i}) (n : ℕ) : Measurable (cnt D P n) :=
  (measurable_of_countable _).comp (ids_meas D hP n)

variable [AddAction Site X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] (O : OrdinaryModel lattice μ)
abbrev up (A : X → ℕ → Prop) : Phase × X → ℕ → Prop := fun z => A z.2

def width := ⌈O.M+1⌉₊
lemma wid (n : ℕ) : (n:ℝ) + (O.M+1) ≤ ↑(n+width O) := by push_cast; exact add_le_add le_rfl (Nat.le_ceil (O.M+1))

lemma cnt_le (A : X → ℕ → Prop) (n : ℕ) (z : Phase × X) :
    cnt O.layout A n z.2 ≤ cnt (layout O) (up A) (n+width O) z :=
  Finset.card_le_card <| Finset.monotone_filter_left _ <| (lo_slab O n z).trans <| mono_slab _ _ (wid O n)

lemma le_cnt (A : X → ℕ → Prop) (n : ℕ) (z : Phase × X) :
    cnt (layout O) (up A) n z ≤ cnt O.layout A (n+width O) z.2 :=
  Finset.card_le_card <| Finset.monotone_filter_left _ <| (hi_slab O n z).trans <| mono_slab _ _ (wid O n)

omit [AddAction Site X] [StandardBorelSpace X] in
lemma both_counts {D : Layout X} {A B : X → ℕ → Prop} {x : X}
    (h : (∃ i ∈ D.line x, A x i) ∧ ∃ i ∈ D.line x, B x i) :
    ∃ n > 0, 0 < cnt D A n x ∧ 0 < cnt D B n x := by
  obtain ⟨⟨i,hi,hA⟩,⟨j,hj,hB⟩⟩ := h
  let n := ⌈max |D.b x i| |D.b x j|⌉₊ + 1
  have hL : max |D.b x i| |D.b x j| ≤ (n:ℝ) := by exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  exact ⟨n,by dsimp [n]; omega,Finset.card_pos.mpr ⟨i,mem_ids.mpr ⟨hi,(le_max_left ..).trans hL,hA⟩⟩,
    Finset.card_pos.mpr ⟨j,mem_ids.mpr ⟨hj,(le_max_right ..).trans hL,hB⟩⟩⟩

/-- The same filtration works without positing positive deterministic spectral constants:
a raw frequently-nonempty A AND B forces them (even when the masks are latent marks). -/
theorem positive_profiles {A B : X → ℕ → Prop} {a b : ℝ}
    (P : Profiles (phase.prod μ) (cnt (layout O) (up A)) (cnt (layout O) (up B)) a b)
    (hc : ∃ᵐ x ∂μ, (∃ i ∈ O.layout.line x, A x i) ∧ ∃ i ∈ O.layout.line x, B x i) : 0<a ∧ 0<b := by
  by_contra h
  have hz : a*b=0 := by
    by_cases ha : a=0
    · simp [ha]
    · have hb := not_lt.mp (fun hb => h ⟨lt_of_le_of_ne P.ha (Ne.symm ha),hb⟩)
      rw [le_antisymm hb P.hb,mul_zero]
  let U := cnt (layout O) (up A); let V := cnt (layout O) (up B)
  have hzero (n : ℕ) : ∀ᵐ z ∂(phase.prod μ), 0<n → ¬ (0<U n z ∧ 0<V n z) := by
    by_cases hn : 0<n
    · have he := P.mixed n hn
      rw [hz,zero_mul,ENNReal.ofReal_zero] at he
      have hmeas : Measurable (fun z => (U n z:ℝ≥0∞)*(V n z:ℝ≥0∞)) :=
        ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (P.hmA n)).mul ((measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (P.hmB n))
      filter_upwards [(lintegral_eq_zero_iff hmeas).mp he] with z hh _ hp
      change (U n z:ℝ≥0∞)*(V n z:ℝ≥0∞) = 0 at hh
      rcases mul_eq_zero.mp hh with hh|hh
      · exact hp.1.ne' (Nat.cast_eq_zero.mp hh)
      · exact hp.2.ne' (Nat.cast_eq_zero.mp hh)
    · exact ae_of_all _ fun _ hn' => (hn hn').elim
  obtain ⟨p,hp⟩ := (Measure.ae_ae_of_ae_prod (ae_all_iff.mpr hzero)).exists
  obtain ⟨x,hx,hp⟩ := (hc.and_eventually hp).exists
  obtain ⟨n,hn,l,r⟩ := both_counts hx
  apply hp (n+width O) (by omega)
  exact ⟨l.trans_le (cnt_le O A n (p,x)),r.trans_le (cnt_le O B n (p,x))⟩

theorem cut_inputs {A B : X → ℕ → Prop} {a b : ℝ} (hA : ∀ i,MeasurableSet {x|A x i}) (hB : ∀ i,MeasurableSet {x|B x i})
    (P : Profiles (phase.prod μ) (cnt (layout O) (up A)) (cnt (layout O) (up B)) a b)
    (hc : ∃ᵐ x ∂μ, (∃ i ∈ O.layout.line x, A x i) ∧ ∃ i ∈ O.layout.line x, B x i) :
    ∃ (c Λ : ℝ), 0 < c ∧ 0 < Λ ∧ Tendsto (fun n => μ.real {x | ¬ Good (cnt O.layout A) (cnt O.layout B) c Λ n x}) atTop (𝓝 0) ∧
    ∀ E : ℕ → Set X, (∀ n, MeasurableSet (E n)) → Tendsto (fun n => μ.real (E n)) atTop (𝓝 0) →
      Tendsto (fun n => ∫⁻ x in E n, 1+ENNReal.ofReal (normProduct (cnt O.layout A) (cnt O.layout B) (2*n+2) x) ∂μ) atTop (𝓝 0) := by
  obtain ⟨ha,hb⟩ := positive_profiles O P hc
  exact cross_cut_inputs (measurePreserving_snd (μ := phase)) P ha hb (cnt_le O A) (cnt_le O B) (le_cnt O A) (le_cnt O B) (cnt_meas _ hA) (cnt_meas _ hB)


section Select
variable {P Q : X → ℕ → Prop}

/-- Masks do not need to be strictly preserved on null sites. No such null set is evaluated
at an uncountable collection of real times downstairs. -/
def Cov {G : Type*} [AddGroup G] [MeasurableSpace G] {Y : Type*} [MeasurableSpace Y]
    [StandardBorelSpace Y] [AddAction G Y] {v : G →+ Plane} {ν : Measure Y} [IsProbabilityMeasure ν]
    (D : OrdinaryModel v ν) (A : Y → ℕ → Prop) :=
  ∀ g, ∀ᵐ y ∂ν, ∀ i ∈ D.layout.line y, A (g +ᵥ y) (D.lineMove.perm g y i) ↔ A y i

lemma cov_up (h : Cov O P) : Cov (model O) (up P) := by
  intro t
  filter_upwards [(measurePreserving_snd (μ := phase)).quasiMeasurePreserving.ae (ae_all_iff.mpr h)] with z hz
  exact hz (E101Susp24.jump t z.1)

def lowerMask (P : X → ℕ → Prop) (q : ℚ) (x : X) (i : ℕ) := P x i ∧ O.layout.m x i ≤ q
def upperMask (P : X → ℕ → Prop) (q : ℚ) (x : X) (i : ℕ) := P x i ∧ (q:ℝ) ≤ O.layout.m x i

lemma lower_meas (h : ∀ i,MeasurableSet {x | P x i}) (q : ℚ) (i : ℕ) : MeasurableSet {x | lowerMask O P q x i} :=
  (h i).inter (measurableSet_le (O.layout.hm i) measurable_const)
lemma upper_meas (h : ∀ i,MeasurableSet {x | P x i}) (q : ℚ) (i : ℕ) : MeasurableSet {x | upperMask O P q x i} :=
  (h i).inter (measurableSet_le measurable_const (O.layout.hm i))

lemma cov_lower (h : Cov O P) (q : ℚ) : Cov O (lowerMask O P q) := by
  intro g; filter_upwards [h g] with x hx i hi
  simp only [lowerMask,hx i hi,O.m_cov _ _ _ hi]
lemma cov_upper (h : Cov O P) (q : ℚ) : Cov O (upperMask O P q) := by
  intro g; filter_upwards [h g] with x hx i hi
  simp only [upperMask,hx i hi,O.m_cov _ _ _ hi]

def Cooccur (A B : X → ℕ → Prop) (x : X) :=
  (∃ i ∈ O.layout.line x, A x i) ∧ ∃ i ∈ O.layout.line x, B x i

/-- Avoid any sample-to-sample overlap of the spectra. A pair occurring in a sample with
strict slope inequality is covered by a pair of closed half-bins with a fixed positive gap. -/
theorem exists_bins (h : ∃ᵐ x ∂μ, ∃ i ∈ O.layout.line x, P x i ∧ ∃ j ∈ O.layout.line x, Q x j ∧ O.layout.m x i < O.layout.m x j) :
    ∃ q r : ℚ, q<r ∧ ∃ᵐ x ∂μ, Cooccur O (lowerMask O P q) (upperMask O Q r) x := by
  by_contra hn
  push Not at hn
  have hfail (q r : ℚ) : ∀ᵐ x ∂μ, q<r → ¬ Cooccur O (lowerMask O P q) (upperMask O Q r) x := by
    by_cases hq : q<r
    · filter_upwards [(hn q r hq)] with x hx; exact fun _ => hx
    · exact ae_of_all _ fun _ h => (hq h).elim
  obtain ⟨x,⟨i,hi,hi',j,hj,hj',hij⟩,hx⟩ := (h.and_eventually (ae_all_iff.mpr fun q => ae_all_iff.mpr (hfail q))).exists
  obtain ⟨q,hiq,hqj⟩ := exists_rat_btwn hij
  obtain ⟨r,hqr,hrj⟩ := exists_rat_btwn hqj
  exact hx q r (by exact_mod_cast hqr) ⟨⟨i,hi,hi',hiq.le⟩,⟨j,hj,hj',hrj.le⟩⟩

end Select
#print axioms exists_bins
#print axioms cut_inputs
end E101MaskedCut24
