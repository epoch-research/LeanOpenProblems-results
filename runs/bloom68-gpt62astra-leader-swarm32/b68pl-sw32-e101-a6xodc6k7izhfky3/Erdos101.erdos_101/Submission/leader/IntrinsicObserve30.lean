import Submission.AdelicSelector30
import Submission.AdicIntensity1

/-! IntrinsicObserve30 -/

namespace Erdos101.IntrinsicObserve30
open Matrix Filter MeasureTheory Submodule AdelicSelector30 RerootGap30
open AdicWindows1 AdicIntensity1 MixedScene1
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

section Gain
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

def Rel (x y z : W) (u : Kˣ) : Prop := ∃ b : K,x = (u : K) • y + b • z

def gain (x y z : W) : Kˣ := if h : ∃ u : Kˣ, Rel x y z u then h.choose else 1

lemma gain_spec {x y z : W} (h : ∃ u : Kˣ,Rel x y z u) : Rel x y z (gain (K := K) x y z) := by
  rw [gain,dif_pos h]; exact h.choose_spec

lemma gain_unique {x y z : W} (h : ∃! u : Kˣ,Rel x y z u) {u : Kˣ} (hu : Rel x y z u) :
    gain x y z = u := h.unique (gain_spec h.exists) hu

lemma coeff_unique {x y z : W} (hl : LinearIndependent K ![y,z]) {u v : Kˣ} (hu : Rel x y z u) (hv : Rel x y z v) : u = v := by
  obtain ⟨a,ha⟩ := hu; obtain ⟨b,hb⟩ := hv
  apply Units.ext; apply sub_eq_zero.mp
  apply (hl.eq_zero_of_pair (t := a-b) ?_).1
  rw [sub_smul,sub_smul,← add_sub_add_comm, ← ha, ← hb, sub_self]

variable {A E : Type*}

lemma web_unique (B : Web K W A E) (e : E) (i : Fin 4) (hi : i ≠ 1) (hz : i ≠ 0) :
    ∃! g : Kˣ, Rel (B.q (B.row 0 e)) (B.q (B.row 1 e)) (B.q (B.row i e)) g := by
  obtain ⟨s,t,hst⟩ := mem_span_pair.mp (B.line e 1 i hi.symm 0)
  have hs : s ≠ 0 := by
    intro H; rw [H,zero_smul,zero_add] at hst
    exact hz ((B.sep e) (B.apart _ _ t hst.symm)).symm
  have hl : LinearIndependent K ![B.q (B.row 1 e),B.q (B.row i e)] :=
    (LinearIndependent.pair_iff' (B.nz _)).2 (fun b he => hi ((B.sep e) (B.apart _ _ b he.symm)))
  have hp : Rel (B.q (B.row 0 e)) (B.q (B.row 1 e)) (B.q (B.row i e)) (Units.mk0 s hs) := ⟨t,hst.symm⟩
  exact ⟨_,hp,fun a ha => coeff_unique hl ha hp⟩

def ofWeb (B : Web K W A E) : Source K W A E where
  toWeb := B
  g₂ e := gain (B.q (B.row 0 e)) (B.q (B.row 1 e)) (B.q (B.row 2 e))
  g₃ e := gain (B.q (B.row 0 e)) (B.q (B.row 1 e)) (B.q (B.row 3 e))
  rel₂ e := gain_spec (web_unique B e 2 (by decide) (by decide)).exists
  rel₃ e := gain_spec (web_unique B e 3 (by decide) (by decide)).exists

end Gain

section Transports
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

lemma rel_map (B : Frame I K) (s t u a : Kˣ) (x y z : I → K) (h : Rel x y z a) :
    Rel ((s:K) • (B.val *ᵥ x)) ((t:K) • (B.val *ᵥ y)) ((u:K) • (B.val *ᵥ z)) (a*s/t) := by
  obtain ⟨b,rfl⟩ := h; refine ⟨b*s/u,?_⟩
  simp only [mulVec_add,mulVec_smul,smul_add,smul_smul, Units.val_div_eq_div_val, Units.val_mul,
    div_mul_cancel₀ _ t.ne_zero,div_mul_cancel₀ _ u.ne_zero, mul_comm (s:K)]

lemma rel_back (B : Frame I K) (s t u a : Kˣ) (x y z : I → K)
    (h : Rel ((s:K) • (B.val *ᵥ x)) ((t:K) • (B.val *ᵥ y)) ((u:K) • (B.val *ᵥ z)) a) :
    Rel x y z (a*t/s) := by
  have e := rel_map B⁻¹ s⁻¹ t⁻¹ u⁻¹ a _ _ _ h
  simpa only [mulVec_smul,mulVec_mulVec, ← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec,
    Units.val_inv_eq_inv_val, inv_smul_smul₀ (Units.ne_zero _),div_inv_eq_mul,div_eq_mul_inv,inv_inv,mul_assoc,mul_comm (s⁻¹)] using e

theorem gain_rechart (B : Frame I K) (s t u : Kˣ) (x y z : I → K) (h : ∃! a : Kˣ,Rel x y z a) :
    gain (K := K) ((s:K) • (B.val *ᵥ x)) ((t:K) • (B.val *ᵥ y)) ((u:K) • (B.val *ᵥ z)) = gain (K := K) x y z*s/t := by
  let q : Kˣ := gain x y z
  have hg := rel_map B s t u q x y z (gain_spec h.exists)
  have hnew := gain_spec (Exists.intro _ hg)
  have heq := gain_unique h (rel_back B s t u _ x y z hnew)
  rw [heq,div_mul_cancel, mul_div_cancel_right]

end Transports

universe a
variable {K I : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I] [DecidableEq I]
local instance : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
local instance : Countable (Color K) := color_countable K

abbrev Rays (I K : Type*) := Site → Fin 4 → I → K

def siteGain (q : Rays I K) (z : Site) (j : Fin 4) : Kˣ := gain (q z 0) (q z 1) (q z j)

def mark (Hot : Site → Prop) (q : Rays I K) (z : Site) : Option (Color K) :=
  observe (Hot z) (ofHot Hot q) (siteGain q z 2) (siteGain q z 3) (q z 0) (q z 1)

structure Rows (Hot : Site → Prop) (q : Rays I K) where
  Label : Type a
  B : Web K (I → K) Label {z // Hot z}
  row_eq : ∀ (z : {z // Hot z}) (i : Fin 4), B.q (B.row i z) = q z.1 i

section Scene
variable {Hot : Site → Prop} {q : Rays I K} (T : Rows.{a} Hot q)
include T

omit [NumberField K] [Fintype I] [Nonempty I] [DecidableEq I] in
lemma Rows.nz (z : Site) (i : Fin 4) (h : Hot z) : q z i ≠ 0 := by
  rw [← T.row_eq ⟨z,h⟩ i]; exact T.B.nz _

omit [NumberField K] [Fintype I] [Nonempty I] [DecidableEq I] in
lemma Rows.uniq (z : Site) (h : Hot z) (j : Fin 4) (h1 : j ≠ 1) (h0 : j ≠ 0) :
    ∃! g : Kˣ,Rel (q z 0) (q z 1) (q z j) g := by
  simpa only [T.row_eq] using web_unique T.B ⟨z,h⟩ j h1 h0

theorem Rows.mark_reroot {Hot' : Site → Prop} {q' : Rays I K} (h : Site) (B : Frame I K)
    (hh : ∀ z,Hot' z ↔ Hot (z+h)) (hr : ∀ z (i : Fin 4), Hot' z → ∃ s : K,s ≠ 0 ∧ q' z i = s • (B.val *ᵥ q (z+h) i)) (z : Site) :
    mark Hot' q' z = mark Hot q (z+h) := by
  by_cases hz : Hot' z
  · have hold := (hh z).1 hz
    choose s hs he using fun i : Fin 4 => hr z i hz
    let u (i : Fin 4) := Units.mk0 (s i) (hs i)
    have hc (j : Fin 4) (h1 : j ≠ 1) (h0 : j ≠ 0) : siteGain q' z j = siteGain q (z+h) j * u 0 / u 1 := by
      simp only [siteGain,he]; exact gain_rechart B (u 0) (u 1) (u j) _ _ _ (T.uniq _ hold j h1 h0)
    simp only [mark,hc 2 (by decide) (by decide),hc 3 (by decide) (by decide),he]
    exact observe_reroot (ofHot Hot q) (ofHot Hot' q') h B (fun z _ => hh z) hr T.nz _ _ (u 0) (u 1) _ _ (T.nz _ _ hold) (T.nz _ _ hold) (hh z)
  · simp [mark,observe,hz,mt (hh z).2 hz]

def Rows.Catalog (Q : ℕ → Finset Site) : Prop :=
  ∀ l : ℕ, 0 < l → ∃ c : ℕ, ∀ᶠ r in atTop, ∃ C : Finset T.Label, T.B.CapOn C ∧ C.card ≤ c*r ∧
    l*(((Q r).subtype Hot).filter fun e => ¬ T.B.Hit C e).card ≤ r^2

def Rows.trace (σ : K →+* ℝ) (Q : ℕ → Finset Site) (hc : T.Catalog Q) (h : CofStd (ofHot Hot q)) :
    Trace Q (mark Hot q) := by
  let D := ofHot Hot q
  let P := h.finite_bad.toFinset
  let w (a : T.Label) := unary (P : Set (Pr K)) D (T.B.q a)
  have hp (v : Pr K) (hv : v ∉ (P : Set (Pr K))) : Live D v := by
    by_contra hn; exact hv (h.finite_bad.mem_toFinset.mpr hn)
  refine { K := K, σ := σ, W := I → K, A := T.Label, E := {z // Hot z}, B := ofWeb T.B, P := P, L := w, R := w,
           node := Subtype.val, S := fun r => (Q r).subtype Hot, catalogue := hc, realizes := ?_ }
  intro r j
  refine ⟨(j.1,restrictVec (P : Set (Pr K)) j.2),?_⟩
  intro z hz hj
  obtain ⟨hh,he₁,he₂⟩ := (observe_some ..).1 hj
  let e : {z // Hot z} := ⟨z,hh⟩
  refine ⟨e,Finset.mem_subtype.mpr hz,rfl,?_⟩
  have hg₂ : (ofWeb T.B).g₂ e = siteGain q z 2 := by simp only [ofWeb,siteGain,T.row_eq,e]
  have hg₃ : (ofWeb T.B).g₃ e = siteGain q z 3 := by simp only [ofWeb,siteGain,T.row_eq,e]
  apply Prod.ext
  · exact (congrArg₂ (fun a b : Kˣ => (a:K)/(b:K)) hg₂ hg₃).trans he₁
  · change AdelicGain15.primitiveGain (P : Set (Pr K)) ((ofWeb T.B).g₂ e) (w (T.B.row 0 e)) (w (T.B.row 1 e)) = _
    rw [hg₂,show w (T.B.row 0 e) = unary (P : Set (Pr K)) D (q z 0) by simp [w,T.row_eq,e],
      show w (T.B.row 1 e) = unary (P : Set (Pr K)) D (q z 1) by simp [w,T.row_eq,e],primitive_eq_code h _ hp]
    apply congrArg _ (Finsupp.ext ?_)
    exact fun v => (pack_apply (component_finite h ..) v).trans (he₂ v)

end Scene

section Measured
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace K] [MeasurableSingletonClass K]
variable (Hot : Ω → Site → Prop) (q : Ω → Rays I K)

omit [Nonempty I] [DecidableEq I] in
lemma measurable_siteGain (hq : ∀ z i a,Measurable fun ω => q ω z i a) (z : Site) (j : Fin 4) :
    Measurable fun ω => (siteGain (q ω) z j : K) := by
  let f : (I → K) × ((I → K) × (I → K)) → K := fun p => (gain (K := K) p.1 p.2.1 p.2.2 : Kˣ)
  have hm (i : Fin 4) : Measurable fun ω => q ω z i := measurable_pi_lambda _ (hq z i)
  exact (measurable_of_countable f).comp ((hm 0).prodMk ((hm 1).prodMk (hm j)))

theorem measurable_mark (hh : ∀ z, MeasurableSet {ω | Hot ω z}) (hq : ∀ z i a,Measurable fun ω => q ω z i a) (z : Site) (j : Color K) :
    MeasurableSet {ω | mark (Hot ω) (q ω) z = some j} := by
  have H : BorelInput (fun ω => ofHot (Hot ω) (q ω)) := ⟨fun z _ => hh z, hq⟩
  exact H.observe _ (hh z) _ _ (measurable_siteGain q hq z 2) (measurable_siteGain q hq z 3) _ _
    (measurable_pi_lambda _ (hq z 0)) (measurable_pi_lambda _ (hq z 1)) j

omit [NumberField K] [Nonempty I] [MeasurableSpace K] [MeasurableSingletonClass K] in
lemma reverse_frame (B : Frame I K) {x y : I → K} {s : K} (hs : s ≠ 0) (h : y = s • (B.val *ᵥ x)) :
    x = s⁻¹ • ((B⁻¹).val *ᵥ y) := by
  rw [h,mulVec_smul,mulVec_mulVec,← Units.val_mul,inv_mul_cancel,Units.val_one,one_mulVec,inv_smul_smul₀ hs]

theorem zero_hot (sp : DirectionEnd1.Spatial) (σ : K →+* ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : Site → Ω → Ω) (hT : ∀ h,MeasurePreserving (T h) μ μ)
    (hh : ∀ z,MeasurableSet {ω | Hot ω z}) (hq : ∀ z i a,Measurable fun ω => q ω z i a)
    (hmove : ∀ h,∀ᵐ ω ∂μ, ∃ B : Frame I K, (∀ z,Hot (T h ω) z ↔ Hot ω (z+h)) ∧
      ∀ z i,Hot (T h ω) z → ∃ s : K,s ≠ 0 ∧ q (T h ω) z i = s • (B.val *ᵥ q ω (z+h) i))
    (Q : ℕ → Finset Site) (hQ : ∀ r,(Q r).Nonempty) (hsize : ∀ r,r^2 ≤ (Q r).card)
    (hrows : ∀ᵐ ω ∂μ,(∃ z,Hot ω z) → ∃ U : Rows.{a} (Hot ω) (q ω), U.Catalog Q)
    (hstd : ∀ᵐ ω ∂μ,(∃ z,Hot ω z) → CofStd (ofHot (Hot ω) (q ω))) : μ {ω | Hot ω 0} = 0 := by
  let obs (ω : Ω) := mark (Hot ω) (q ω)
  have hm (z : Site) (j : Color K) : MeasurableSet {ω | obs ω z = some j} := measurable_mark Hot q hh hq z j
  have mc (h : Site) (j : Color K) : μ {ω | obs ω h = some j} = μ {ω | obs ω 0 = some j} := by
    rw [← (hT h).measure_preimage (hm 0 j).nullMeasurableSet]
    apply measure_congr
    filter_upwards [hmove h,hrows] with ω hω hR
    obtain ⟨B,hhot,hr⟩ := hω
    suffices obs (T h ω) 0 = obs ω h by
      change (obs ω h = some j) = (obs (T h ω) 0 = some j)
      rw [this]
    by_cases hs : ∃ z,Hot ω z
    · obtain ⟨U,_⟩ := hR hs
      simpa only [obs,zero_add] using U.mark_reroot h B hhot hr 0
    have hc : ¬Hot ω h := fun hω => hs ⟨h,hω⟩
    have hc' : ¬Hot (T h ω) 0 := mt (by simpa using (hhot 0).mp) hc
    simp [obs,mark,observe,hc,hc']
  have H := AdicIntensity1.null_of_decay μ (0 : Site) Q hQ hsize obs hm mc (by
    filter_upwards [hrows,hstd] with ω hr hs
    intro l hl
    by_cases hc : ∃ z,Hot ω z
    · obtain ⟨U,hu⟩ := hr hc; exact (U.trace σ Q hu (hs hc)).decay sp l hl
    filter_upwards [eventually_gt_atTop 0] with r hr
    intro j; simp [obs,mark,observe,show ∀ z,¬Hot ω z from fun z hz => hc ⟨z,hz⟩,hr])
  refine (measure_congr ?_).trans H
  filter_upwards [hstd] with ω hs
  apply propext
  change Hot ω 0 ↔ mark (Hot ω) (q ω) 0 ≠ none
  by_cases hz : Hot ω 0
  · exact (observe_ne_none (hs ⟨_,hz⟩) ..).symm
  · simp [mark,observe,hz]

end Measured
end
end Erdos101.IntrinsicObserve30
