import Submission.OrdinalSeed21
import Submission.ClockChange21

/-! Constructing the frequency-catalog web after Palm rate-pruning. The
    bad-node test uses only original clock tuples and a signed finite count,
    not the nonconstructively chosen order isomorphism of the retained row. -/
namespace Erdos101.Seed.Ordinal
open Filter ClockChange
open scoped Classical
noncomputable section

namespace Web
variable {L E : Type*} (W : Web L E)

/-- Original clock ticks at which the kept-node predicate holds. -/
def ticks (K : Set E) (l : L) (e : E) : Set ℤ := W.clock l e ⁻¹' K

def Retained (K : Set E) (l : L) : Prop := ∃ e ∈ K, l ∈ W.rows e

/-- Rooted coherent clocks on all original sites and positive bilateral
    frequencies at every kept site. No thinning is applied to the ordinal
    chart positions. -/
structure Keep (K : Set E) where
  root {l e} : l ∈ W.rows e → W.clock l e 0 = e
  rate : L → ℝ
  positive {l} : W.Retained K l → 0 < rate l
  freq {l e} : e ∈ K → l ∈ W.rows e →
    Sublinear (fun t => |(count (W.ticks K l e) t:ℝ)-rate l*t|)

namespace Keep
variable {W} {K : Set E} (D : W.Keep K)

/-- Enumeration is only chosen inside a single deterministic sample. -/
def enumeration (l : Subtype (W.Retained K)) (e : K) (hl : l.val ∈ W.rows e.val) :
    Enumeration (W.ticks K l e) := Classical.choice (enum_of_positive (D.positive l.property)
      (by change W.clock l e 0 ∈ K; rw [D.root hl]; exact e.property) (D.freq e.property hl))

/-- The chosen retained site's position at new integer clock `k`. -/
def around (l : Subtype (W.Retained K)) (e : K) (k : ℤ) : K :=
  if hl : l.val ∈ W.rows e.val then
    ⟨W.clock l e ((D.enumeration l e hl).visit k),
      (D.enumeration l e hl).range_eq.subset (Set.mem_range_self k)⟩
  else e

lemma around_val (l : Subtype (W.Retained K)) (e : K) (hl : l.val ∈ W.rows e.val) (k : ℤ) :
    (D.around l e k).val = W.clock l e ((D.enumeration l e hl).visit k) := by simp [around,hl]

/-- The retained chart is an actual Web on subtypes; all rate-scaled drifts
    and clocks now refer to marked nodes alone. -/
def web : Web (Subtype (W.Retained K)) K where
  pos e := W.pos e
  inside R := (W.inside R).subtype (· ∈ K)
  mem_inside e R := Finset.mem_subtype.trans (W.mem_inside ..)
  rows e := (W.rows e).subtype (W.Retained K)
  card_rows e := by
    rw [Finset.card_subtype,Finset.filter_eq_self.mpr (fun l hl => ⟨e,e.property,hl⟩),W.card_rows]
  drift l := W.drift l / (D.rate l:ℂ)
  clock := D.around
  clock_mem {l e} h k := by
    have hl := Finset.mem_subtype.mp h
    apply Finset.mem_subtype.mpr; rw [D.around_val _ _ hl]; exact W.clock_mem hl _
  clock_inj {l e} h := by
    have hl := Finset.mem_subtype.mp h; intro i j hij
    have hq := congrArg Subtype.val hij
    simp only [D.around_val _ _ hl] at hq
    exact (D.enumeration l e hl).mono.injective (W.clock_inj hl hq)
  clock_surj {l e f} h h' := by
    have hl := Finset.mem_subtype.mp h; obtain ⟨t,ht⟩ := W.clock_surj hl (Finset.mem_subtype.mp h')
    have hh : t ∈ W.ticks K l e := by change W.clock l e t ∈ K; rw [ht]; exact f.property
    obtain ⟨k,hk⟩ := (D.enumeration l e hl).range_eq.symm.subset hh
    exact ⟨k,Subtype.ext ((D.around_val _ _ hl _).trans (hk ▸ ht))⟩
  clock_spread {l e} h k := by
    have hl := Finset.mem_subtype.mp h; rw [D.around_val _ _ hl]
    exact ((D.enumeration l e hl).le_abs_visit k).trans (W.clock_spread hl _)
  active l := by obtain ⟨e,he,hl⟩ := l.property; exact ⟨⟨e,he⟩,Finset.mem_subtype.mpr hl⟩

/-- Actual incidence is simply inherited on the retained subtypes. -/
@[simp] lemma web_rows (l : Subtype (W.Retained K)) (e : K) : l ∈ D.web.rows e ↔ l.val ∈ W.rows e :=
  Finset.mem_subtype

lemma original_pair (hp : PairLinear (fun l e => l ∈ W.rows e)) : PairLinear (fun l e => l ∈ D.web.rows e) := by
  intro l m e f h h₁ h₂ h₃ h₄; apply Subtype.ext
  exact hp (fun he => h (Subtype.ext he)) ((D.web_rows ..).mp h₁) ((D.web_rows ..).mp h₂)
    ((D.web_rows ..).mp h₃) ((D.web_rows ..).mp h₄)

/-- Rates in `[ρ,1]` at kept rows preserve a uniform angle gap; the speed
    upper bound changes by exactly the allowed factor `1/ρ`. -/
def params {θ S ρ : ℝ} (hθ : 0 < θ) (hS : 1 ≤ S) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hlim : ∀ l, W.Retained K l → ρ ≤ D.rate l ∧ D.rate l ≤ 1 ∧ 1 ≤ ‖W.drift l‖ ∧ ‖W.drift l‖ ≤ S)
    (gap : ∀ e ∈ K, ∀ l ∈ W.rows e, ∀ m ∈ W.rows e, l ≠ m →
      θ*‖W.drift l‖^2*‖W.drift m‖^2 ≤ wedge (W.drift l) (W.drift m)^2) : D.web.Params := by
  have normd (l : Subtype (W.Retained K)) : ‖D.web.drift l‖ = ‖W.drift l‖/D.rate l := by
    change ‖W.drift l / (D.rate l:ℂ)‖ = _; rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (D.positive l.property)]
  apply Web.Params.of_separation D.web (θ:=θ) (K:=S/ρ) hθ ((le_div_iff₀ hρ).mpr (by linarith))
  · intro l; obtain ⟨hr,h₁,hw,h₂⟩ := hlim l l.property
    rw [normd]; refine ⟨(le_div_iff₀ (D.positive l.property)).mpr (by linarith),?_⟩
    exact (div_le_div_of_nonneg_right h₂ (D.positive l.property).le).trans (div_le_div_of_nonneg_left (by linarith) hρ hr)
  · intro e l hl m hm hne
    have hg := gap e e.property l ((D.web_rows ..).mp hl) m ((D.web_rows ..).mp hm) (fun he => hne (Subtype.ext he))
    have hwl : wedge (D.web.drift l) (D.web.drift m) = wedge (W.drift l) (W.drift m)/(D.rate l * D.rate m) := by
      change wedge (_/(_ :ℂ)) (_/(_ :ℂ)) = _
      simp only [wedge, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring
    rw [normd,normd,hwl]
    have hlpos := D.positive l.property; have hmpos := D.positive m.property
    field_simp; nlinarith only [hg]

/-- A single ORIGINAL-clock deep error witness. Counts and spatial
    coordinates are measured relative to the original marked site `e`. -/
def Test (ε : ℝ) (N : ℕ) (e : E) : Prop := e ∈ K ∧ ∃ l ∈ W.rows e, ∃ t : ℤ,
  let a := count (W.ticks K l e) t
  W.clock l e t ∈ K ∧ ε * max (N:ℝ) (|(a:ℝ)|/4) <
    ‖W.pos (W.clock l e t) - (W.pos e+(a:ℂ)*(W.drift l/(D.rate l:ℂ)))‖

/-- Crucially, the uncountable existential over disk radii in `DeepBad` is
    eliminable: a witness tests just the minimal allowable real radius. -/
theorem deep_iff {ε : ℝ} (hε : 0 ≤ ε) (N : ℕ) (e : K) :
    D.web.DeepBad ε N e ↔ D.Test ε N e := by
  classical
  constructor
  · rintro ⟨r,hr,hg⟩
    unfold Good at hg; push Not at hg
    obtain ⟨l,hl,k,hk,hd⟩ := hg
    have hl' := (D.web_rows ..).mp hl
    let V := D.enumeration l e hl'
    let t := V.visit k
    have hh : t ∈ W.ticks K l e := V.range_eq.subset (Set.mem_range_self k)
    have hcnt : count (W.ticks K l e) t = k := V.count_visit k
    refine ⟨e.property,l.val,hl',t,hh,?_⟩
    simp only [hcnt]
    have hw : W.pos (W.clock l e t) = D.web.pos (D.web.clock l e k) := congrArg W.pos (D.around_val _ _ hl' k).symm
    rw [hw]
    exact (mul_le_mul_of_nonneg_left (max_le hr (by linarith)) hε).trans_lt hd
  · rintro ⟨_,l,hl,t,hkeep,ht⟩
    let L' : Subtype (W.Retained K) := ⟨l,e,e.property,hl⟩
    let V := D.enumeration L' e hl
    have hh : t ∈ W.ticks K l e := hkeep
    obtain ⟨k,hk⟩ := V.range_eq.symm.subset hh
    have hcnt := V.count_visit k; rw [hk] at hcnt
    change count (W.ticks K l e) t = k at hcnt
    simp only [hcnt] at ht
    let r := max (N:ℝ) (|(k:ℝ)|/4)
    refine ⟨r,le_max_left _ _,fun hg => ?_⟩
    have hd := hg L' ((D.web_rows ..).mpr hl) k (by dsimp only [r]; linarith [le_max_right (N:ℝ) (|(k:ℝ)|/4)])
    have hw : D.web.pos (D.web.clock L' e k) = W.pos (W.clock l e t) := by
      change W.pos (D.around L' e k) = _; rw [D.around_val _ _ hl]; exact congrArg W.pos (congrArg (W.clock l e) hk)
    rw [hw] at hd; exact ht.not_ge hd

end Keep
end Web

/-- A finite signed prefix count of independently measurable hit bits is
    integer-valued and measurable; the finite index interval need not be a
    measurable stopping time. -/
lemma measurable_signed_count {Ω : Type*} [MeasurableSpace Ω] (g : ℤ → Ω → Prop)
    (hg : ∀ t, MeasurableSet {x | g t x}) (k : ℤ) :
    Measurable (fun x => count {t | g t x} k) := by
  classical
  have fs (S : Finset ℤ) : Measurable (fun x => (((S.filter (fun t => g t x)).card):ℤ)) := by
    have h := Finset.measurable_fun_sum (f:=fun t x => if g t x then (1:ℤ) else 0) S
      (fun t _ => Measurable.ite (hg t) measurable_const measurable_const)
    simpa [Finset.sum_boole] using h
  exact (fs _).sub (fs _)

/-- Root-measurable realization of the retained `DeepBad` predicate.
    `z` is the original relative position/displacement and `v` the resumed
    drift; the label types of different samples do NOT need to be identified. -/
def RootTest {Ω I : Type*} (hot : Set Ω) (g : I → ℤ → Ω → Prop)
    (z : I → ℤ → Ω → ℂ) (v : I → Ω → ℂ) (ε : ℝ) (N : ℕ) : Set Ω :=
  {x | x ∈ hot ∧ ∃ i t, let a := count {s | g i s x} t
          g i t x ∧ ε*max (N:ℝ) (|(a:ℝ)|/4) < ‖z i t x-(a:ℂ)*v i x‖}

lemma measurable_rootTest {Ω I : Type*} [MeasurableSpace Ω] [Countable I] (hot : Set Ω)
    (g : I → ℤ → Ω → Prop) (z : I → ℤ → Ω → ℂ) (v : I → Ω → ℂ) (ε : ℝ) (N : ℕ)
    (hh : MeasurableSet hot) (hg : ∀ i t, MeasurableSet {x | g i t x})
    (hz : ∀ i t, Measurable (z i t)) (hv : ∀ i, Measurable (v i)) :
    MeasurableSet (RootTest hot g z v ε N) := by
  classical
  let a := fun i t x => count {s | g i s x} t
  have ha (i t) : Measurable (a i t) := measurable_signed_count (g i) (hg i) t
  have h₁ (i t) : Measurable (fun x => ((a i t x:ℤ):ℝ)) := (measurable_of_countable (fun k : ℤ => (k:ℝ))).comp (ha i t)
  have h₂ (i t) : Measurable (fun x => ((a i t x:ℤ):ℂ)) := (measurable_of_countable (fun k : ℤ => (k:ℂ))).comp (ha i t)
  change MeasurableSet (hot ∩ {x | ∃ i t, g i t x ∧ ε*max (N:ℝ) (|(a i t x:ℝ)|/4) < ‖z i t x-(a i t x:ℂ)*v i x‖})
  apply hh.inter
  simp_rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion; intro i; apply MeasurableSet.iUnion; intro t
  exact (hg i t).inter (measurableSet_lt (measurable_const.mul (measurable_const.max ((h₁ i t).abs.div_const _)))
    (((hz i t).sub ((h₂ i t).mul (hv i))).norm))

/-- The rare-load family decreases with increasing scale threshold. -/
lemma rootTest_antitone {Ω I : Type*} (hot : Set Ω) (g : I → ℤ → Ω → Prop)
    (z : I → ℤ → Ω → ℂ) (v : I → Ω → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    Antitone (RootTest hot g z v ε) := by
  intro N M hm x hx
  obtain ⟨hh,i,t,hg,hf⟩ := hx
  exact ⟨hh,i,t,hg, (mul_le_mul_of_nonneg_left (max_le_max_right ((|((count {s | g i s x} t:ℤ):ℝ)|)/4) (Nat.cast_le.mpr hm)) hε).trans_lt hf⟩

namespace Web.Keep
variable {L E : Type*} {W : Web L E} {K : Set E} (D : W.Keep K)

def RawAffine : Prop := ∀ e ∈ K, ∀ l ∈ W.rows e,
  Sublinear (fun t => ‖W.pos (W.clock l e t) - (W.pos e + (t:ℂ)*W.drift l)‖)

include D in
lemma affine_of (h : @RawAffine L E W K) (e : K) (l : Subtype (W.Retained K)) (hl : l ∈ D.web.rows e) :
    Sublinear (fun k => ‖D.web.pos (D.web.clock l e k) - (D.web.pos e+(k:ℂ)*D.web.drift l)‖) := by
  have hm := (D.web_rows ..).mp hl
  let V := D.enumeration l e hm
  have hx := change_drift V (D.positive l.property) (D.freq e.property hm) (fun t => W.pos (W.clock l e t)) (W.pos e) (W.drift l) (h e e.property l hm)
  intro δ hδ; obtain ⟨B,hB⟩ := hx δ hδ; refine ⟨B,fun k => ?_⟩
  simpa only [web,D.around_val l e hm] using hB k

/-- Pointwise vanishing of the deep test is known BEFORE deriving any spatial
    ergodic tail. This avoids a circular application of dominated convergence. -/
lemma rootTest_vanish (h : @RawAffine L E W K) {ε : ℝ} (hε : 0 < ε) (e : E) :
    ∀ᶠ N : ℕ in atTop, ¬ D.Test ε N e := by
  by_cases he : e ∈ K
  · let f : K := ⟨e,he⟩
    have eventual : ∀ᶠ R : ℝ in atTop, D.web.Good ε R f := by
      apply (Finset.eventually_all (D.web.rows f)).mpr; intro l hl
      obtain ⟨B,hB⟩ := D.affine_of h f l hl (ε/8) (by positivity)
      filter_upwards [eventually_ge_atTop (2*B/ε)] with R hR k hk
      nlinarith only [hB k,(div_le_iff₀ hε).mp hR,mul_le_mul_of_nonneg_left hk (show 0 ≤ ε/8 by positivity)]
    obtain ⟨B,hB⟩ := eventual.exists_forall_of_atTop
    filter_upwards [eventually_ge_atTop ⌈B⌉₊] with N hN hfail
    obtain ⟨R,hR,hf⟩ := (D.deep_iff hε.le N f).mpr hfail
    exact hf (hB _ ((Nat.le_ceil _).trans ((Nat.cast_le.mpr hN).trans hR)))
  · exact Eventually.of_forall (fun _ => fun hh => he hh.1)

/-- Converts original-clock small-load hypotheses (spatial and one-dimensional)
    into *all* the tail inputs of the annular telescope on the retained chart. -/
theorem tails (h : @RawAffine L E W K) {ε : ℝ} (hε : 0 < ε)
    (spatial : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ᶠ m : ℕ in atTop,
      (((W.inside m).filter (D.Test ε N)).card:ℝ) ≤ δ*m^2)
    (along : ∀ l, W.Retained K l → ∃ e ∈ K, l ∈ W.rows e ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ᶠ m : ℕ in atTop,
      (((box m).filter (fun t => D.Test ε N (W.clock l e t))).card:ℝ) ≤ δ*m) : D.web.Tails ε := by
  classical
  constructor
  · exact D.affine_of h
  · intro δ hd
    obtain ⟨N,hN⟩ := spatial δ hd
    refine ⟨N,?_⟩; filter_upwards [hN] with m hm
    apply le_trans _ hm; apply Nat.cast_le.mpr
    apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    rintro e he; obtain ⟨he₁,he₂⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp he₁,(D.deep_iff hε.le N e).mp he₂⟩
  · intro l; obtain ⟨e,he,hel,he'⟩ := along l l.property
    let f : K := ⟨e,he⟩
    let V := D.enumeration l f hel
    have hr := change_leaf V (D.positive l.property) (D.freq he hel) (fun N t => D.Test ε N (W.clock l e t)) he'
    refine ⟨f,(D.web_rows ..).mpr hel,?_⟩; intro δ hd; obtain ⟨N,hN⟩ := hr δ hd
    refine ⟨N,?_⟩; filter_upwards [hN] with m hm
    apply le_trans _ hm; apply Nat.cast_le.mpr; apply Finset.card_le_card
    rintro k hk; obtain ⟨hk,hbad⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨hk,?_⟩
    have ht := (D.deep_iff hε.le N _).mp hbad
    change D.Test ε N (D.around l f k).val at ht
    rwa [D.around_val l f hel] at ht

end Web.Keep

end
end Erdos101.Seed.Ordinal
