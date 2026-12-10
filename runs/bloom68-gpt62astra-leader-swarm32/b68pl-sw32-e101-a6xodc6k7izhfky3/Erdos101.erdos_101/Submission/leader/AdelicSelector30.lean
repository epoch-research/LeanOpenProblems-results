import Submission.RerootGap30
import Submission.AdelicGain15

/-! AdelicSelector30 -/
namespace Erdos101.AdelicSelector30
open Matrix Filter MeasureTheory IsDedekindDomain LocalGauge26 RerootGap30 AdelicGain15
open scoped NumberField
noncomputable section
attribute [local instance] Classical.propDecidable Classical.decEq

section Search
variable {G : Type*} [One G] [Countable G]

def allFrames : ℕ → G
  | 0 => 1
  | n+1 => (exists_surjective_nat G).choose n

lemma allFrames_onto : Function.Surjective (allFrames : ℕ → G) := by
  intro g; obtain ⟨n,hn⟩ := (exists_surjective_nat G).choose_spec g; exact ⟨n+1,hn⟩

lemma hasSearch (P : G → Prop) : ∃ n : ℕ, P (allFrames n) ∨ ¬∃ g,P g := by
  by_cases H : ∃ g,P g
  · obtain ⟨g,hg⟩ := H; obtain ⟨n,rfl⟩ := allFrames_onto g; exact ⟨n,Or.inl hg⟩
  · exact ⟨0,Or.inr H⟩

def frameID (P : G → Prop) : ℕ := Nat.find (hasSearch P)

def select (P : G → Prop) : G := allFrames (frameID P)

lemma select_good {P : G → Prop} (H : ∃ g,P g) : P (select P) :=
  (Nat.find_spec (hasSearch P)).resolve_right (not_not_intro H)

lemma select_std {P : G → Prop} (h : P 1) : select P = 1 := by
  have hz : frameID P ≤ 0 := Nat.find_min' (hasSearch P) (Or.inl h)
  rw [select, Nat.le_zero.mp hz]; rfl

lemma frameID_measurable {Ω : Type*} [MeasurableSpace Ω] (P : Ω → G → Prop)
    (h : ∀g,MeasurableSet {ω | P ω g}) : Measurable fun ω => frameID (P ω) :=
  measurable_find (fun ω => hasSearch (P ω)) (fun n =>
    ((measurableSet_setOfPred.mp (h (allFrames n))).or
      ((Measurable.exists fun g => measurableSet_setOfPred.mp (h g)).not)).setOf)
end Search

variable {K I : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I] [DecidableEq I]
local instance countK : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
abbrev Pr (K : Type*) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)
abbrev Frame (I K : Type*) [Field K] [Fintype I] [DecidableEq I] := (Matrix I I K)ˣ
local instance frameCount : Countable (Frame I K) :=
  @Function.Injective.countable _ (I → I → K) inferInstance (fun g : Frame I K => g.val) (fun _ _ h => Units.ext h)
local instance placeCount : Countable (Pr K) := countable_numberField_places K

def OK (D : Diagram I K) (p : Pr K) (G : Frame I K) : Prop := Good D (p.valuation K) G

def Live (D : Diagram I K) (p : Pr K) : Prop := ∃ G,OK D p G

def base (D : Diagram I K) (p : Pr K) : Frame I K := select (OK D p)

def CofStd (D : Diagram I K) : Prop := ∀ᶠ p : Pr K in cofinite, OK D p 1

lemma base_good {D : Diagram I K} {p : Pr K} (h : Live D p) : OK D p (base D p) := select_good h
lemma base_std {D : Diagram I K} {p : Pr K} (h : OK D p 1) : base D p = 1 := select_std h
lemma CofStd.finite_bad {D : Diagram I K} (h : CofStd D) : {p | ¬ Live D p}.Finite := by
  exact eventually_cofinite.mp (h.mono fun p hp => (show Live D p from ⟨1,hp⟩))

omit [NumberField K] [DecidableEq I] in
lemma ht_smul {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (s : K) (x : I → K) :
    ht v (s • x) = v s * ht v x := by
  refine (ht_le v fun i => by simp only [Pi.smul_apply,smul_eq_mul,v.map_mul]; gcongr; exact entry_le v x i).antisymm ?_
  obtain ⟨i,hi⟩ := attains v x
  rw [←hi, ←v.map_mul]; exact entry_le v (s • x) i

lemma log_unit (p : Pr K) (s : Kˣ) : ((p.valuation K) (s : K)).log = localExponent p s := by
  rw [← p.valuationOfNeZero_eq]; rfl

def weight (D : Diagram I K) (p : Pr K) (x : I → K) : ℤ :=
  (ht (p.valuation K) ((base D p).val *ᵥ x)).log

lemma weight_finite {D : Diagram I K} (h : CofStd D) (x : I → K) :
    Function.HasFiniteSupport (fun p => weight D p x) := by
  apply localWeight_finite x
  filter_upwards [h] with p hp hu
  simp only [weight,base_std hp,Units.val_one,one_mulVec]
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨i,hi⟩ := attains (p.valuation K) x
    have hn := ht_pos (p.valuation K) hx
    have hz : x i ≠ 0 := fun eq => by rw [← hi,eq,map_zero] at hn; exact hn.false
    rw [← hi,hu i hz]; rfl

def component (D : Diagram I K) (g : Kˣ) (x y : I → K) (p : Pr K) : ℤ :=
  if Live D p then localExponent p g + weight D p y - weight D p x else 0

lemma component_finite {D : Diagram I K} (h : CofStd D) (g : Kˣ) (x y : I → K) :
    Function.HasFiniteSupport (component D g x y) := by
  refine (((localExponent_finite (R := 𝓞 K) g).union (weight_finite h y)).union (weight_finite h x)).subset ?_
  intro v hv
  contrapose! hv
  simp only [Set.mem_union,Function.mem_support,not_or,not_not] at hv
  simp [Function.mem_support,component,hv.1.1,hv.1.2,hv.2]

def pack {P : Type*} (w : P → ℤ) : P →₀ ℤ :=
  if h : Function.HasFiniteSupport w then Finsupp.ofSupportFinite w h else 0

theorem pack_apply {P : Type*} {w : P → ℤ} (h : Function.HasFiniteSupport w) (p : P) :
    pack w p = w p := by rw [pack,dif_pos h]; rfl

def code (D : Diagram I K) (g : Kˣ) (x y : I → K) : Pr K →₀ ℤ := pack (component D g x y)

omit [NumberField K] [Nonempty I] in
lemma val_mulVec_ne_zero (G : Frame I K) {x : I → K} (hx : x ≠ 0) : G.val *ᵥ x ≠ 0 := by
  intro h; apply hx
  simpa [mulVec_mulVec] using congrArg ((G⁻¹).val.mulVec) h

theorem component_rechart (D D' : Diagram I K) (B : Frame I K) (p : Pr K)
    (hok : ∀ G, OK D' p G ↔ OK D p (G*B)) (hnz : ∀ z i,D.active z i → D.ray z i ≠ 0)
    (g s t : Kˣ) (x y : I → K) (hnx : x ≠ 0) (hny : y ≠ 0) :
    component D' (g*s/t) ((s:K) • (B.val *ᵥ x)) ((t:K) • (B.val *ᵥ y)) p = component D g x y p := by
  have hLive : Live D' p ↔ Live D p := by
    refine ⟨fun ⟨G,hG⟩ => ⟨G*B,(hok _).1 hG⟩,?_⟩
    rintro ⟨G,hG⟩; refine ⟨G*B⁻¹,(hok _).2 ?_⟩; simpa using hG
  by_cases hp : Live D p
  · have hp' := hLive.2 hp
    obtain ⟨a,ha,he⟩ := homothetic_of_good D hnz (p.valuation K) (base D p) (base D' p * B)
      (Nat.cast : ℕ → ℝ) tendsto_natCast_atTop_atTop (base_good hp) ((hok _).1 (base_good hp'))
    let v := p.valuation K
    have hc (z : I → K) (hz : z ≠ 0) (u : Kˣ) :
        weight D' p ((u:K) • (B.val *ᵥ z)) = localExponent p u + (v a).log + weight D p z := by
      have hh : ht v ((base D p).val *ᵥ z) ≠ 0 := (ht_pos v (val_mulVec_ne_zero _ hz)).ne'
      simp only [weight, mulVec_smul,ht_smul,mulVec_mulVec,← Units.val_mul,he,
        WithZero.log_mul (v.ne_zero_iff.mpr u.ne_zero) (mul_ne_zero (v.ne_zero_iff.mpr ha) hh),
        WithZero.log_mul (v.ne_zero_iff.mpr ha) hh,log_unit,add_assoc,v]
    simp only [component,if_pos hp,if_pos hp',hc y hny,hc x hnx,localExponent_div,localExponent_mul]
    abel
  · simp [component,hp, mt hLive.1 hp]

theorem code_reroot (D D' : Diagram I K) (h : Site) (B : Frame I K)
    (hactive : ∀ z s, D'.active z s ↔ D.active (z+h) s)
    (hray : ∀ z s, D'.active z s → ∃ a : K, a ≠ 0 ∧ D'.ray z s = a • (B.val *ᵥ D.ray (z+h) s))
    (hnz : ∀ z i,D.active z i → D.ray z i ≠ 0) (g s t : Kˣ) (x y : I → K) (hx : x ≠ 0) (hy : y ≠ 0) :
    code D' (g*s/t) ((s:K) • (B.val *ᵥ x)) ((t:K) • (B.val *ᵥ y)) = code D g x y := by
  apply congrArg pack; funext p
  exact component_rechart D D' B p (good_nat_reroot_iff D D' h B hactive hray (p.valuation K)) hnz g s t x y hx hy

def restrictVec {P : Type*} (S : Set P) (c : P →₀ ℤ) : {p // p ∉ S} →₀ ℤ :=
  Finsupp.ofSupportFinite (fun p => c p.1) (Set.Finite.preimage Subtype.val_injective.injOn c.hasFiniteSupport)

def unary (S : Set (Pr K)) (D : Diagram I K) (x : I → K) : {p // p ∉ S} →₀ ℤ :=
  - restrictVec S (pack (fun p => weight D p x))

theorem primitive_eq_code {D : Diagram I K} (hstd : CofStd D) (S : Set (Pr K))
    (hs : ∀ p ∉ S,Live D p) (g : Kˣ) (x y : I → K) :
    primitiveGain S g (unary S D x) (unary S D y) = restrictVec S (code D g x y) := by
  ext p
  change localExponent p.val g + -(pack (fun i => weight D i x) p.val) - -(pack (fun i => weight D i y) p.val) =
    pack (component D g x y) p.val
  rw [pack_apply (weight_finite hstd x),pack_apply (weight_finite hstd y),pack_apply (component_finite hstd ..)]
  simp only [component,if_pos (hs p p.2)]; abel

theorem mono_unit {D : Diagram I K} (hstd : CofStd D) (S : Set (Pr K)) (hs : ∀ p ∉ S,Live D p)
    (a b c d : Kˣ) (x₁ x₂ y₁ y₂ : I → K) (C : Pr K →₀ ℤ)
    (ha : code D a x₁ y₁ = C) (hb : code D b x₁ y₂ = C) (hc : code D c x₂ y₁ = C) (hd : code D d x₂ y₂ = C) :
    a*d/(b*c) ∈ S.unit K := by
  apply rect_unit S a b c d (unary S D x₁) (unary S D x₂) (unary S D y₁) (unary S D y₂) (restrictVec S C)
  all_goals rw [primitive_eq_code hstd S hs]; congr 1

abbrev Color (K : Type*) [Field K] [NumberField K] := K × (Pr K →₀ ℤ)

lemma color_countable (k : Type*) [Field k] [NumberField k] : Countable (Color k) := inferInstanceAs (Countable (k × (Pr k →₀ ℤ)))

def unitize {k : Type*} [Field k] (x : k) : kˣ := if h : x = 0 then 1 else Units.mk0 x h

@[simp] lemma unitize_coe {k : Type*} [Field k] (u : kˣ) : unitize (u : k) = u := by
  apply Units.ext; simp [unitize,u.ne_zero]

lemma unitize_val {k : Type*} [Field k] {u : k} (h : u ≠ 0) : (unitize u : k) = u := by simp [unitize,h]

def observe (Hot : Prop) (D : Diagram I K) (a b : Kˣ) (x y : I → K) : Option (Color K) :=
  if Hot ∧ Function.HasFiniteSupport (component D a x y) then some ((a:K)/(b:K),code D a x y) else none

theorem observe_some (Hot : Prop) (D : Diagram I K) (a b : Kˣ) (x y : I → K) (j : Color K) :
    observe Hot D a b x y = some j ↔ Hot ∧ (a:K)/(b:K)=j.1 ∧ ∀p,component D a x y p=j.2 p := by
  by_cases h : Hot ∧ Function.HasFiniteSupport (component D a x y)
  · rw [observe,if_pos h, Option.some.injEq, Prod.ext_iff]; simp only [h.1,true_and]
    exact and_congr_right fun _ => ⟨fun eq p => (pack_apply h.2 p).symm.trans (DFunLike.congr_fun eq p),
      fun he => Finsupp.ext fun p => (pack_apply h.2 p).trans (he p)⟩
  · rw [observe,if_neg h]; constructor
    · intro he; cases he
    rintro ⟨hh,_,he⟩
    apply (h ⟨hh,?_⟩).elim
    rw [show component D a x y = (j.2 : Pr K → ℤ) from funext he]; exact j.2.hasFiniteSupport

theorem observe_ne_none {Hot : Prop} {D : Diagram I K} (h : CofStd D) (a b : Kˣ) (x y : I → K) :
    observe Hot D a b x y ≠ none ↔ Hot := by simp [observe,component_finite h]

theorem observe_reroot (D D' : Diagram I K) (h : Site) (B : Frame I K)
    (hactive : ∀ z s, D'.active z s ↔ D.active (z+h) s)
    (hray : ∀ z s, D'.active z s → ∃ a : K, a ≠ 0 ∧ D'.ray z s = a • (B.val *ᵥ D.ray (z+h) s))
    (hnz : ∀ z i,D.active z i → D.ray z i ≠ 0) (a b s t : Kˣ) (x y : I → K)
    (hx : x ≠ 0) (hy : y ≠ 0) {Hot Hot' : Prop} (hhot : Hot' ↔ Hot) :
    observe Hot' D' (a*s/t) (b*s/t) ((s:K) • (B.val *ᵥ x)) ((t:K) • (B.val *ᵥ y)) = observe Hot D a b x y := by
  have eq := funext fun p => component_rechart D D' B p (good_nat_reroot_iff D D' h B hactive hray (p.valuation K)) hnz a s t x y hx hy
  simp only [observe,code,eq,hhot, Units.val_div_eq_div_val, Units.val_mul]; congr 2; field_simp

section Measurability
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace K] [MeasurableSingletonClass K] {D : Ω → Diagram I K}

structure BorelInput (D : Ω → Diagram I K) : Prop where
  hot : ∀ z s, MeasurableSet {ω | (D ω).active z s}
  ray : ∀ z s i, Measurable fun ω => (D ω).ray z s i

lemma BorelInput.ok (H : BorelInput D) (p : Pr K) (G : Frame I K) : MeasurableSet {ω | OK (D ω) p G} :=
  good_measurable D H.hot H.ray (p.valuation K) G

lemma BorelInput.live (H : BorelInput D) (p : Pr K) : MeasurableSet {ω | Live (D ω) p} :=
  (Measurable.exists fun G : Frame I K => measurableSet_setOfPred.mp (H.ok p G)).setOf

lemma BorelInput.weight (H : BorelInput D) (p : Pr K) (x : Ω → I → K) (hx : Measurable x) :
    Measurable fun ω => weight (D ω) p (x ω) := by
  let F : ℕ × (I → K) → ℤ := fun z => (ht (p.valuation K) ((allFrames z.1 : Frame I K).val *ᵥ z.2)).log
  have hf : Measurable F := measurable_of_countable F
  have hi : Measurable fun ω => frameID (OK (D ω) p) := frameID_measurable _ (H.ok p)
  change Measurable (F ∘ (fun ω => (frameID (OK (D ω) p),x ω)))
  exact hf.comp (hi.prodMk hx)

lemma BorelInput.component (H : BorelInput D) (p : Pr K) (g : Ω → Kˣ) (hg : Measurable fun ω => (g ω : K))
    (x y : Ω → I → K) (hx : Measurable x) (hy : Measurable y) : Measurable fun ω => component (D ω) (g ω) (x ω) (y ω) p := by
  have he := (measurable_of_countable fun a : K => localExponent p (unitize a)).comp hg
  simp only [Function.comp_def,unitize_coe] at he
  exact Measurable.ite (H.live p) ((he.add (H.weight p y hy)).sub (H.weight p x hx)) measurable_const

theorem BorelInput.observe (H : BorelInput D) (Hot : Ω → Prop) (hh : MeasurableSet {ω | Hot ω})
    (a b : Ω → Kˣ) (ha : Measurable fun ω => (a ω : K)) (hb : Measurable fun ω => (b ω : K))
    (x y : Ω → I → K) (hx : Measurable x) (hy : Measurable y) (j : Color K) :
    MeasurableSet {ω | observe (Hot ω) (D ω) (a ω) (b ω) (x ω) (y ω) = some j} := by
  simp only [observe_some]
  have hs : Measurable fun ω => (a ω:K)/(b ω:K) :=
    (measurable_of_countable fun z : K × K => z.1/z.2).comp (ha.prodMk hb)
  exact hh.inter (((measurableSet_singleton j.1).preimage hs).inter
    (Measurable.forall fun p : Pr K => measurableSet_setOfPred.mp ((measurableSet_singleton (j.2 p)).preimage (H.component p a ha x y hx hy))).setOf)

end Measurability

end
end Erdos101.AdelicSelector30
