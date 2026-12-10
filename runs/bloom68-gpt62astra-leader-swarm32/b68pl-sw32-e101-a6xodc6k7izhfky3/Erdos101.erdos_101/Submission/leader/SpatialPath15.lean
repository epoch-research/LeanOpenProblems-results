import Submission.SpanPath15
import Submission.SquareErgodic15

/-! # Spatial weak general position in a connected stationary web of rays

All probabilities and counts refer to the integer rank lattice, not to a putative stationary
straight-line plane. Only local link tests and finite independence flags have to be measurable
and covariant. In particular the vector chart need not be stationary or even measurable. -/

namespace Erdos101.SpatialPath15
open Function Filter Set MeasureTheory Relation Submodule
open Erdos101.SpanPath15 Erdos101.SquareErgodic15
open scoped BigOperators Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def badCount (A : ZAction μ) (B : ℕ → Ω → Prop) (k R : ℕ) (ω : Ω) : ℕ := by
  classical exact ((box 0 R).filter (fun e ↦ B k (A.run e ω))).card

/-- Uniformly vanishing density of rooted bad flags at all lattice scales. Eventual
pointwise absence suffices: even if the original flags are not monotone, their tail ORs are. -/
theorem bad_sites [IsFiniteMeasure μ] (A : ZAction μ) (B : ℕ → Ω → Prop)
    (hm : ∀ k, Measurable (B k)) (ht : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ¬ B k ω) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∀ R : ℕ, 1 ≤ R →
      (badCount A B k R ω : ℝ) ≤ ε*(R:ℝ)^2 := by
  classical
  let U (k : ℕ) := {ω | ∃ j, k ≤ j ∧ B j ω}
  have hu (k : ℕ) : MeasurableSet (U k) := measurableSet_setOfPred.mpr <|
    Measurable.exists fun j ↦ measurable_const.and (hm j)
  let f (k : ℕ) := (U k).indicator (1 : Ω → ℝ)
  have hf (k) : Measurable (f k) := measurable_one.indicator (hu k)
  have hi (k) : Integrable (f k) μ := (integrable_const _).indicator (hu k)
  have hb (k) (ω) : 0 ≤ f k ω ∧ f k ω ≤ 1 := by by_cases h : ω ∈ U k <;> simp [f,h]
  have hmono : Antitone f := by
    intro i j h ω; by_cases hj : ω ∈ U j
    · have hh : ω ∈ U i := by obtain ⟨a,ha,he⟩ := hj; exact ⟨a,h.trans ha,he⟩
      simp [f,hj,hh]
    · simpa [f,hj] using (hb i ω).1
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f k ω) atTop (𝓝 0) := by
    filter_upwards [ht] with ω hw
    rcases eventually_atTop.mp hw with ⟨m,hm'⟩
    apply tendsto_congr' (f₁ := fun _ ↦ (0:ℝ)) ?_ |>.mp tendsto_const_nhds
    filter_upwards [eventually_ge_atTop m] with k hk
    have hU : ω ∉ U k := by rintro ⟨j,hj,hj'⟩; exact hm' j (hk.trans hj) hj'
    simp [f,hU]
  have hc : Tendsto (fun k ↦ ∫ ω, f k ω ∂μ) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ ↦ (0:ℝ))
      (fun _ ↦ (1:ℝ)) (fun k ↦ (hf k).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ .of_forall fun ω ↦ by simpa [Real.norm_eq_abs,abs_of_nonneg (hb k ω).1] using (hb k ω).2) hlim
    simpa using H
  have h := A.centered_uniform_bad_tails f hf hi (fun k x ↦ (hb k x).1) hmono hc
  filter_upwards [h] with ω hω
  intro ε he
  obtain ⟨K,hK⟩ := hω (ε/16) (by positivity)
  refine ⟨K,fun k hk R hR ↦ ?_⟩
  have hbox : box 0 R ⊆ ZAction.catalogue R := by
    intro e hh
    simp only [mem_box,Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add] at hh
    simp only [ZAction.catalogue,Finset.mem_product,Finset.mem_Icc]; omega
  have hh : (badCount A B k R ω : ℝ) ≤ ∑ e ∈ ZAction.catalogue R, f k (A.run e ω) := by
    unfold badCount; rw [Finset.card_filter,Nat.cast_sum]
    apply (Finset.sum_le_sum (f := fun e ↦ ((if B k (A.run e ω) then 1 else 0 : ℕ):ℝ))
      (g := fun e ↦ f k (A.run e ω)) ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hbox (fun i _ _ ↦ (hb k _).1))
    intro i hi'; by_cases hi'' : B k (A.run i ω)
    · have hu' : A.run i ω ∈ U k := ⟨k,le_rfl,hi''⟩; simp [hi'',f,hu']
    · simpa [hi''] using (hb k (A.run i ω)).1
  have hc' := hK k hk R
  rw [ZAction.centeredAverage,div_lt_iff₀ (by positivity)] at hc'
  apply hh.trans (hc'.le.trans ?_)
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h2 : (R:ℝ)+1 ≤ 2*(R:ℝ) := by linarith
  have hsq : ((R:ℝ)+1)^2 ≤ (2*(R:ℝ))^2 := pow_le_pow_left₀ (by positivity) h2 2
  push_cast; nlinarith [mul_nonneg he.le (sub_nonneg.mpr hsq)]

variable {I K : Type*} [Fintype I] [DivisionRing K] {L : Ω → Type*} {d : ℕ}
abbrev Site := ℤ × ℤ

/-- A single chart may vary arbitrarily with the sampled world. The finite-dimensional
source and the slots are fixed; the label type is allowed to change. -/
structure Model (Ω K I : Type*) (L : Ω → Type*) (d : ℕ) where
  hot : Ω → Site → Prop
  row : (ω : Ω) → Site → I → L ω
  q : (ω : Ω) → L ω → (Fin d → K)

namespace Model
variable (C : Model Ω K I L d)

abbrev Live (ω : Ω) := {e : Site // C.hot ω e}
def web (ω : Ω) : SpanPath15.Web (C.Live ω) (L ω) I where
  site e := e.1
  row e := C.row ω e.1

def linked (ω : Ω) (u v : Site) : Prop := ∃ i j, C.row ω u i = C.row ω v j

def clipped (ω : Ω) (x : Site) (k : ℕ) (u v : Site) : Prop :=
  C.hot ω u ∧ C.hot ω v ∧ u ∈ box x k ∧ v ∈ box x k ∧ C.linked ω u v

def basis (ω : Ω) (a : Fin d → Site × I) : Prop :=
  (∀ j, C.hot ω (a j).1) ∧ LinearIndependent K (fun j ↦ C.q ω (C.row ω (a j).1 (a j).2))

def localTest (ω : Ω) (e : Site) (k : ℕ) : Prop := ∃ a : Fin d → Site × I,
  (∀ j, ReflTransGen (C.clipped ω e k) e (a j).1) ∧ C.basis ω a

def bad (ω : Ω) (e : Site) (k : ℕ) : Prop := C.hot ω e ∧ ¬ C.localTest ω e k

/-- Ambient lattice reachability and reachability in the active finite-radius web agree. -/
lemma local_path (ω : Ω) (x y : C.Live ω) (k : ℕ) :
    ReflTransGen (C.clipped ω x.1 k) x.1 y.1 ↔ (C.web ω).localReach x k y := by
  constructor
  · intro h
    have aux (u : Site) (hr : ReflTransGen (C.clipped ω x.1 k) x.1 u) :
        ∃ hu : C.hot ω u, (C.web ω).localReach x k ⟨u,hu⟩ := by
      induction hr with
      | refl => exact ⟨x.2,.refl⟩
      | tail _ h ih => obtain ⟨ha,hr⟩ := ih; exact ⟨h.2.1,hr.tail h.2.2⟩
    obtain ⟨_,hy⟩ := aux y.1 h; exact hy
  · exact ReflTransGen.lift (r := (C.web ω).linkAt x k) (p := C.clipped ω x.1 k) Subtype.val (fun u v h ↦ ⟨u.2,v.2,h⟩) x y

lemma test_iff (ω : Ω) (e : C.Live ω) (k : ℕ) :
    C.localTest ω e k ↔ (C.web ω).certified K (C.q ω) e k := by
  rw [(C.web ω).certified_iff,Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  constructor
  · rintro ⟨a,hp,ha,hi⟩
    refine ⟨fun i ↦ (⟨(a i).1,ha i⟩,(a i).2),fun j ↦ (C.local_path ..).mp (hp j),hi⟩
  · rintro ⟨a,hp,hi⟩
    exact ⟨fun i ↦ ((a i).1.1,(a i).2),fun j ↦ (C.local_path ω e (a j).1 k).mpr (hp j),
      fun i ↦ (a i).1.2,hi⟩

/-- Primitive measurable inputs: only occupancy, links, and finite rank flags (restricted
to actually occupied tuples) are required; not measurability of the chart map. -/
structure MeasTests : Prop where
  hot : ∀ i, Measurable (fun ω ↦ C.hot ω i)
  linked : ∀ i j, Measurable (fun ω ↦ C.linked ω i j)
  basis : ∀ a, Measurable (fun ω ↦ C.basis ω a)

lemma bad_meas (H : C.MeasTests) (e : Site) (k : ℕ) : Measurable (C.bad · e k) := by
  apply (H.hot e).and; apply Measurable.not
  apply measurableSet_setOfPred.mp; apply SpanPath15.measurable_certificate
  · intro i j; apply measurableSet_setOfPred.mpr
    exact (H.hot _).and ((H.hot _).and (measurable_const.and (measurable_const.and (H.linked _ _))))
  · intro a; exact measurableSet_setOfPred.mpr (H.basis a)

private theorem box_shift (g e x : Site) (k : ℕ) : g+x ∈ box (g+e) k ↔ x ∈ box e k := by
  simp only [mem_box,Prod.fst_add,Prod.snd_add]; omega

/-- Covariance of only the primitive local tests, with no choice from the chart bundle. -/
structure Covariant (g : Site) (ω w : Ω) : Prop where
  hot : ∀ i, C.hot w i ↔ C.hot ω (g+i)
  linked : ∀ i j, C.linked w i j ↔ C.linked ω (g+i) (g+j)
  basis : ∀ a, C.basis w a ↔ C.basis ω (fun j ↦ (g+(a j).1,(a j).2))

lemma transport_clipped (g : Site) (ω w : Ω) (h : C.Covariant g ω w) (e u v : Site) (k : ℕ) :
    C.clipped w e k u v ↔ C.clipped ω (g+e) k (g+u) (g+v) := by
  simp only [clipped,h.hot,h.linked,box_shift]

lemma transport_test (g : Site) (ω w : Ω) (h : C.Covariant g ω w) (e : Site) (k : ℕ) :
    C.localTest w e k ↔ C.localTest ω (g+e) k := by
  have fwd := ReflTransGen.lift (fun x : Site ↦ g+x)
    (fun x y hh ↦ (C.transport_clipped g ω w h e x y k).mp hh)
  have bwd := ReflTransGen.lift (fun x : Site ↦ -g+x)
    (r := C.clipped ω (g+e) k) (p := C.clipped w e k) (fun x y hh ↦
      (C.transport_clipped g ω w h e (-g+x) (-g+y) k).mpr (by simpa using hh))
  constructor
  · rintro ⟨a,hp,hb⟩; exact ⟨fun j ↦ (g+(a j).1,(a j).2),fun j ↦ fwd _ _ (hp j),(h.basis a).mp hb⟩
  · rintro ⟨a,hp,hb⟩; let b := fun j : Fin d ↦ (-g+(a j).1,(a j).2)
    have hd : C.basis w b := (h.basis b).mpr (by simpa only [b,add_neg_cancel_left,Prod.eta] using hb)
    exact ⟨b,fun j ↦ by simpa only [Function.onFun,neg_add_cancel_left,b] using bwd _ _ (hp j),hd⟩

lemma transport_bad (g : Site) (ω w : Ω) (h : C.Covariant g ω w) (e : Site) (k : ℕ) :
    C.bad w e k ↔ C.bad ω (g+e) k := by simp only [bad,h.hot,C.transport_test g ω w h]

/-- Number of certified and mixed events is counted in *the same* web as in f347. -/
def patch (ω : Ω) (R : ℕ) : Finset (C.Live ω) := by classical exact (box 0 R).subtype (C.hot ω)
@[simp] lemma mem_patch {ω R} (e : C.Live ω) : e ∈ C.patch ω R ↔ e.1 ∈ box 0 R := by classical simp [patch]

/-- Failure mass from the actual connectedness/spanning hypotheses. -/
theorem failures [IsFiniteMeasure μ] (A : ZAction μ) (hm : C.MeasTests)
    (hc : ∀ g, ∀ᵐ ω ∂μ, C.Covariant g ω (A.run g ω))
    (hg : ∀ᵐ ω ∂μ, ∀ x y, ReflTransGen (C.web ω).linked x y)
    (hs : ∀ᵐ ω ∂μ, span K {v | ∃ y : C.Live ω, ∃ j, C.q ω ((C.web ω).row y j) = v} = ⊤) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ᶠ R in atTop,
      (((C.web ω).failures (K := K) (C.q ω) k (C.patch ω R)).card : ℝ) ≤ ε*(R:ℝ)^2 := by
  classical
  let B := fun k ω ↦ C.bad ω 0 k
  have he : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ¬ B k ω := by
    filter_upwards [hg,hs] with ω hw hv
    by_cases h0 : C.hot ω 0
    · let e : C.Live ω := ⟨0,h0⟩
      obtain ⟨k,hcert⟩ := (C.web ω).exists_certified (C.q ω) e (hw e) hv
      filter_upwards [eventually_ge_atTop k] with ℓ hℓ
      exact fun hb ↦ hb.2 ((C.test_iff ω e ℓ).mpr ((C.web ω).cert_mono _ e hℓ hcert))
    · exact .of_forall (fun _ hb ↦ h0 hb.1)
  have ht := bad_sites A B (fun k ↦ C.bad_meas hm _ _) he
  filter_upwards [ht,ae_all_iff.mpr hc] with ω hw hshift
  intro ε hε; obtain ⟨k,hk⟩ := hw ε hε; refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hR
  refine le_trans ?_ (hk k le_rfl R hR)
  apply Nat.cast_le.mpr
  let F := (C.web ω).failures (K := K) (C.q ω) k (C.patch ω R)
  rw [← Finset.card_image_of_injective F Subtype.val_injective]
  apply Finset.card_le_card
  rintro x hx; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨he,hn⟩ := Finset.mem_filter.mp he
  refine Finset.mem_filter.mpr ⟨(C.mem_patch e).mp he,?_⟩
  have hh : C.bad ω e.1 k := ⟨e.2,fun ht ↦ hn ((C.test_iff ω e k).mp ht)⟩
  exact (C.transport_bad e.1 ω _ (hshift e.1) 0 k).mpr (by simpa using hh)

/-- Stationary connected full-span web with uniformly sparse mixed marks is in weak general
position, measured in incidences. Both hypotheses and output are on the actual finite patches;
`S` is allowed to vary with radius and with the entire realization. -/
theorem position [IsFiniteMeasure μ] (A : ZAction μ) (hm : C.MeasTests)
    (hc : ∀ g, ∀ᵐ ω ∂μ, C.Covariant g ω (A.run g ω))
    (hg : ∀ᵐ ω ∂μ, ∀ x y, ReflTransGen (C.web ω).linked x y)
    (hs : ∀ᵐ ω ∂μ, span K {v | ∃ y : C.Live ω, ∃ j, C.q ω ((C.web ω).row y j) = v} = ⊤)
    (hmix : ∀ᵐ ω ∂μ, ∀ t : ℝ, 0 < t → ∀ᶠ R in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      (((C.web ω).mixedSet (C.q ω) S (C.patch ω R)).card : ℝ) ≤ t*(R:ℝ)^2) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      ((C.web ω).incidence (C.q ω) S (C.patch ω R):ℝ) ≤ ε*(R:ℝ)^2 := by
  filter_upwards [C.failures A hm hc hg hs,hmix] with ω hf hM
  apply (C.web ω).weak_general_position Subtype.val_injective _ (C.patch ω) (fun k R ↦ C.patch ω (R+k)) _ hf
  · intro k t ht
    rcases eventually_atTop.mp (hM (t/4) (by positivity)) with ⟨N,hN⟩
    filter_upwards [eventually_ge_atTop (max N k)] with R hR
    intro S hS; have hh := hN (R+k) (by omega) S hS
    apply hh.trans; have hle : ((R+k:ℕ):ℝ) ≤ 2*(R:ℝ) := by exact_mod_cast (show R+k ≤ 2*R by omega)
    have he := pow_le_pow_left₀ (by positivity) hle 2
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr he)]
  · intro k R x hx y hy
    exact (C.mem_patch _).mpr (box_comp ((C.mem_patch _).mp hx) hy)


/-- Borel flags from ordinary coordinates in a fixed countable field. Literal label equality
need not be measurable *as a map into* any single label space. -/
theorem tests_of_coordinates [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
    (hh : ∀ i, Measurable (fun ω ↦ C.hot ω i))
    (hr : ∀ x i y j, Measurable (fun ω ↦ C.row ω x i = C.row ω y j))
    (hq : ∀ x i, Measurable (fun ω ↦ C.q ω (C.row ω x i))) : C.MeasTests where
  hot := hh
  linked x y := Measurable.exists fun i ↦ Measurable.exists fun j ↦ hr x i y j
  basis a := by
    apply (Measurable.forall fun j ↦ hh (a j).1).and
    let proj : Ω → (Fin d → Fin d → K) := fun x j ↦ C.q x (C.row x (a j).1 (a j).2)
    have hp : Measurable proj := measurable_pi_iff.mpr fun j ↦ hq (a j).1 (a j).2
    change Measurable ((fun v : Fin d → Fin d → K ↦ LinearIndependent K v) ∘ proj)
    exact Measurable.of_discrete.comp hp

/-- Genuine rechart certificate producing the covariance flag required in `.position`: one
linear equivalence and any set of unary unit rescalings on the ACTIVE columns. -/
theorem covariant_of_rechart (g : Site) (ω w : Ω)
    (hh : ∀ i, C.hot w i ↔ C.hot ω (g+i))
    (hl : ∀ i j, C.linked w i j ↔ C.linked ω (g+i) (g+j))
    (T : (Fin d → K) ≃ₗ[K] (Fin d → K)) (s : Site → I → Kˣ)
    (hq : ∀ x, C.hot w x → ∀ i, C.q w (C.row w x i) = s x i • T (C.q ω (C.row ω (g+x) i))) :
    C.Covariant g ω w := by
  refine ⟨hh,hl,fun a ↦ ?_⟩
  unfold basis
  have he : (∀ j, C.hot w (a j).1) ↔ (∀ j, C.hot ω (g+(a j).1)) := forall_congr' fun j ↦ hh _
  apply iff_of_eq; rw [← propext he]; apply propext; apply and_congr_right; intro h
  let v (j : Fin d) := C.q ω (C.row ω (g+(a j).1) (a j).2)
  let t (j : Fin d) := s (a j).1 (a j).2
  have e : (fun j ↦ C.q w (C.row w (a j).1 (a j).2)) = t • (T ∘ v) := funext fun j ↦ hq _ (h j) _
  rw [e,LinearIndependent.units_smul_iff]; exact T.toLinearMap.linearIndependent_iff (by simp)

/-- A saturated component selection is still connected *using only retained marks*. In
particular old paths do not require hopping through omitted components of the old web. -/
lemma connected_of_saturated (ω : Ω) (old : Site → Prop)
    (hs : ∀ x, C.hot ω x → ∀ y, C.hot ω y ↔ old y ∧
      ReflTransGen (fun u v ↦ old u ∧ old v ∧ C.linked ω u v) x y) :
    ∀ x y, ReflTransGen (C.web ω).linked x y := by
  intro x y
  have H := ((hs x x.2 y).mp y.2).2
  let r := fun u v ↦ old u ∧ old v ∧ C.linked ω u v
  have aux {z} (h : ReflTransGen r x.1 z) : ∃ h' : C.hot ω z, ReflTransGen (C.web ω).linked x ⟨z,h'⟩ := by
    induction h with
    | refl => exact ⟨x.2,.refl⟩
    | @tail u v h h' ih =>
      obtain ⟨hu,hp⟩ := ih
      exact ⟨((hs x x.2 v)).mpr ⟨h'.2.1,h.tail h'⟩,hp.tail h'.2.2⟩
  obtain ⟨_,hy⟩ := aux H; exact hy

/-- Finite-dimensional linear charts over a countable field have only countably many
true subspaces. This remains valid without any bound on the number of named components. -/
lemma countable_subspaces [Countable K] (d : ℕ) : Countable (Submodule K (Fin d → K)) := by
  have h : Surjective (fun u : Finset (Fin d → K) ↦ span K (u : Set (Fin d → K))) := fun S ↦ IsNoetherian.noetherian S
  exact h.countable

open Classical in
lemma incidence_eq (ω : Ω) (R : ℕ) (S : Submodule K (Fin d → K)) :
    (C.web ω).incidence (C.q ω) S (C.patch ω R) = ∑ e ∈ box 0 R,
      (if C.hot ω e then ∑ j : I, (if C.q ω (C.row ω e j) ∈ S then 1 else 0) else 0 : ℕ) := by
  classical
  unfold SpanPath15.Web.incidence patch
  simp only [Finset.card_filter]
  let count (e : Site) := ∑ j : I, (if C.q ω (C.row ω e j) ∈ S then 1 else 0 : ℕ)
  exact (Finset.sum_subtype_eq_sum_filter (p := C.hot ω) (s := box 0 R) count).trans (Finset.sum_filter _ _)

lemma incidence_meas [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
    (hh : ∀ i, Measurable (fun ω ↦ C.hot ω i)) (hq : ∀ x i, Measurable (fun ω ↦ C.q ω (C.row ω x i)))
    (R : ℕ) (S : Submodule K (Fin d → K)) :
    Measurable (fun ω ↦ (C.web ω).incidence (C.q ω) S (C.patch ω R)) := by
  classical
  simp only [C.incidence_eq]; apply Finset.measurable_fun_sum; intro e _
  apply Measurable.ite (measurableSet_setOfPred.mpr (hh _)) _ measurable_const
  apply Finset.measurable_fun_sum; intro j _
  exact Measurable.ite ((MeasurableSet.of_discrete : MeasurableSet (S : Set (Fin d → K))).preimage (hq e j)) measurable_const measurable_const

/-- A uniform true incidence bound at the origin implies the same finite-window bound at
almost every translate in a typical large sample, with simultaneous control of ALL large
local-window sizes and ALL spatial sampling radii. The chart at each reroot is permitted
to use different homogeneous representatives. -/
theorem typical_local_windows [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
    [IsFiniteMeasure μ] (A : ZAction μ)
    (hh : ∀ i, Measurable (fun ω ↦ C.hot ω i)) (hq : ∀ x i, Measurable (fun ω ↦ C.q ω (C.row ω x i)))
    (u : ℝ) (hwgp : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      ((C.web ω).incidence (C.q ω) S (C.patch ω k):ℝ) ≤ u*(k:ℝ)^2) :
    let bad := fun (k : ℕ) (ω : Ω) ↦ ∃ S : Submodule K (Fin d → K), S ≠ ⊤ ∧
      u*(k:ℝ)^2 < ((C.web ω).incidence (C.q ω) S (C.patch ω k):ℝ)
    ∀ᵐ ω ∂μ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ k ≥ N, ∀ R : ℕ, 1 ≤ R →
      (badCount A bad k R ω : ℝ) ≤ δ*(R:ℝ)^2 := by
  classical
  let _ := countable_subspaces (K := K) d
  apply bad_sites A
  · intro k; apply Measurable.exists; intro S; apply measurable_const.and
    apply measurableSet_setOfPred.mp; exact measurableSet_lt measurable_const ((Measurable.of_discrete : Measurable ((↑) : ℕ → ℝ)).comp (C.incidence_meas hh hq k S))
  · filter_upwards [hwgp] with ω hω
    filter_upwards [hω] with k hk
    rintro ⟨S,hS,ht⟩; exact (not_lt_of_ge (hk S hS)) ht

end Model

end
end Erdos101.SpatialPath15
