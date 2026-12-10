import Submission.Pointer21
import Submission.MaxBase21

/-! Single assembled implication, from the probability law, true orbit
rows, and one retained-cut event to rank-window recovery on almost every
world. Labels on the retained chart are precisely the represented sigma
row classes of the ORIGINAL occupied rows. -/
namespace Erdos101.Seed.Ordinal
open Filter ClockChange MeasureTheory MeasurableSpace Function Set
open scoped Classical ENNReal Topology
noncomputable section

lemma bit_eq_indicator {Ω : Type*} (K : Set Ω) : bit K = K.indicator (1:Ω→ℝ) := by
  ext x; by_cases h : x ∈ K <;> simp [bit,h]

lemma Chain.rate_eq {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : Chain Ω I μ) (K : Set Ω) (i : I) :
    C.rate K i = μ[K.indicator (1:Ω→ℝ) | invariants (C.T i)] := by rw [Chain.rate,bit_eq_indicator]; rfl

namespace Frame
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {C : Chain Ω (Fin 4) μ}
variable {shift : Rank → Ω → Ω} {x : Ω} {E : Type*} {Row : Fin 4 → Type*} (M : Frame C shift x E Row)

/-- The four retained row labels can be fed directly to `SeedCoords12` and
other finite-window consumers. -/
def occurs {K : Set E} (a : K × Fin 4) : Subtype (M.web.Retained K) :=
  ⟨M.name a.1 a.2, a.1, a.1.property, (M.name_mem ..).mpr rfl⟩

lemma occurs_same {K : Set E} (a b : K × Fin 4) : M.occurs a = M.occurs b ↔ M.name a.1 a.2 = M.name b.1 b.2 :=
  ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩

lemma occurs_onto (K : Set E) : Surjective (M.occurs (K:=K)) := by
  rintro ⟨l,⟨e,he,hl⟩⟩; let a : K := ⟨e,he⟩
  refine ⟨(a,l.1),Subtype.ext ?_⟩; obtain ⟨i,v⟩ := l
  change Sigma.mk i (M.row i e) = Sigma.mk i v; exact congrArg (Sigma.mk i) ((M.name_mem ..).mp hl).symm

lemma occurs_listed {K : Set E} (D : M.web.Keep K) (l : Subtype (M.web.Retained K)) (e : K) :
    l ∈ D.web.rows e ↔ ∃i, M.occurs (e,i)=l := by
  rw [D.web_rows]; constructor
  · intro hl; refine ⟨l.val.1, Subtype.ext ?_⟩
    obtain ⟨⟨i,b⟩,hb⟩ := l; change M.name (e:E) i = ⟨i,b⟩; exact congrArg (Sigma.mk i) ((M.name_mem ..).mp hl).symm
  · rintro ⟨i,rfl⟩; exact (M.name_mem ..).mpr rfl

/-- Deterministic quadratic event count. No stationarity or finite moments
of the APPROXIMATE row lengths are needed. -/
lemma card_disk {R : ℝ} (hR : 1 ≤ R) : ((M.web.inside R).card:ℝ) ≤ 36*R^2 := by
  let n := ⌈R⌉₊
  have hm := Nat.le_ceil R
  have hc : (M.web.inside R).card ≤ (tile n).card := by
    refine Finset.card_le_card_of_injOn M.site ?_ M.inj.injOn
    intro e he; apply lattice_mem_tile; exact ((M.mem_disk R e).mp he).trans hm
  have span : (Finset.Icc (-(n:ℤ)-1) (n:ℤ)).card = 2*n+2 := by
    rw [Int.card_Icc]; omega
  have htc : (tile n).card = (2*n+2)*(2*n+2) := by rw [tile, Finset.card_product,span]
  have h : (n:ℝ) ≤ R+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ R)).le
  have htcle : ((M.web.inside R).card:ℝ) ≤ (2*(n:ℝ)+2)^2 := by
    rw [htc] at hc
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,sq] using Nat.cast_le (α:=ℝ).mpr hc
  exact htcle.trans ((sq_le_sq' (by linarith [Nat.cast_nonneg (α:=ℝ) n]) (by linarith) : (2*(n:ℝ)+2)^2 ≤ (6*R)^2).trans_eq (by ring))

lemma kept_count {K : Set E} (D : M.web.Keep K) {R : ℝ} (hR : 1 ≤ R) : ((D.web.inside R).card:ℝ) ≤ 36*R^2 := by
  have h : (D.web.inside R).card ≤ (M.web.inside R).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun e he => Finset.mem_subtype.mp he) Subtype.val_injective.injOn
  exact (Nat.cast_le.mpr h).trans (M.card_disk hR)

end Frame

namespace Pointer
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (P : Pointer Ω (Fin 4) μ)

/-- The `PalmCore11` and `Drift7` output restricted to its root event.
Two amplitude caps `angle`/`speed` are uniform only ON the pruned event. -/
structure Cut (K : Set Ω) where
  measurable : MeasurableSet K
  θ : ℝ
  U : ℝ
  ρ : ℝ
  θpos : 0 < θ
  Ularge : 1 ≤ U
  ρpos : 0 < ρ
  ρle : ρ ≤ 1
  bounds : ∀ᵐ y ∂μ, y ∈ K → ∀ i, ρ ≤ P.chain.rate K i y ∧ ‖P.chain.velocity i y‖ ≤ U
  angles : ∀ᵐ y ∂μ, y ∈ K → ∀ i j, i ≠ j → θ*‖P.chain.velocity i y‖^2*‖P.chain.velocity j y‖^2 ≤
    wedge (P.chain.velocity i y) (P.chain.velocity j y)^2

/-- A single fixed-world retained web, including the marked raw subtypes to
which the finite-generation and countable-coordinate-mask conclusions apply. -/
structure Ready {K : Set Ω} (U : P.Cut K) {x : Ω} {E : Type*} {Row : Fin 4 → Type*} (O : OrbitBase P x E Row) where
  data : (orbitFrame O).web.Keep ((orbitFrame O).mask K)
  parameters : data.web.Params
  tails : data.web.Tails parameters.ε

namespace Ready
variable {P} {K : Set Ω} {U : P.Cut K} {x : Ω} {E : Type*} {Row : Fin 4 → Type*} {O : OrbitBase P x E Row} (A : P.Ready U O)

theorem telescope : Nonempty (Telescope (fun l e => l ∈ A.data.web.rows e)) := A.data.web.has_telescope A.parameters A.tails

theorem simple : PairLinear (fun l e => l ∈ A.data.web.rows e) := A.data.original_pair (orbitFrame O).pair

lemma occupancy : ∀ᶠ R : ℝ in atTop, ((A.data.web.inside R).card:ℝ) ≤ 36*R^2 :=
  (eventually_ge_atTop (1:ℝ)).mono (fun _ => (orbitFrame O).kept_count A.data)

end Ready

/-- CORE SOURCE THEOREM: the same almost-everywhere set of worlds works for
all concrete coherent decoder data at that world. `MaxBounds` is furnished
by the genuine Z² and 1D maximal theorems; unlike slot displacements, it
requires no primaries or orbit measurable labels. -/
theorem ae_ready (M : MaxBounds μ P.shift) {K : Set Ω} (U : P.Cut K) :
    ∀ᵐ x ∂μ, ∀ {E : Type*} {Row : Fin 4 → Type*} (O : OrbitBase P x E Row), Nonempty (P.Ready U O) := by
  let C := P.chain
  have hp : ∀ᵐ y ∂μ, y ∈ K → ∀ i, 0 < C.rate K i y := U.bounds.mono (fun y hy h i => U.ρpos.trans_le (hy h i).1)
  have ha := C.ae_approx U.measurable hp
  have hs : Probe.Law μ (Probe.gridMean P.shift) := M.grid
  have hT (i : Fin 4) : Probe.Law μ (fun f r => birkhoffAverage ℝ (C.T i) f (r+1)) := M.leaf _ (C.mp i)
  have hS (i : Fin 4) : Probe.Law μ (fun f r => birkhoffAverage ℝ (C.S i) f (r+1)) := M.leaf _ (C.mp_neg i)
  have hh := (C.probe U.measurable).ae_all P.station hs hT hS ha
  have ht {p : Ω → Prop} (h : ∀ᵐ y ∂μ, p y) : ∀ᵐ x ∂μ, ∀ z, p (P.shift z x) := ae_all_iff.mpr (fun z => (P.station z).quasiMeasurePreserving.ae h)
  filter_upwards [hh,ht U.bounds,ht U.angles] with x hx h0 h1 E Row O
  let W := orbitFrame O
  let a := (hx 1 one_pos).approx
  let Q := W.params U.measurable a U.θpos U.Ularge U.ρpos U.ρle (fun e he => h0 (W.site e) he) (fun e he => h1 (W.site e) he)
  exact ⟨⟨W.kept U.measurable a,Q,(W.seeded a Q hx).1⟩⟩

end Pointer
end
end Erdos101.Seed.Ordinal
