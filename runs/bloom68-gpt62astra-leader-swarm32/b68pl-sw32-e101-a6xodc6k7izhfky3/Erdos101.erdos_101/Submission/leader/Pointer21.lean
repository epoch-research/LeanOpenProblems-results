import Submission.OrbitBase21
import Submission.Frame21
import Submission.PalmLink11

/-! Direct full-law source adapter: stationary rank roots with possibly
arbitrary cold payloads and L¹ hot reciprocal displacement tags. Dropping the
cold steps does not restrict the ambient probability measure. -/
namespace Erdos101.Seed.Ordinal
open Filter ClockChange MeasureTheory MeasurableSpace Function Set
open scoped Classical ENNReal Topology
noncomputable section

namespace Pointer
variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (P : Pointer Ω I μ)

def go (i : I) (b : Bool) (x : Ω) := if x ∈ P.hot then P.read i b x else 0

def recenter (i : I) (b : Bool) (x : Ω) := P.shift (P.go i b x) x

lemma measurable_go (i : I) (b : Bool) : Measurable (P.go i b) := Measurable.ite P.hot_meas (P.measure_read ..) measurable_const

lemma undo (z : Rank) (x : Ω) : P.shift (-z) (P.shift z x) = x := by rw [←P.add,add_neg_cancel,P.zero]

lemma back_tag (i : I) (b : Bool) : ∀ᵐ x ∂μ, P.go i (!b) (P.recenter i b x) = -(P.go i b x) := by
  filter_upwards [P.reciprocal i b] with x h
  by_cases hx : x ∈ P.hot
  · obtain ⟨hh,hd⟩ := h hx; simp [go,recenter,hx,hh,hd]
  · simp [go,recenter,hx,P.zero]

lemma preserves [IsProbabilityMeasure μ] (i : I) (b : Bool) : MeasurePreserving (P.recenter i b) μ μ := by
  have H := PalmCore.jump_palm μ P.shift P.station P.undo Set.univ MeasurableSet.univ (P.go i b) (P.go i (!b))
      (fun z => (P.measurable_go i b) (measurableSet_singleton z)) (fun z => (P.measurable_go i (!b)) (measurableSet_singleton z))
  have h1 : ∀ᵐ x ∂μ, x ∈ (Set.univ:Set Ω) → P.recenter i b x ∈ (Set.univ:Set Ω) ∧ P.go i (!b) (P.recenter i b x) = -(P.go i b x) :=
    (P.back_tag i b).mono (fun x hx _ => ⟨Set.mem_univ _,hx⟩)
  have h2 : ∀ᵐ x ∂μ, x ∈ (Set.univ:Set Ω) → P.recenter i (!b) x ∈ (Set.univ:Set Ω) ∧ P.go i b (P.recenter i (!b) x) = -(P.go i (!b) x) :=
    (P.back_tag i (!b)).mono (fun x hx _ => ⟨Set.mem_univ _, by simpa only [Bool.not_not] using hx⟩)
  change MeasurePreserving (fun x => P.shift (P.go i b x) x) μ μ
  simpa only [recenter,measure_univ,inv_one,Measure.restrict_univ,one_smul] using H h1 h2

lemma inverse (i : I) (b : Bool) : ∀ᵐ x ∂μ, P.recenter i (!b) (P.recenter i b x) = x := by
  filter_upwards [P.back_tag i b] with x hx; change P.shift (P.go i (!b) (P.recenter i b x)) (P.recenter i b x) = x
  rw [hx]; exact P.undo ..

lemma costs (i : I) (p : Rank → ℤ) (hp : ∀ v : Rank, (p v).natAbs ≤ v.1.natAbs + v.2.natAbs) :
    Integrable (fun x => (p (P.go i true x):ℝ)) μ := by
  have h0 := hp 0
  have hm : Measurable (fun x => (p (P.go i true x):ℝ)) := (measurable_of_countable (fun v:Rank => (p v:ℝ))).comp (P.measurable_go ..)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).mpr ((lintegral_mono (g:=fun x => (((P.read i true x).1.natAbs+(P.read i true x).2.natAbs:ℕ):ℝ≥0∞)) ?_).trans_lt (P.finite_sum i))⟩
  intro x; dsimp only; rw [Real.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast,ENNReal.ofReal_natCast,Nat.cast_le]
  unfold go; split_ifs; · exact hp _
  · simp at h0; omega

/-- This concrete chain has all the Birkhoff hypotheses from the actual L¹
rank displacement and a.e. reciprocal bits, without passing to a restricted
Palm law for the pruning argument. -/
def chain [IsProbabilityMeasure μ] : Chain Ω I μ where
  T i := P.recenter i true
  S i := P.recenter i false
  mp i := P.preserves ..
  mp_neg i := P.preserves ..
  inverse i := (P.inverse i false).and (P.inverse i true)
  delta i := P.go i true
  measurable_delta i := P.measurable_go ..
  int_re i := P.costs i Prod.fst (by intro v; omega)
  int_im i := P.costs i Prod.snd (by intro v; omega)

variable [IsProbabilityMeasure μ]

/-- Extract 2D geometry from a single raw one-step coherent rank chart.  The
actual-world primitive input concerns the **displacements only**, not the
identity of shifted probability worlds or any bound on higher returns. -/
def frame {P : Pointer Ω (Fin 4) μ} {x : Ω} {E : Type*} {Row : Fin 4 → Type*}
    (s : E → Rank) (inj : Injective s) (hot : ∀ e, P.shift (s e) x ∈ P.hot)
    (p : Fin 4 → Equiv.Perm E) (r : (i:Fin 4) → E → Row i) (onto : ∀ i, Surjective (r i))
    (same : ∀ i e f, r i e=r i f ↔ (∃ n : ℕ,(p i : E→E)^[n] e=f) ∨ ∃ n : ℕ,(p i : E→E)^[n] f=e)
    (cross : ∀{i j}, i≠j → Injective (fun e => (r i e,r j e))) (order : ∀ i e, stamp i (s e) < stamp i (s (p i e)))
    (next : ∀ i e, s (p i e) = s e+P.read i true (P.shift (s e) x))
    (prev : ∀ i e, s ((p i).symm e) = s e+P.read i false (P.shift (s e) x)) :
    Frame P.chain P.shift x E Row where
  site := s
  inj := inj
  perm := p
  row := r
  surj := onto
  same := same
  cross := cross
  ordered := order
  increment i e := by simpa [chain,go,hot e] using next i e
  up i e := by change P.shift (s (p i e)) x = P.recenter i true (P.shift (s e) x); rw [next,P.add]; simp [recenter,go,hot e]
  down i e := by change P.shift (s ((p i).symm e)) x = P.recenter i false (P.shift (s e) x); rw [prev,P.add]; simp [recenter,go,hot e]

def orbitFrame {P : Pointer Ω (Fin 4) μ} {x : Ω} {E : Type*} {Row : Fin 4 → Type*}
    (O : OrbitBase P x E Row) : Frame P.chain P.shift x E Row :=
  frame O.site O.inj O.hot O.perm O.row O.surj O.same O.cross O.ordered O.next O.prev

end Pointer
end
end Erdos101.Seed.Ordinal
