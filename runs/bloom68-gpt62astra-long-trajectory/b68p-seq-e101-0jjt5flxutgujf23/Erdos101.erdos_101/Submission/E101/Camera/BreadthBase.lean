import Submission.E101.Camera.ChartChange
import Submission.E101.Stationary.Keep
import Submission.E101.Process.Mask
import Submission.E101.Linear.BundleErgodic

/-! # Public ray readings used by the breadth argument

The chart need only transport rays a.e.; no law for a version of the matrix
on exceptional points is needed. Dead flags have no significance. The
ambient chart may be larger than the span after thinning. -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Module Submodule Function
open scoped Classical
noncomputable section

abbrev Flat (k : Subfield ℝ) (m : ℕ) := Submodule k (V k m)
variable {k : Subfield ℝ} {m : ℕ}

instance flatCountable [Countable k] : Countable (Flat k m) := by
  apply Surjective.countable (f := fun s : Finset (V k m) => span k (s : Set (V k m)))
  intro S
  obtain ⟨s,_,_,h,_⟩ := exists_finset_span_eq_linearIndepOn k (S : Set (V k m))
  exact ⟨s,h.trans (span_eq S)⟩

-- Only used for *selection*, never for compactness or weak convergence.
scoped instance flatMeas : MeasurableSpace (Flat k m) := ⊤
scoped instance : DiscreteMeasurableSpace (Flat k m) := ⟨fun _ => trivial⟩

abbrev pencil (q : Flag → V k m) (p : Cell) := span k (Set.range fun a : Role => q (p,a))

def rowSpan (q : Flag → V k m) (b : Keep.Bits) (J : Finset Role) : Flat k m :=
  span k {v | ∃ p, b p = true ∧ ∃ a ∈ J, q (p,a) = v}

theorem rowSpan_le {q : Flag → V k m} {b : Keep.Bits} {J : Finset Role} {S : Flat k m} :
    rowSpan q b J ≤ S ↔ ∀ p, b p = true → ∀ a ∈ J, q (p,a) ∈ S := by
  rw [rowSpan,span_le]; exact ⟨fun h p hp a ha => h ⟨p,hp,a,ha,rfl⟩,fun h _ ⟨p,hp,a,ha,e⟩ => e ▸ h p hp a ha⟩

theorem mem_rowSpan {q : Flag → V k m} {b : Keep.Bits} {J : Finset Role} {p : Cell} (hp : b p = true) {a : Role} (ha : a ∈ J) :
    q (p,a) ∈ rowSpan q b J := rowSpan_le.mp le_rfl p hp a ha

/-- A whole-patch incidence lift is one way to read pair uniqueness without
making any transversality assumption for unmarked pencils. -/
theorem eq_of_two {x : Code} (lift : PatchLiftable x) {p t : Cell} (hp : x.live p = true) (ht : x.live t = true)
    {a b c d : Role} (ab : a ≠ b) (hac : x.same (p,a) (t,c) = true) (hbd : x.same (p,b) (t,d) = true) : p = t := by
  let P : Finset Cell := {p,t}
  have hP (s) (hs : s ∈ P) : x.live s = true := by rcases Finset.mem_insert.mp hs with rfl | h; exact hp; exact (Finset.mem_singleton.mp h).symm ▸ ht
  let u : P := ⟨p,Finset.mem_insert_self ..⟩
  let v : P := ⟨t,by simp [P]⟩
  obtain ⟨L⟩ := lift P hP 1 zero_lt_one
  exact congrArg Subtype.val (L.D.eq_of_two ab ((L.same_iff u v a c).1 hac) ((L.same_iff u v b d).1 hbd))


variable {Ω : Type} [MeasurableSpace Ω] [Countable k]

theorem measurable_rowSpan {q : Ω → Flag → V k m} (mq : ∀ i, Measurable fun z => q z i)
    {b : Ω → Keep.Bits} (mb : Measurable b) (J : Finset Role) : Measurable fun z => rowSpan (q z) (b z) J := by
  have ml (S : Flat k m) : Measurable fun z => rowSpan (q z) (b z) J ≤ S := by
    simp only [rowSpan_le]; exact .forall fun p => (((measurable_pi_apply p).comp mb).eq_const true).imp
      (.forall fun a => measurable_const.imp ((measurable_of_countable (fun v : V k m => v ∈ S)).comp (mq (p,a))))
  apply measurable_to_countable'; intro S
  have e : {z | rowSpan (q z) (b z) J = S} = {z | ∀ T : Flat k m, rowSpan (q z) (b z) J ≤ T ↔ S ≤ T} := by
    ext z; exact ⟨fun h T => by rw [show rowSpan (q z) (b z) J = S from h],fun h => le_antisymm ((h S).2 le_rfl) ((h _).1 le_rfl)⟩
  change MeasurableSet {z | rowSpan (q z) (b z) J = S}
  rw [e]; exact (Measurable.forall fun T => (ml T).iff measurable_const).setOf

variable [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}

/-- Minimal incidence interface. `centers` is injectivity on *marked supporting
pencils*, not just injectivity of wire names. No independent role samples.
Neither the representatives nor any basis has to move strictly. -/
structure Model (k : Subfield ℝ) (m : ℕ) {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω]
    (μ : Measure Ω) (gap : ℝ) (X : Ω → Code) where
  drawing : IsDrawing μ gap X
  q : Ω → Flag → V k m
  read (i : Flag) : Measurable fun z => q z i
  move : Cell → Ω → V k m ≃ₗ[k] V k m
  measurable_move (g : Cell) : @Measurable _ _ _ ⊤ (move g)
  transport (g : Cell) : ∀ᵐ z ∂μ, ∀ i : Flag, RayEq (q (g +ᵥ z) i) (move g z (q z (Code.moveFlag g i)))
  names : ∀ᵐ z ∂μ, ∀ i j : Flag, (X z).live i.1 = true → (X z).live j.1 = true →
    (RayEq (q z i) (q z j) ↔ (X z).same i j = true)
  pairs : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → ∀ a b : Role, a ≠ b →
    LinearIndependent k ![q z (p,a),q z (p,b)] ∧ pencil (q z) p = span k (Set.range ![q z (p,a),q z (p,b)])
  centers : ∀ᵐ z ∂μ, ∀ p t, (X z).live p = true → (X z).live t = true → pencil (q z) p = pencil (q z) t → p = t

variable (M : Model k m μ gap X)

abbrev Model.carrier (z : Ω) := rowSpan (M.q z) (X z).live Finset.univ

include M in
omit [Countable k] in
theorem Model.measurable_live : Measurable (fun z => (X z).live) := measurable_pi_lambda _ fun p =>
  (Code.continuous_live p).measurable.comp M.drawing.measurable

theorem Model.measurable_carrier : Measurable M.carrier := measurable_rowSpan M.read M.measurable_live _

omit [Countable k] in
theorem ray_mem_iff {v w : V k m} (h : RayEq v w) (S : Flat k m) : v ∈ S ↔ w ∈ S := by
  obtain ⟨c,rfl⟩ := h; exact S.smul_mem_iff c.ne_zero

omit [Countable k] in
theorem rowSpan_move {q q' : Flag → V k m} {g : Cell} (T : V k m ≃ₗ[k] V k m)
    (hq : ∀ i, RayEq (q' i) (T (q (Code.moveFlag g i)))) (b : Keep.Bits) (J : Finset Role) :
    rowSpan q' (Keep.shift g b) J = (rowSpan q b J).map T.toLinearMap := by
  apply le_antisymm
  · apply rowSpan_le.mpr; intro p hp a ha
    exact (ray_mem_iff (hq (p,a)) _).2 ⟨_,mem_rowSpan (q := q) (b := b) (p := g+p) hp ha,rfl⟩
  · apply Submodule.map_le_iff_le_comap.mpr; apply rowSpan_le.mpr; intro p hp a ha
    have hy : Keep.shift g b (-g+p) = true := by simpa [Keep.shift] using hp
    have h := (ray_mem_iff (hq (-g+p,a)) _).1 (mem_rowSpan (q := q') hy ha)
    simpa [Code.moveFlag] using h

omit [Countable k] in
theorem Model.carrier_move (g : Cell) : ∀ᵐ z ∂μ, M.carrier (g +ᵥ z) = (M.carrier z).map (M.move g z).toLinearMap := by
  filter_upwards [M.transport g,M.drawing.equivariant g] with z hz hx
  unfold Model.carrier; rw [hx]; exact rowSpan_move (q := M.q z) (q' := M.q (g +ᵥ z)) (g := g) (M.move g z) hz (X z).live Finset.univ

/-- Probability of a Borel row predicate at the root is an activity score. -/
def mark (P : Ω → Cell → Prop) (z : Ω) : Keep.Bits := fun p => decide (P z p)

omit [MeasurableSpace Ω] [AddAction Cell Ω] in
@[simp] theorem mark_read {P : Ω → Cell → Prop} {z : Ω} {p : Cell} : mark P z p = true ↔ P z p := by simp [mark]
omit [AddAction Cell Ω] in
theorem measurable_mark {P : Ω → Cell → Prop} (h : ∀ p, Measurable fun z => P z p) : Measurable (mark P) :=
  measurable_pi_lambda _ fun p => Measurable.ite (h p).setOf measurable_const measurable_const

end
end E101.Camera.Breadth
