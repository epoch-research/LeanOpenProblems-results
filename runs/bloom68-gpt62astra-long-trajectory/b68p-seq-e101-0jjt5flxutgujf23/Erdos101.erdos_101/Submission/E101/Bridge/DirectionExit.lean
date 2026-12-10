import Submission.E101.Bridge.DirectionCamera
import Submission.E101.Bridge.DirectionCut
import Submission.E101.Bridge.DirectionTerminal

/-! # No stationary one-port hyperplane alternative for a real chart

The finite threshold precedes the code and its patch precision. In the
stationary application `freeze` fixes `α` across sides, hence fixes the
terminal parameter `-α/(1-α)`. The camera is the given real map read on
the projected original sample, not a refit of the four affine forms.
-/
namespace E101.Bridge.Direction
open Camera Camera.Breadth Process Stationary MeasureTheory Periods Terminal.Sampler Filter Finset Function
open scoped Classical
noncomputable section

/-- Finite exclusion uniform in the chart dimension, physical side, role
order, and all entries. Only `K` and the **fixed first coefficient** are
needed for the threshold on the name-budget parameter `N`. -/
theorem special_bound {k : Subfield ℝ} {α : k} (ha : α ≠ 0) (hb : 1-α ≠ 0) {K : ℕ} (hK : 0 < K) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {gap : ℝ} {m r n : ℕ} {x : Code} {q : Flag → V k m} {σ : Equiv.Perm Role} {P : Finset Cell},
      0 < gap → Special gap x q σ α r n P → (∃ F, Reads x q F) →
      (Core.names (Core.table n x) P).card ≤ N → N*N ≤ K*P.card → False := by
  have na : (α:ℝ) ≠ 0 := by exact_mod_cast ha
  have nb : 1-(α:ℝ) ≠ 0 := by exact_mod_cast hb
  have rich : 0 < lengthCost K := by unfold lengthCost restrictionCost; positivity
  obtain ⟨n₀,deny⟩ := calibrated_bound (lambda_ne_zero na nb) (lambda_ne_one nb) rich
  refine ⟨n₀,?_⟩
  intro N large gap m r n x q σ P hg T ⟨F,reads⟩ width mass
  obtain ⟨S,sub,retained,both⟩ := calibrated_crop T ha hb reads hK width mass
  apply deny N large x S σ hg T.valid T.lift (fun _ h => row_live T (sub h)) _ retained both
  apply le_trans (card_le_card (t := Core.names (Core.table n x) P) ?_) width
  intro i hi; obtain ⟨p,hp,h⟩ := mem_biUnion.mp hi; obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact T.listed (sub hp) j

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m r : ℕ}

omit [Countable k] in
/-- A `TablesWith` contradiction for any refinement supplying the physical
reading at its selected point. No sampling hypothesis on an arbitrary
witness of the unrefined existential `Breadth.Tables` is inferred. -/
theorem no_tables_with_reads (M : Model k m μ gap X) (hg : 0 < gap) {good : Ω → Keep.Bits → Prop}
    (reads : ∀ z b, good z b → ∃ F, Reads ((X z).mask b) (M.q z) F) : ¬TablesWith M r good := by
  rintro ⟨σ,α,ha,hb,δ,hd,B,_,crops⟩
  let b := ⌈B⌉₊+1
  let K := ⌈(b:ℝ)^2/δ⌉₊+1
  have sz : B ≤ b := (Nat.le_ceil _).trans (by simp [b])
  have rate : (b:ℝ)^2 ≤ (K:ℝ)*δ := (div_le_iff₀ hd).mp ((Nat.le_ceil _).trans (by simp [K]))
  obtain ⟨N₀,deny⟩ := special_bound ha hb (Nat.zero_lt_succ _ : 0 < K)
  obtain ⟨n,large,z,bits,P,ok,⟨T⟩,mass,width⟩ := ((eventually_ge_atTop N₀).and crops).exists
  apply deny (b*n) (large.trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))) hg T (reads z bits ok)
  · apply Nat.cast_le (α := ℝ) |>.mp; rw [Nat.cast_mul]; exact width.trans (mul_le_mul_of_nonneg_right sz (Nat.cast_nonneg _))
  · change b*n*(b*n) ≤ K*P.card
    apply Nat.cast_le (α := ℝ) |>.mp; simp only [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right rate (sq_nonneg (n:ℝ)),mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α := ℝ) K)]

omit [Countable k] in
/-- If a client really has pointwise readings (including on exceptional
samples), the original existential table format suffices directly. -/
theorem no_tables_of_pointwise_reads (M : Model k m μ gap X) (hg : 0 < gap)
    (reads : ∀ z b, ∃ F, Reads ((X z).mask b) (M.q z) F) : ¬Tables M r := by
  rintro ⟨σ,α,ha,hb,δ,hd,B,hB,crops⟩
  apply no_tables_with_reads (r := r) M hg (good := fun _ _ => True) (fun z b _ => reads z b)
  refine ⟨σ,α,ha,hb,δ,hd,B,hB,?_⟩
  filter_upwards [crops] with n ⟨z,b,P,h⟩; exact ⟨z,b,P,trivial,h⟩

variable [IsProbabilityMeasure μ]

theorem no_physical_tables (L : Law k μ gap X m) (B : Cut μ gap X) (r : ℕ) (hg : 0 < gap) : ¬PhysicalTables L B r :=
  no_tables_with_reads _ hg (fun _ _ h => ⟨_,h⟩)

/-- **Stationary hyperplane exit excluded.** Does not select a camera at an
arbitrary witness of `Tables`: start from `Hyper` to impose its conull law. -/
theorem no_hyper (L : Law k μ gap X m) (B : Cut μ gap X) (r : ℕ) (hg : 0 < gap) : ¬Nonempty (Hyper (B.model (ofChart L)) r) :=
  fun ⟨H⟩ => no_physical_tables L B r hg (physical_tables L B hg H)

/-- The literal second disjunct of the camera dichotomy is impossible.
It is the stationary `Hyper` component which allows the camera-safe
reselection; `Tables` alone is not silently strengthened. -/
theorem no_stationary_exit (L : Law k μ gap X m) (B : Cut μ gap X) (d : ℕ) (hg : 0 < gap) :
    ¬(Nonempty (Hyper (B.model (ofChart L)) d) ∧ Tables (B.model (ofChart L)) d) :=
  fun h => no_hyper L B d hg h.1

/-- Original `chart_broad_or_exit` with only the broad alternative and its
unchanged original-camera factorization. -/
theorem chart_broad [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] (L : Law k μ gap X m) (hg : 0 < gap) :
    ∃ (B : Cut μ gap X) (d : ℕ), 2 ≤ d ∧ ∃ K : Law k B.law gap B.Y d, Broad (ofChart K) (d-1) ∧
      ∃ e : B.Base → V k d →ₗ[k] V k m, @Measurable _ _ _ ⊤ e ∧ (∀ z, (K.view z).synth = (L.view (B.π z)).synth.comp (e z)) ∧
      ∀ᵐ z ∂B.law, Injective (e z) ∧ ∀ i : Flag, (B.Y z).live i.1 = true → e z ((K.view z).q i) = (L.view (B.π z)).q i := by
  obtain ⟨B,d,hd,h | ⟨H,_⟩⟩ := chart_broad_or_exit L hg
  · exact ⟨B,d,hd,h⟩
  · exact (no_hyper L B d hg H).elim

end
end E101.Bridge.Direction
