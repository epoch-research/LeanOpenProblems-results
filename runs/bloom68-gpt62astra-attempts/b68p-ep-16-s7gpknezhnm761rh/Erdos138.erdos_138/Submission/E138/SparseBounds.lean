import Submission.E138.SparseGeometry
import Submission.E138.SparseTrial

/-! # Failure probabilities for the two classes of XOR tests -/

namespace E138.Sparse
noncomputable section
open MeasureTheory
open scoped Classical

/-- A row is a preword paired with a key word (actual for long rows,
predicted for short rows). -/
abbrev Row (m k : ℕ) := (Fin k → Bool) × (Fin k → FineKey m)

/-- Read the trial on its finite support and use `false` everywhere else. -/
def read {V : Type*} (U : Finset V) (ω : U → Bool) (x : V) : Bool :=
  if hx : x ∈ U then ω ⟨x,hx⟩ else false

@[simp] theorem read_val {V : Type*} {U : Finset V} (ω : U → Bool) (x : U) :
    read U ω x = ω x := by simp [read, x.property]

def longBad {m k : ℕ} (u : Row m k) (c : Bool) : Set (FineKey m → Bool) :=
  {E | ∀ i, (u.1 i ^^ E (u.2 i)) = c}

/-- Failure to have a slot ruling out `c` for the whole neighborhood. -/
def shortBad {m k : ℕ} (u : Row m k) (c : Bool) : Set (FineKey m → Bool) :=
  {E | ∀ i, ∃ x, Nearby x (u.2 i) ∧ (u.1 i ^^ E x) = c}

/-- Short-test decay exponent (per target bit). -/
def shortRate (q : unitInterval) : ℝ := (q : ℝ)^9 / 162

private theorem forced (c z : Bool) (h : ((!c) ^^ z) = c) : z = true := by
  cases c <;> cases z <;> trivial

private theorem breaks (b c : Bool) : (b ^^ (!(b ^^ c))) ≠ c := by
  cases b <;> cases c <;> decide

/-- For one long row and one target, the rare bit is forced on at least
`k/32` distinct actual keys. -/
theorem mass_longBad {m k : ℕ} (q : unitInterval) (hq : 0 < (q : ℝ))
    (U : Finset (FineKey m)) (u : Row m k) (hu : ∀ i, u.2 i ∈ U)
    (hb : Balanced u.1) (hw : CapTwo u.2) (c : Bool) :
    (trial U q).real (read U ⁻¹' longBad u c) ≤ Real.exp ((Real.log q / 32) * k) := by
  let T := Finset.univ.filter fun i => u.1 i = !c
  let R := T.image u.2
  let B := R.subtype (· ∈ U)
  have hR : R ⊆ U := Finset.image_subset_iff.mpr fun i _ => hu i
  have hsize : B.card = R.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => hR hx)]
  have hk : k ≤ 32 * B.card := by
    have h₁ : k ≤ 16 * T.card := hb (!c)
    have h₂ := card_slots hw T R fun i hi => Finset.mem_image_of_mem _ hi
    omega
  have hsub : read U ⁻¹' longBad u c ⊆ matchOn B true := by
    intro ω h v hv
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.mem_subtype.mp hv)
    have hh := h i
    rw [(Finset.mem_filter.mp hi).2, he, read_val] at hh
    exact forced c (ω v) hh
  calc
    _ ≤ (trial U q).real (matchOn B true) := measureReal_mono hsub
    _ = (q : ℝ)^B.card := mass_matchOn q B true
    _ = Real.exp ((B.card : ℝ) * Real.log q) := by rw [Real.exp_nat_mul, Real.exp_log hq]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hk' : (k : ℝ) ≤ 32 * (B.card : ℝ) := by exact_mod_cast hk
      linarith only [mul_le_mul_of_nonpos_right hk' (Real.log_nonpos q.2.1 q.2.2)]

private theorem mass_bounds (q : unitInterval) (hq : (q : ℝ) ≤ 1/2) (c : Bool) :
    (q : ℝ) ≤ bitMass q c ∧ bitMass q c ≤ 1 := by
  have h₀ := q.2.1
  cases c with
  | false => exact ⟨by change (q : ℝ) ≤ 1 - q; linarith, by change 1 - (q : ℝ) ≤ 1; linarith⟩
  | true => exact ⟨le_rfl, q.2.2⟩

/-- For one short predictor and target, bound failure of the robust slot test.
The realizing word is used only for `disjoint_slots`. -/
theorem mass_shortBad {m k : ℕ} (q : unitInterval) (hq : (q : ℝ) ≤ 1/2)
    (U : Finset (FineKey m)) (u : Row m k) (hu : ∀ i, box 1 (u.2 i) ⊆ U)
    (hw : ∃ w, (∀ i, Nearby (w i) (u.2 i)) ∧ CapTwo w) (c : Bool) :
    (trial U q).real (read U ⁻¹' shortBad u c) ≤ Real.exp (-shortRate q * k) := by
  obtain ⟨w,hwp,hw⟩ := hw
  obtain ⟨s,hd,hk⟩ := disjoint_slots hwp hw
  let N (i : Fin k) := (box 1 (u.2 i)).subtype (· ∈ U)
  let d (i : Fin k) := !(u.1 i ^^ c)
  have hd' : (s : Set (Fin k)).PairwiseDisjoint N := by
    intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun v hvi hvj => Finset.disjoint_left.mp (hd hi hj hij)
      (Finset.mem_subtype.mp hvi) (Finset.mem_subtype.mp hvj)
  have hn (i) : (N i).card ≤ 9 := by
    dsimp only [N]; rw [Finset.card_subtype]
    exact Finset.card_filter_le .. |>.trans (card_box_le 1 (u.2 i))
  have hsub : read U ⁻¹' shortBad u c ⊆ {ω | ∀ i ∈ s, ω ∉ matchOn (N i) (d i)} := by
    intro ω h i _ hi
    obtain ⟨x,hx,hc⟩ := h i
    have hx' := mem_box_one.mpr hx
    let v : U := ⟨x, hu i hx'⟩
    have he : read U ω x = d i := (read_val ω v).trans (hi v (Finset.mem_subtype.mpr hx'))
    rw [he] at hc; exact breaks (u.1 i) c hc
  calc
    _ ≤ _ := measureReal_mono hsub
    _ = _ := mass_miss q s N d hd'
    _ ≤ ∏ _i ∈ s, Real.exp (-(q : ℝ)^9) := by
      apply Finset.prod_le_prod
      · intro i _; have h := mass_bounds q hq (d i)
        exact sub_nonneg.mpr (pow_le_one₀ (q.2.1.trans h.1) h.2)
      · intro i _; have h := mass_bounds q hq (d i)
        have hmin : (q : ℝ)^9 ≤ (bitMass q (d i))^(N i).card :=
          (pow_le_pow_left₀ q.2.1 h.1 9).trans (pow_le_pow_of_le_one (q.2.1.trans h.1) h.2 (hn i))
        exact (sub_le_sub_left hmin 1).trans (Real.one_sub_le_exp_neg _)
    _ = Real.exp ((s.card : ℝ) * -(q : ℝ)^9) := by rw [Finset.prod_const, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hk' : (k : ℝ) ≤ 162 * (s.card : ℝ) := by exact_mod_cast hk
      unfold shortRate
      linarith only [mul_le_mul_of_nonneg_right hk' (pow_nonneg q.2.1 9)]

private theorem union_bound_two {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (T : Finset I) (B : I → Bool → Set Ω) (ε : ℝ)
    (h : ∀ i ∈ T, ∀ c, μ.real (B i c) ≤ ε) :
    μ.real (⋃ i ∈ T, ⋃ c, B i c) ≤ 2 * T.card * ε := calc
  _ ≤ ∑ i ∈ T, μ.real (⋃ c, B i c) := measureReal_biUnion_finset_le ..
  _ ≤ ∑ _i ∈ T, ∑ _c : Bool, ε := Finset.sum_le_sum fun i hi =>
    (measureReal_iUnion_fintype_le (B i)).trans (Finset.sum_le_sum fun c _ => h i hi c)
  _ = _ := by simp; ring

/-- Finite version with an explicit union-bound budget. For each short row and
constant target, the returned slot works simultaneously for all nearby keys. -/
theorem exists_of_budget {m k : ℕ} (q : unitInterval) (hq₀ : 0 < (q : ℝ))
    (hq : (q : ℝ) ≤ 1/2) (Long Short : Finset (Row m k))
    (hL : ∀ u ∈ Long, Balanced u.1 ∧ CapTwo u.2)
    (hS : ∀ u ∈ Short, ∃ w, (∀ i, Nearby (w i) (u.2 i)) ∧ CapTwo w)
    (hbudget : 2 * (Long.card : ℝ) * Real.exp ((Real.log q / 32) * k) +
      2 * (Short.card : ℝ) * Real.exp (-shortRate q * k) < 1) :
    ∃ E : FineKey m → Bool,
      (∀ u ∈ Long, ∀ c : Bool, ∃ i, (u.1 i ^^ E (u.2 i)) ≠ c) ∧
      ∀ u ∈ Short, ∀ c : Bool, ∃ i, ∀ x, Nearby x (u.2 i) → (u.1 i ^^ E x) ≠ c := by
  let U := (Long.biUnion fun u => Finset.univ.image u.2) ∪
    (Short.biUnion fun u => Finset.univ.biUnion fun i => box 1 (u.2 i))
  have hUL (u) (hu : u ∈ Long) (i) : u.2 i ∈ U := Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hUS (u) (hu : u ∈ Short) (i) : box 1 (u.2 i) ⊆ U := fun x hx => Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩⟩)
  let L := ⋃ u ∈ Long, ⋃ c : Bool, read U ⁻¹' longBad u c
  let S := ⋃ u ∈ Short, ⋃ c : Bool, read U ⁻¹' shortBad u c
  have hl := union_bound_two (trial U q) Long _ _ fun u hu c =>
    mass_longBad q hq₀ U u (hUL u hu) (hL u hu).1 (hL u hu).2 c
  have hs := union_bound_two (trial U q) Short _ _ fun u hu c =>
    mass_shortBad q hq U u (hUS u hu) (hS u hu) c
  have hbad : (trial U q).real (L ∪ S) < 1 :=
    (measureReal_union_le L S).trans_lt ((add_le_add hl hs).trans_lt hbudget)
  have hn : L ∪ S ≠ Set.univ := fun h => by simp [h] at hbad
  obtain ⟨ω,hω⟩ := Set.nonempty_compl.mpr hn
  refine ⟨read U ω, ?_, ?_⟩
  · intro u hu c
    by_contra! h
    exact hω (Or.inl (Set.mem_iUnion₂.mpr ⟨u,hu,Set.mem_iUnion.mpr ⟨c,h⟩⟩))
  · intro u hu c
    by_contra! h
    exact hω (Or.inr (Set.mem_iUnion₂.mpr ⟨u,hu,Set.mem_iUnion.mpr ⟨c,h⟩⟩))

end
end E138.Sparse
