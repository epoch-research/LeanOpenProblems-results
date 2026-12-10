import Submission.LocalDefs
import Submission.Sampling
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.Variance

/-! # Vertex colors for a dense piece

Only `A \ C.hubs` is sampled. Common neighborhoods have a Chernoff bound.
For a bank, expand the variance of its monochromatic word count: disjoint
words contribute zero covariance, and the vertex loads bound the number of
remaining ordered pairs. No independence between different tests is needed.
-/

namespace EG184.Local
namespace VertexSampling

open MeasureTheory ProbabilityTheory Sampling

noncomputable section

private lemma cov_indicator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {s u : Set Ω} (hs : MeasurableSet s) (hu : MeasurableSet u) :
    covariance (s.indicator (1 : Ω → ℝ)) (u.indicator 1) P =
      P.real (s ∩ u) - P.real s * P.real u := by
  classical
  have hprod : s.indicator (1 : Ω → ℝ) * u.indicator 1 = (s ∩ u).indicator 1 := by
    ext ω
    by_cases h : ω ∈ s <;> by_cases h' : ω ∈ u <;> simp [h, h']
  have hX : MemLp (s.indicator (1 : Ω → ℝ)) 2 P := (memLp_const (1 : ℝ)).indicator hs
  have hY : MemLp (u.indicator (1 : Ω → ℝ)) 2 P := (memLp_const (1 : ℝ)).indicator hu
  rw [covariance_eq_sub hX hY, hprod, integral_indicator_one (hs.inter hu), integral_indicator_one hs, integral_indicator_one hu]

/-- A Chebyshev bound in terms of a list of possible dependencies for each test.
The list includes the test itself if it is not independent of itself. -/
private lemma prob_count_lt_of_sparse {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Finset ι) (E : ι → Set Ω)
    (N : ι → Finset ι) {d k : ℕ} {c : ℝ} (hc : 0 < c)
    (hE : ∀ i ∈ B, MeasurableSet (E i)) (hN : ∀ i ∈ B, (N i).card ≤ d)
    (hind : ∀ i ∈ B, ∀ j ∈ B, j ∉ N i → P.real (E i ∩ E j) = P.real (E i) * P.real (E j))
    (hm : (k : ℝ) + c ≤ ∑ i ∈ B, P.real (E i)) :
    P.real {ω | count B E ω < k} ≤ B.card * (d : ℝ) / c^2 := by
  classical
  let X (i : ι) := (E i).indicator (1 : Ω → ℝ)
  let Z := ∑ i ∈ B, X i
  have hX (i) (hi : i ∈ B) : MemLp (X i) 2 P := (memLp_const (1 : ℝ)).indicator (hE i hi)
  have hZ : MemLp Z 2 P := memLp_finsetSum' B hX
  have hz (ω) : Z ω = (count B E ω : ℝ) := (cast_count B E ω).symm
  have hmean : (k : ℝ) + c ≤ ∫ ω, Z ω ∂P := by simp_rw [hz]; rwa [integral_count B hE]
  have hvar : variance Z P ≤ B.card * (d : ℝ) := by
    rw [show variance Z P = _ from variance_sum' hX]
    calc
      _ ≤ ∑ _i ∈ B, (d : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        calc
          _ ≤ ∑ j ∈ B, if j ∈ N i then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [show covariance (X i) (X j) P = _ from cov_indicator P (hE i hi) (hE j hj)]
            split_ifs with h
            · exact (sub_le_self _ (mul_nonneg measureReal_nonneg measureReal_nonneg)).trans
                measureReal_le_one
            · rw [hind i hi j hj h, sub_self]
          _ ≤ d := by
            rw [Finset.sum_boole]
            exact_mod_cast (Finset.card_le_card (show (B.filter fun j => j ∈ N i) ⊆ N i from
              fun _ hj => (Finset.mem_filter.mp hj).2)).trans (hN i hi)
      _ = _ := by simp
  have hsub : {ω | count B E ω < k} ⊆ {ω | c ≤ |Z ω - ∫ a, Z a ∂P|} := by
    intro ω hω
    change c ≤ |Z ω - _|
    rw [abs_sub_comm]
    apply le_trans _ (le_abs_self _)
    have hk : (count B E ω : ℝ) < k := by exact_mod_cast (hω : count B E ω < k)
    linarith [hz ω]
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg Z P) (sq_nonneg c))
      (meas_ge_le_variance_div_sq hZ hc))).trans (div_le_div_of_nonneg_right hvar (sq_nonneg c))

private abbrev hueMeasure : Measure Hue := (PMF.uniformOfFintype Hue).toMeasure
private abbrev law (F : Finset ℕ) : Measure (F → Hue) := Measure.pi fun _ : F => hueMeasure

private lemma hue_mass (l : Hue) : hueMeasure.real {l} = 1/3 := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  norm_num [PMF.uniformOfFintype_apply, Hue]

private def event {F : Finset ℕ} (U : Finset F) (l : Hue) : Set (F → Hue) :=
  blockEvent U (fun _ => {l})

private lemma event_meas {F : Finset ℕ} (U : Finset F) (l : Hue) : MeasurableSet (event U l) :=
  measurableSet_blockEvent fun _ _ => measurableSet_singleton l

private lemma event_prob {F : Finset ℕ} (U : Finset F) (l : Hue) :
    (law F).real (event U l) = (1/3 : ℝ)^U.card := by
  rw [event, law, prob_blockEvent]
  simp [hue_mass]

private lemma event_prob_inter {F : Finset ℕ} {U W : Finset F} (h : Disjoint U W) (l : Hue) :
    (law F).real (event U l ∩ event W l) = (law F).real (event U l) * (law F).real (event W l) := by
  classical
  have he : event U l ∩ event W l = event (U ∪ W) l := by
    ext ω
    change ((∀ v ∈ U, ω v = l) ∧ ∀ v ∈ W, ω v = l) ↔ ∀ v ∈ U ∪ W, ω v = l
    exact Finset.forall_mem_union.symm
  rw [he, event_prob, event_prob, event_prob, Finset.card_union_of_disjoint h, pow_add]

/-- On the sampled coordinates read the draw; everywhere else (in particular
on the hubs) use the prescribed coloring. -/
private def extend {F : Finset ℕ} (forced : ℕ → Hue) (ω : F → Hue) (v : ℕ) : Hue :=
  if h : v ∈ F then ω ⟨v, h⟩ else forced v

private def letters (F : Finset ℕ) (w : Word) : Finset F := w.toFinset.subtype (· ∈ F)

private lemma letters_size (F : Finset ℕ) (w : Word) : (letters F w).card ≤ w.length := by
  rw [letters, Finset.card_subtype]
  exact (Finset.card_filter_le ..).trans (List.toFinset_card_le w)

private def conflicts (B : Finset Word) (w : Word) :=
  w.toFinset.biUnion fun z => B.filter fun u => z ∈ u

private lemma letters_disjoint (F : Finset ℕ) {B : Finset Word} {w u : Word}
    (hu : u ∈ B) (hwu : u ∉ conflicts B w) : Disjoint (letters F w) (letters F u) := by
  refine Finset.disjoint_left.mpr fun z hz hz' => hwu ?_
  exact Finset.mem_biUnion.mpr ⟨(z : ℕ), Finset.mem_subtype.mp hz,
    Finset.mem_filter.mpr ⟨hu, List.mem_toFinset.mp (Finset.mem_subtype.mp hz')⟩⟩

variable {t : ℕ} {A S : Finset ℕ} {E : Edges}

private def commonBad (C : Classes t A S E) (x y : ℕ) (l : Hue) : Set (↥(A \ C.hubs) → Hue) :=
  {ω | ((common A E x y).filter fun z => extend C.forced ω z = l).card < t^993}

set_option exponentiation.threshold 1024 in
/-- At most `t^60` vertices were prescribed, so the remaining independent
trials suffice even if none of the hubs help this particular hue. -/
private lemma common_tail (ht : 54 ≤ t) (C : Classes t A S E) {x y : ℕ}
    (hxy : AdjC t A E x y) (l : Hue) :
    (law (A \ C.hubs)).real (commonBad C x y l) ≤ Real.exp (-((t : ℝ)^993)) := by
  classical
  let F := A \ C.hubs
  let T := common A E x y
  let U : Finset F := (T \ C.hubs).subtype (· ∈ F)
  have hTF : T \ C.hubs ⊆ F := Finset.sdiff_subset_sdiff_left _ (Finset.filter_subset ..)
  have hu : U.card = (T \ C.hubs).card := by
    dsimp only [U]
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr (fun _ hz => hTF hz)]
  have hsize : 24*t^993 ≤ U.card := by
    have hhub := C.hubs_card.trans (Nat.pow_le_pow_right (by omega) (by decide : 60 ≤ 993))
    have hT : 25*t^993 ≤ T.card := calc
      _ ≤ t*t^993 := Nat.mul_le_mul_right _ (by omega)
      _ = t^994 := (pow_succ' t 993).symm
      _ ≤ _ := hxy.2
    have hh := Finset.card_le_card_sdiff_add_card (s := T) (t := C.hubs)
    omega
  have hsize' : 24*(t : ℝ)^993 ≤ U.card := by exact_mod_cast hsize
  let Q (ω : F → Hue) := (U.filter fun z => ω z = l).card
  have hQ (ω : F → Hue) : Q ω ≤ (T.filter fun z => extend C.forced ω z = l).card := by
    apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro z hz
    obtain ⟨hzU, hzl⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.sdiff_subset (Finset.mem_subtype.mp hzU),
      by simpa [extend, z.property] using hzl⟩
  have hsub : commonBad C x y l ⊆ {ω | (Q ω : ℝ) ≤ (1/3 : ℝ)*U.card/2} := by
    intro ω hω
    have hsmall : Q ω < t^993 := (hQ ω).trans_lt hω
    have hsmall' : (Q ω : ℝ) < (t : ℝ)^993 := by exact_mod_cast hsmall
    change (Q ω : ℝ) ≤ _
    linarith only [hsmall', hsize', (Nat.cast_nonneg U.card : 0 ≤ (U.card : ℝ))]
  have htail : (law F).real {ω | (Q ω : ℝ) ≤ (1/3 : ℝ)*U.card/2} ≤
      Real.exp (-((1/3 : ℝ)*U.card)/8) := by
    simpa [Q, count] using prob_pi_count_le_half (fun _ : F => hueMeasure) U
      (fun _ => {l}) (fun _ _ => measurableSet_singleton l) (fun _ _ => (hue_mass l).ge)
  exact ((measureReal_mono hsub (measure_ne_top _ _)).trans htail).trans
    (Real.exp_le_exp.mpr (by linarith only [hsize']))

private def bankBad (C : Classes t A S E) (B : Finset Word) (l : Hue) : Set (↥(A \ C.hubs) → Hue) :=
  {ω | (B.filter fun w => ∀ z ∈ w, extend C.forced ω z = l).card < t^1024}

/-- A word succeeds with probability at least `1/27`. Each covariance row
has at most `3*t^930` possible nonzero entries, including the diagonal. -/
private lemma bank_tail (ht : 54 ≤ t) (C : Classes t A S E) {i j : ℕ} {B : Finset Word}
    (hB : StockOK t A S E C i j B) (l : Hue) :
    (law (A \ C.hubs)).real (bankBad C B l) ≤ 8748 / (t : ℝ)^95 := by
  classical
  let F := A \ C.hubs
  let W (w : Word) := event (letters F w) l
  have hcard : B.card = t^1025 := le_antisymm hB.card_le hB.card_ge
  have hdegs (w) (hw : w ∈ B) : (conflicts B w).card ≤ 3*t^930 :=
    (Finset.card_biUnion_le_card_mul w.toFinset _ _ (fun z _ => hB.load z)).trans
      (Nat.mul_le_mul_right _ ((List.toFinset_card_le w).trans (hB.valid w hw).1.2))
  have hmass (w) (hw : w ∈ B) : 1/27 ≤ (law F).real (W w) := by
    dsimp only [W]
    rw [event_prob]
    have hs := (letters_size F w).trans (hB.valid w hw).1.2
    rw [show (1/27 : ℝ) = (1/3 : ℝ)^3 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have ht' : (54 : ℝ) ≤ t := by exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by linarith only [ht']
  have hgap : (t : ℝ)^1024 * 54 ≤ (t : ℝ)^1025 :=
    (mul_le_mul_of_nonneg_left ht' (pow_nonneg htpos.le 1024)).trans_eq (pow_succ _ 1024).symm
  have hmean : ((t^1024 : ℕ) : ℝ) + (t : ℝ)^1025/54 ≤ ∑ w ∈ B, (law F).real (W w) := calc
    _ ≤ (1/27 : ℝ)*(t : ℝ)^1025 := by rw [Nat.cast_pow]; linarith only [hgap]
    _ = ∑ _w ∈ B, (1/27 : ℝ) := by simp [hcard, mul_comm]
    _ ≤ _ := Finset.sum_le_sum hmass
  have hind (w) (_ : w ∈ B) (u) (hu : u ∈ B) (hwu : u ∉ conflicts B w) :
      (law F).real (W w ∩ W u) = (law F).real (W w) * (law F).real (W u) :=
    event_prob_inter (letters_disjoint F hu hwu) l
  have hsparse := prob_count_lt_of_sparse (law F) B W (conflicts B) (by positivity : 0 < (t : ℝ)^1025/54)
    (fun w _ => event_meas _ _) hdegs hind hmean
  have hsub : bankBad C B l ⊆ {ω | count B W ω < t^1024} := by
    intro ω hω
    change count B W ω < t^1024
    change (B.filter fun w => ∀ z ∈ w, extend C.forced ω z = l).card < t^1024 at hω
    apply lt_of_le_of_lt _ hω
    unfold count
    apply Finset.card_le_card
    intro w hw
    obtain ⟨hwB, hwω⟩ := Finset.mem_filter.mp hw
    refine Finset.mem_filter.mpr ⟨hwB, ?_⟩
    intro z hz
    have hzF : z ∈ F := (hB.valid w hwB).2.2.1 (List.mem_toFinset.mpr hz)
    change ∀ v ∈ letters F w, ω v = l at hwω
    have hv := hwω (⟨z, hzF⟩ : F) (Finset.mem_subtype.mpr (List.mem_toFinset.mpr hz))
    rw [extend, dif_pos (show z ∈ A \ C.hubs from hzF)]
    exact hv
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans hsparse).trans_eq ?_
  rw [hcard, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_pow]
  field_simp
  ring

/-- Combine two families with separate constant per-test failure budgets. -/
private lemma avoid_two {Ω ι κ : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (I : Finset ι) (J : Finset κ) (b₁ : ι → Set Ω) (b₂ : κ → Set Ω) {p q : ℝ}
    (h₁ : ∀ i ∈ I, P.real (b₁ i) ≤ p) (h₂ : ∀ i ∈ J, P.real (b₂ i) ≤ q)
    (hs : I.card * p + J.card * q < 1) :
    ∃ ω, (∀ i ∈ I, ω ∉ b₁ i) ∧ ∀ j ∈ J, ω ∉ b₂ j := by
  let b := Sum.elim b₁ b₂
  let v : ι ⊕ κ → ℝ := Sum.elim (fun _ => p) (fun _ => q)
  have h (x) (hx : x ∈ I.disjSum J) : P.real (b x) ≤ v x := by
    cases x with
    | inl i => exact h₁ i (Finset.inl_mem_disjSum.mp hx)
    | inr j => exact h₂ j (Finset.inr_mem_disjSum.mp hx)
  obtain ⟨ω, hω⟩ := exists_avoiding P _ b h (by simpa [v, Finset.sum_disjSum] using hs)
  exact ⟨ω, fun i hi => hω _ (Finset.inl_mem_disjSum.mpr hi),
    fun j hj => hω _ (Finset.inr_mem_disjSum.mpr hj)⟩

private lemma total_failure (x : ℝ) (hx : 54 ≤ x) :
    (12*x^2000)*Real.exp (-(x^993)) + (3*x^4)*(8748/x^95) < 1 := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  -- Just the cubic term of the exponential series dominates the first test count.
  have he : Real.exp (-(x^993)) ≤ 6/x^2979 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
    have hh := Real.pow_div_factorial_le_exp (x^993) (by positivity) 3
    norm_num only [Nat.factorial, Nat.reduceMul, Nat.cast_ofNat, ← pow_mul] at hh
    linarith only [hh]
  have h₁ : (12*x^2000)*(6/x^2979) = 72/x^979 := by field_simp; ring
  have h₂ : (3*x^4)*(8748/x^95) = 26244/x^91 := by field_simp; ring
  have ha := pow_le_pow_right₀ hx₁ (by decide : 91 ≤ 979)
  have hb : 52488 < x^91 := calc
    _ < (54 : ℝ)^3 := by norm_num
    _ ≤ x^3 := pow_le_pow_left₀ (by norm_num) hx _
    _ ≤ x^91 := pow_le_pow_right₀ hx₁ (by decide)
  have h₃ : 72/x^979 < (1/2 : ℝ) := (div_lt_iff₀ (by positivity)).mpr (by linarith only [ha,hb])
  have h₄ : 26244/x^91 < (1/2 : ℝ) := (div_lt_iff₀ (by positivity)).mpr (by linarith only [hb])
  calc
    _ ≤ (12*x^2000)*(6/x^2979) + (3*x^4)*(8748/x^95) :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity)) le_rfl
    _ = _ := by rw [h₁, h₂]
    _ < 1 := by linarith only [h₃,h₄]

end
end VertexSampling

open VertexSampling in
/-- A single vertex coloring respects the prescribed hub hues and retains the
required numbers of common neighbors and monochromatic bank words in *each*
hue. The absolute threshold does not depend on the piece or its certificates. -/
theorem exists_colors {t : ℕ} (ht : 54 ≤ t) {A S : Finset ℕ} {E : Edges}
    (_hlo : t^1000 ≤ A.card) (hhi : A.card ≤ 2*t^1000)
    (C : Classes t A S E) (D : Stocks t A S E C) : ∃ col : ℕ → Hue, ColorsOK C D col := by
  classical
  let I₀ := (A ×ˢ A).filter fun e => AdjC t A E e.1 e.2
  let J₀ := (Finset.range (t^2) ×ˢ Finset.range (t^2)).filter fun e => D.link e.1 e.2
  let I := I₀ ×ˢ (Finset.univ : Finset Hue)
  let J := J₀ ×ˢ (Finset.univ : Finset Hue)
  let b₁ (q : (ℕ × ℕ) × Hue) := commonBad C q.1.1 q.1.2 q.2
  let b₂ (q : (ℕ × ℕ) × Hue) := bankBad C (D.bank q.1.1 q.1.2) q.2
  have hI₀ : I₀.card ≤ A.card*A.card := (Finset.card_filter_le ..).trans_eq (Finset.card_product ..)
  have hJ₀ : J₀.card ≤ t^2*t^2 := by
    refine (Finset.card_filter_le ..).trans ?_
    rw [Finset.card_product, Finset.card_range]
  have hI : I.card ≤ 12*t^2000 := calc
    I.card = I₀.card * 3 := by simp [I, Hue]
    _ ≤ ((2*t^1000)*(2*t^1000))*3 := Nat.mul_le_mul_right _ (hI₀.trans (Nat.mul_le_mul hhi hhi))
    _ = _ := by ring
  have hJ : J.card ≤ 3*t^4 := calc
    J.card = J₀.card * 3 := by simp [J, Hue]
    _ ≤ (t^2*t^2)*3 := Nat.mul_le_mul_right _ hJ₀
    _ = _ := by ring
  have h₁ (q) (hq : q ∈ I) : (law (A \ C.hubs)).real (b₁ q) ≤ Real.exp (-((t : ℝ)^993)) :=
    common_tail ht C (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2 q.2
  have h₂ (q) (hq : q ∈ J) : (law (A \ C.hubs)).real (b₂ q) ≤ 8748/(t : ℝ)^95 :=
    bank_tail ht C (D.ok (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2) q.2
  have hs : I.card * Real.exp (-((t : ℝ)^993)) + J.card * (8748/(t : ℝ)^95) < 1 := by
    refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (by positivity))) (total_failure (t : ℝ) (by exact_mod_cast ht))
    · exact_mod_cast hI
    · exact_mod_cast hJ
  obtain ⟨ω, hω₁, hω₂⟩ := avoid_two _ I J b₁ b₂ h₁ h₂ hs
  refine ⟨extend C.forced ω, ?_⟩
  constructor
  · intro z hz
    simp [extend, hz]
  · intro x hx y hy hxy l
    exact le_of_not_gt (hω₁ ((x,y),l) (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hxy⟩, Finset.mem_univ l⟩))
  · intro i j hij l
    obtain ⟨hi,hj⟩ := D.link_lt hij
    exact le_of_not_gt (hω₂ ((i,j),l) (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, hij⟩, Finset.mem_univ l⟩))

/-- Eventual form, uniform in both certificates. -/
theorem eventually_exists_colors : ∀ᶠ t : ℕ in Filter.atTop,
    ∀ (A S : Finset ℕ) (E : Edges), t^1000 ≤ A.card → A.card ≤ 2*t^1000 →
      ∀ (C : Classes t A S E) (D : Stocks t A S E C), ∃ col : ℕ → Hue, ColorsOK C D col :=
  Filter.eventually_atTop.mpr ⟨54, fun _ ht _ _ _ => exists_colors ht⟩

end EG184.Local
