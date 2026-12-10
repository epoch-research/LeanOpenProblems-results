import Submission.MaskedCut24
import Submission.Scratch7Birkhoff.Main

/-! # Lattice rates of a single masked line roster

Integer vertical observers tile a half-open intercept window by unit strips. Birkhoff gives
conditional expectations, not constants, for these observers. A bounded change of width then
makes the resulting rate invariant under the *whole* lattice. All transports of the mask are
only required almost everywhere for each fixed site.
-/

noncomputable section

namespace E101LatticeUnary24

open Erdos101.Ordinary29 E101MaskedCut24 LeanPool.PointwiseBirkhoff
open Set Filter MeasureTheory Function Classical
open scoped Topology

variable {X : Type*} [MeasurableSpace X]

/-! Half-open windows count endpoints just once. `ids` already enforces both the live roster
and the mask. -/
private def window (D : Layout X) (P : X → ℕ → Prop) (s t : ℝ) (x : X) : Finset ℕ :=
  (ids D P (|s| + |t|) x).filter fun i => D.b x i ∈ Ico s t

private lemma abs_mem_bound {s t b : ℝ} (h : b ∈ Ico s t) : |b| ≤ |s| + |t| := by
  obtain ⟨hs,ht⟩ := h
  exact abs_le.mpr ⟨by linarith [neg_abs_le s, abs_nonneg t], by linarith [le_abs_self t, abs_nonneg s]⟩

private lemma mem_window {D : Layout X} {P : X → ℕ → Prop} {s t : ℝ} {x : X} {i : ℕ} :
    i ∈ window D P s t x ↔ i ∈ D.line x ∧ P x i ∧ D.b x i ∈ Ico s t := by
  rw [window, Finset.mem_filter, mem_ids]
  exact ⟨fun ⟨⟨hi,_,hP⟩,h⟩ => ⟨hi,hP,h⟩, fun ⟨hi,hP,h⟩ => ⟨⟨hi,abs_mem_bound h,hP⟩,h⟩⟩

private def mass (D : Layout X) (P : X → ℕ → Prop) (s t : ℝ) (x : X) : ℝ :=
  (window D P s t x).card

private lemma mass_nonneg (D : Layout X) (P : X → ℕ → Prop) (s t : ℝ) (x : X) :
    0 ≤ mass D P s t x := Nat.cast_nonneg _

private lemma mass_self (D : Layout X) (P : X → ℕ → Prop) (s : ℝ) (x : X) :
    mass D P s s x = 0 := by
  have h : window D P s s x = ∅ := by ext i; simp [mem_window]
  simp [mass, h]

private lemma mass_split (D : Layout X) (P : X → ℕ → Prop) (x : X) {s t u : ℝ}
    (hs : s ≤ t) (hu : t ≤ u) : mass D P s u x = mass D P s t x + mass D P t u x := by
  have h : window D P s u x = window D P s t x ∪ window D P t u x := by
    ext i
    simp only [Finset.mem_union, mem_window, mem_Ico]
    constructor
    · rintro ⟨hi,hp,hlo,hhi⟩
      rcases lt_or_ge (D.b x i) t with hb|hb
      · exact Or.inl ⟨hi,hp,hlo,hb⟩
      · exact Or.inr ⟨hi,hp,hb,hhi⟩
    · rintro (⟨hi,hp,hlo,hhi⟩ | ⟨hi,hp,hlo,hhi⟩)
      · exact ⟨hi,hp,hlo,hhi.trans_le hu⟩
      · exact ⟨hi,hp,hs.trans hlo,hhi⟩
  have hd : Disjoint (window D P s t x) (window D P t u x) := Finset.disjoint_left.mpr
    fun _ hl hr => (mem_window.mp hl).2.2.2.not_ge (mem_window.mp hr).2.2.1
  simp only [mass, h, Finset.card_union_of_disjoint hd, Nat.cast_add]

variable [AddAction Site X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable (O : OrdinaryModel lattice μ) {P : X → ℕ → Prop}

private lemma mass_integrable (mP : ∀ i, MeasurableSet {x | P x i}) (s t : ℝ) :
    Integrable (mass O.layout P s t) μ := by
  have hm : Measurable (window O.layout P s t) := by
    apply measurable_finset_iff.mpr; intro i
    simp only [mem_window]
    exact measurableSet_setOfPred.mp ((O.layout.hline i).inter
      ((mP i).inter (O.layout.hb i measurableSet_Ico)))
  let N := ⌈|s| + |t|⌉₊
  apply (O.finite_first N).mono' (((measurable_of_countable (fun A : Finset ℕ => (A.card : ℝ))).comp hm).aestronglyMeasurable)
  refine ae_of_all _ fun x => ?_
  change ‖mass O.layout P s t x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mass_nonneg _ _ _ _ _)]
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨hi,_,hb⟩ := mem_window.mp hi
  exact O.layout.mem_slab.mpr ⟨hi,(abs_mem_bound hb).trans (Nat.le_ceil _)⟩

private abbrev vertical (z : ℤ) (x : X) := ((0,z) : Site) +ᵥ x

omit [MeasurableSpace X] [StandardBorelSpace X] in
private lemma iterate_vertical (z : ℤ) (n : ℕ) (x : X) :
    (vertical z)^[n] x = vertical ((n : ℤ)*z) x := by
  rw [vertical, vadd_iterate_apply]
  congr 1

/-- A single conull set suffices for every integer vertical bin. Endpoints `s,t` need not
be restricted to a countable set: after name transport the interval identity is pointwise. -/
private lemma vertical_bins (cP : Cov O P) : ∀ᵐ x ∂μ, ∀ z : ℤ, ∀ s t : ℝ,
    mass O.layout P s t (vertical z x) = mass O.layout P (s+z) (t+z) x := by
  apply ae_all_iff.mpr; intro z
  let g : Site := (0,z)
  filter_upwards [cP g] with x hx s t
  let e := O.lineMove.perm g x
  have hmap : (window O.layout P (s+z) (t+z) x).map e.toEmbedding =
      window O.layout P s t (g +ᵥ x) := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_window, mem_window]
    change _ ↔ O.lineMove.perm g x i ∈ O.layout.line (g +ᵥ x) ∧ _
    rw [O.lineMove.live]
    by_cases hi : i ∈ O.layout.line x
    · have hb : O.layout.b (g +ᵥ x) (e i) = O.layout.b x i - z := by
        simpa [e,g,lattice] using O.b_cov g x i hi
      simp only [hi, true_and, hx i hi, e, hb, mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add]
    · simp [hi]
  simpa only [mass, Finset.card_map] using congrArg (fun A : Finset ℕ => (A.card : ℝ)) hmap.symm

private lemma halves {x : X} (hx : ∀ z : ℤ, ∀ s t : ℝ,
    mass O.layout P s t (vertical z x) = mass O.layout P (s+z) (t+z) x) (n : ℕ) :
    birkhoffSum (vertical 1) (mass O.layout P 0 1) n x = mass O.layout P 0 n x ∧
    birkhoffSum (vertical (-1)) (mass O.layout P (-1) 0) n x = mass O.layout P (-(n:ℝ)) 0 x := by
  induction n with
  | zero => simp [mass_self]
  | succ n ih =>
    constructor
    · rw [birkhoffSum_succ, ih.1, iterate_vertical, hx]
      simpa only [mul_one, Int.cast_natCast, zero_add, Nat.cast_succ, add_comm (1:ℝ)] using
        (mass_split O.layout P x (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one)).symm
    · rw [birkhoffSum_succ, ih.2, iterate_vertical, hx]
      simp only [mul_neg, mul_one, Int.cast_neg, Int.cast_natCast, zero_add, Nat.cast_succ]
      rw [show (-1 : ℝ) + -(n:ℝ) = -((n:ℝ)+1) by ring, add_comm]
      exact (mass_split O.layout P x (by linarith : -((n:ℝ)+1) ≤ -(n:ℝ)) (neg_nonpos.mpr (Nat.cast_nonneg n))).symm

/-- The two directional limits can be taken independently. No vertical ergodicity is assumed. -/
private def profile (P : X → ℕ → Prop) (x : X) : ℝ :=
  invCondexp μ (vertical 1) (mass O.layout P 0 1) x +
  invCondexp μ (vertical (-1)) (mass O.layout P (-1) 0) x

private lemma closed_limit (mP : ∀ i, MeasurableSet {x | P x i}) (cP : Cov O P) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (cnt O.layout P n x : ℝ)/n) atTop (𝓝 (profile O P x)) := by
  have hp := birkhoffErgodicTheorem' μ (O.preserving ((0,1) : Site)) (mass_integrable O mP 0 1)
  have hn := birkhoffErgodicTheorem' μ (O.preserving ((0,-1) : Site)) (mass_integrable O mP (-1) 0)
  filter_upwards [hp, hn, vertical_bins O cP] with x hp hn hx
  have h : Tendsto (fun n : ℕ => mass O.layout P (-(n:ℝ)) n x / n) atTop (𝓝 (profile O P x)) := by
    apply (hp.add hn).congr; intro n
    obtain ⟨h1,h2⟩ := halves O hx n
    change birkhoffAverage ℝ (vertical 1) _ n x + birkhoffAverage ℝ (vertical (-1)) _ n x = _
    rw [birkhoffAverage, birkhoffAverage, smul_eq_mul, smul_eq_mul, h1, h2,
        mass_split O.layout P x (neg_nonpos.mpr (Nat.cast_nonneg n)) (Nat.cast_nonneg n)]
    ring
  apply E101CrossUI24.rate_sandwich (U := fun n : ℕ => (window O.layout P (-(n:ℝ)) n x).card) h (k := 1)
  · intro n; apply Finset.card_le_card; intro i hi
    obtain ⟨hi,hb,hp⟩ := mem_ids.mp hi
    obtain ⟨hl,hr⟩ := abs_le.mp hb
    apply mem_window.mpr ⟨hi,hp,?_⟩
    rw [Nat.cast_add, Nat.cast_one]; exact ⟨by linarith,by linarith⟩
  · intro n; apply Finset.card_le_card; intro i hi
    obtain ⟨hi,hp,hl,hr⟩ := mem_window.mp hi
    apply mem_ids.mpr ⟨hi,abs_le.mpr ?_,hp⟩
    rw [Nat.cast_add,Nat.cast_one]; exact ⟨by linarith,by linarith⟩

/-- A masked name anywhere can be moved into `[0,1)` by an integer vertical observer. If
this unit strip had zero intensity, all of its countably many translates would vanish a.e. -/
private lemma unit_mean_pos (mP : ∀ i, MeasurableSet {x | P x i}) (cP : Cov O P)
    (hocc : ∃ᵐ x ∂μ, ∃ i ∈ O.layout.line x, P x i) :
    0 < ∫ x, mass O.layout P 0 1 x ∂μ := by
  by_contra! hn
  have h0 := (integral_eq_zero_iff_of_nonneg (mass_nonneg O.layout P 0 1) (mass_integrable O mP 0 1)).mp
    (le_antisymm hn (integral_nonneg (mass_nonneg _ _ _ _)))
  have hz : ∀ᵐ x ∂μ, ∀ k : ℤ, mass O.layout P 0 1 (vertical k x) = 0 :=
    ae_all_iff.mpr fun k => (O.preserving ((0,k) : Site)).quasiMeasurePreserving.ae h0
  obtain ⟨x, ⟨i,hi,hPi⟩, hz, hx⟩ := (hocc.and_eventually (hz.and (vertical_bins O cP))).exists
  let k := ⌊O.layout.b x i⌋
  have hb : O.layout.b x i ∈ Ico (0+(k:ℝ)) (1+(k:ℝ)) :=
    ⟨by simpa [k] using Int.floor_le (O.layout.b x i), by simpa [k,add_comm] using Int.lt_floor_add_one (O.layout.b x i)⟩
  have hpos := Finset.card_pos.mpr ⟨i,mem_window.mpr ⟨hi,hPi,hb⟩⟩
  exact (Nat.cast_pos (α := ℝ)).mpr hpos |>.ne' ((hx k 0 1).symm.trans (hz k))

/-! Translating the observer by a fixed site changes an intercept by at most this (integer)
margin. It does not matter how the slopes are distributed within their common bound. -/
private def margin (g : Site) : ℕ := ⌈O.M * |(g.1 : ℝ)| + |(g.2 : ℝ)|⌉₊

private lemma forward_le (cP : Cov O P) (g : Site) : ∀ᵐ x ∂μ, ∀ n : ℕ,
    cnt O.layout P n x ≤ cnt O.layout P (n + margin O g) (g +ᵥ x) := by
  filter_upwards [cP g] with x hx n
  apply Finset.card_le_card_of_injOn (O.lineMove.perm g x) ?_ (O.lineMove.perm g x).injective.injOn
  intro i hi
  obtain ⟨hi,hb,hP⟩ := mem_ids.mp hi
  refine mem_ids.mpr ⟨(O.lineMove.live g x i).mpr hi,?_,(hx i hi).mpr hP⟩
  rw [O.b_cov g x i hi,add_sub_assoc,Nat.cast_add]
  apply (abs_add_le ..).trans (add_le_add hb ?_)
  apply le_trans _ (Nat.le_ceil _)
  apply (abs_sub ..).trans (add_le_add ?_ le_rfl)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (O.bound x i hi) (abs_nonneg _)

private lemma profile_invariant (mP : ∀ i, MeasurableSet {x | P x i}) (cP : Cov O P)
    (g : Site) : ∀ᵐ x ∂μ, profile O P (g +ᵥ x) = profile O P x := by
  have hl := closed_limit O mP cP
  have hg := (O.preserving g).quasiMeasurePreserving
  filter_upwards [hl, hg.ae hl, forward_le O cP g, hg.ae (forward_le O cP (-g))] with x hx hxg h1 h2
  have hr (n : ℕ) : cnt O.layout P n (g +ᵥ x) ≤ cnt O.layout P (n + margin O g) x := by
    simpa [margin] using h2 n
  exact tendsto_nhds_unique hxg (E101CrossUI24.rate_sandwich hx hr h1)

private lemma profile_measurable : Measurable (profile O P) := by
  have hm (T : X → X) (f : X → ℝ) : Measurable (invCondexp μ T f) :=
    stronglyMeasurable_condExp.measurable.le (MeasurableSpace.invariants_le T)
  exact (hm _ _).add (hm _ _)

private lemma integral_profile : (∫ x, profile O P x ∂μ) =
    (∫ x, mass O.layout P 0 1 x ∂μ) + ∫ x, mass O.layout P (-1) 0 x ∂μ := by
  unfold profile invCondexp
  rw [integral_add integrable_condExp integrable_condExp,
    integral_condExp (MeasurableSpace.invariants_le _), integral_condExp (MeasurableSpace.invariants_le _)]

/-- Deterministic rate for a measurable covariant mask on the lattice roster. Its positivity
requires only that a masked live name occur with positive probability, somewhere in the sample. -/
theorem unary_rate [ErgodicVAdd Site X μ] (mP : ∀ i, MeasurableSet {x | P x i}) (cP : Cov O P) :
    ∃ a : ℝ, 0 ≤ a ∧
      (∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (cnt O.layout P n x : ℝ)/n) atTop (𝓝 a)) ∧
      ((∃ᵐ x ∂μ, ∃ i ∈ O.layout.line x, P x i) → 0 < a) := by
  have hc : ∃ a : ℝ, profile O P =ᵐ[μ] const X a := by
    apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
    intro U hU
    apply eventuallyConst_set.mp (ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := Site)
      (profile_measurable O hU) ?_)
    intro g
    filter_upwards [profile_invariant O mP cP g] with x hx
    change (profile O P (g +ᵥ x) ∈ U) = (profile O P x ∈ U)
    rw [hx]
  obtain ⟨a,ha⟩ := hc
  have he : a = (∫ x, mass O.layout P 0 1 x ∂μ) + ∫ x, mass O.layout P (-1) 0 x ∂μ := by
    rw [← integral_profile, integral_congr_ae ha]; simp [const]
  have hneg : 0 ≤ ∫ x, mass O.layout P (-1) 0 x ∂μ := integral_nonneg (mass_nonneg _ _ _ _)
  refine ⟨a, he ▸ add_nonneg (integral_nonneg (mass_nonneg _ _ _ _)) hneg, ?_, ?_⟩
  · filter_upwards [closed_limit O mP cP,ha] with x hx heq
    rwa [show a = profile O P x from heq.symm]
  · intro hocc; rw [he]; exact add_pos_of_pos_of_nonneg (unit_mean_pos O mP cP hocc) hneg

end E101LatticeUnary24
