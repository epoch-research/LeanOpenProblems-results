import Submission.E101.Camera.BreadthCut
import Submission.E101.Camera.BreadthCluster
import Submission.E101.Process.Core

/-! # Stationarizing a whole-row color

A marked port lies in `S` on every retained row. Any two other ports define
the same color `S + kq` and determine the row by physical pair uniqueness.
Apply the square-root cluster estimate in one passing crop, then pass the
whole-row test to a fresh fixed-marginal extension. -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Module Submodule Finset Function Filter
open scoped Classical
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m d : ℕ} (M : Model k m μ gap X)

def contained (q : Flag → V k m) (T : Flat k m) (s : Finset Cell) : Finset Cell := s.filter fun p => ∀ a : Role, q (p,a) ∈ T

theorem measurable_contained {T : Ω → Flat k m} (mT : Measurable T) {s : Ω → Finset Cell} (ms : Measurable s) :
    Measurable fun z => contained (M.q z) (T z) (s z) := by
  apply measurable_finset_iff.mpr; intro p; simp only [contained,mem_filter]; exact ((measurable_finset_iff.mp ms) p).and
    (.forall fun a => (measurable_of_countable (fun x : V k m × Flat k m => x.1 ∈ x.2)).comp ((M.read (p,a)).prodMk mT))

omit [Countable k] in
private theorem crop_color {q : Flag → V k m} {x : Code} {S : Flat k m} {a : Role} {s : Finset Cell} {n : ℕ}
    (hx : NameLaw x) (lift : PatchLiftable x) (hs : s ⊆ Core.liveRows n x)
    (named : ∀ i j, x.same i j = true → RayEq (q i) (q j))
    (pair : ∀ p ∈ s, ∀ b, a ≠ b → pencil q p = span k (Set.range ![q (p,a),q (p,b)]))
    (hit : ∀ p ∈ s, q (p,a) ∈ S) : ∃ T : Flat k m, finrank k T ≤ finrank k S+1 ∧
    (s.card:ℝ) ≤ (Core.names (Core.table n x) s).card * Real.sqrt ((contained q T s).card:ℝ) := by
  obtain ⟨b,c,hab,hac,hbc⟩ := (show ∀ a : Role, ∃ b c : Role, a ≠ b ∧ a ≠ c ∧ b ≠ c by decide) a
  let bank j p := repOf x (p,j)
  let C i := color S (q i)
  let N := Core.names (Core.table n x) s
  have live p (hp : p ∈ s) := (Core.mem_liveRows.mp (hs hp)).2
  have name j p (hp : p ∈ s) : bank j p ∈ N := Core.mem_names.mpr ⟨p,hp,Core.mem_table.mpr ⟨(Core.mem_liveRows.mp (hs hp)).1,j,rfl⟩⟩
  have read' j p (hp : p ∈ s) : C (bank j p) = color S (q (p,j)) :=
    (color_congr (named _ _ (hx.same_repOf (i := (p,j)) (live p hp))) S).symm
  have eqn p (hp : p ∈ s) : C (bank b p) = C (bank c p) := by
    rw [read' b p hp, read' c p hp]; exact same_color (pair p hp b hab) (pair p hp c hac) (hit p hp)
  by_cases hon : s.Nonempty
  · obtain ⟨T,hT,ht⟩ := (cluster s N (bank b) (bank c) C (name b) (name c) eqn (by
      intro p hp t ht eqn'; exact eq_of_two lift (live p hp) (live t ht) hbc
        ((hx.same_iff_repOf_eq (i := (p,b)) (j := (t,b)) (live p hp) (live t ht)).2 (congrArg Prod.fst eqn'))
        ((hx.same_iff_repOf_eq (i := (p,c)) (j := (t,c)) (live p hp) (live t ht)).2 (congrArg Prod.snd eqn')))).2 hon
    obtain ⟨i,_,rfl⟩ := mem_image.mp hT
    refine ⟨C i,?_,ht.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr (card_le_card ?_))) (Nat.cast_nonneg _))⟩
    · by_cases hi : q i ∈ S
      · change finrank k (S ⊔ span k {q i} : Flat k m) ≤ _
        rw [sup_eq_left.mpr (show span k {q i} ≤ S from (span_singleton_le_iff_mem ..).mpr hi)]; omega
      · exact (Submodule.finrank_sup_span_singleton hi).le
    · intro p hp; obtain ⟨hp,he⟩ := mem_filter.mp hp
      rw [read' b p hp] at he; exact mem_filter.mpr ⟨hp,fun j => he ▸ color_contains (pair p hp b hab) (hit p hp) (subset_span ⟨j,rfl⟩)⟩
  · exact ⟨⊥,by simp,by simp [not_nonempty_iff_eq_empty.mp hon,contained]⟩

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

theorem select_color (hg : 0 < gap) {S : Ω → Flat k m} {a : Role}
    (rank : ∀ᵐ z ∂μ, finrank k (S z) ≤ d) (touch : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → M.q z (p,a) ∈ S z) :
    ∃ ν : ProbabilityMeasure (Ω × Keep.Bits), Selection M univ (d+1) ν := by
  obtain ⟨Q⟩ := Core.exists_source M.drawing hg
  let ρ := ∫ z, liveAtZero (X z) ∂μ
  have hρ : 0 < ρ := M.drawing.active
  let P n z (T : Flat k m) := finrank k T ≤ d+1 ∧ ((Q.cells n z).card:ℝ) ≤ Q.B*n * Real.sqrt ((contained (M.q z) T (Q.cells n z)).card:ℝ)
  have mcard {s : Ω → Finset Cell} (ms : Measurable s) : Measurable fun z => ((s z).card:ℝ) := (measurable_of_countable (fun u : Finset Cell => (u.card:ℝ))).comp ms
  choose T mT hT using fun n => countable_choice (P n) fun T => measurable_const.and <|
    measurableSet_setOfPred.mp (measurableSet_le (mcard (Q.measurable_cells n)) (measurable_const.mul (Real.continuous_sqrt.measurable.comp
      (mcard (measurable_contained M (T := fun _ => T) measurable_const (Q.measurable_cells n))))))
  have ok n : ∀ᵐ z ∂μ, P n z (T n z) := by
    filter_upwards [M.names,M.pairs,M.drawing.liftable,M.drawing.valid,rank,touch] with z named pair lift v hr hi
    let hs := Q.sub_liveRows n z
    obtain ⟨U,hU,hn⟩ := crop_color v.nameLaw lift hs
      (fun i j e => (named i j (v.same_data e).1 (v.same_data e).2.1).2 e)
      (fun p hp b hb => (pair p (Core.mem_liveRows.mp (hs hp)).2 a b hb).2)
      (fun p hp => hi p (Core.mem_liveRows.mp (hs hp)).2)
    exact hT n z ⟨U,hU.trans (Nat.add_le_add_right hr 1),hn.trans (mul_le_mul_of_nonneg_right (Q.width n z) (Real.sqrt_nonneg _))⟩
  let rows n z := contained (M.q z) (T n z) (Q.cells n z)
  let b n z := Keep.ofFinset (rows n z)
  have mr n : Measurable (rows n) := measurable_contained M (mT n) (Q.measurable_cells n)
  have mb n : Measurable (b n) := Keep.measurable_ofFinset fun p => ((measurable_finset_iff.mp (mr n)) p).setOf
  have sub n z : rows n z ⊆ Q.cells n z := filter_subset ..
  have win n z : Q.cells n z ⊆ rootWindow n := (Q.sub_liveRows n z).trans ((filter_subset ..).trans (Core.square_sub_root n))
  let K := Q.B^2 / (4*ρ)
  have hB := Q.B_pos
  have hK : 0 < K := by dsimp [K]; positivity
  refine select_of_density (r := id) tendsto_id mb (M := M) (fun n => .of_forall fun z p hp =>
    (Core.mem_liveRows.mp (Q.sub_liveRows n z (sub n z (Keep.ofFinset_apply.mp hp)))).2)
    (fun n => (ok n).mono fun z h => ⟨T n z,h.1,fun p hp a _ => (mem_filter.mp (Keep.ofFinset_apply.mp hp)).2 a⟩)
    (δ := ρ/(49*K)) (by positivity) ?_
  filter_upwards [Q.expected,eventually_ge_atTop 1] with n hn h1
  have hdom : ∀ᵐ z ∂μ, ((Q.cells n z).card:ℝ) ≤ ρ*n^2 + K*((rows n z).card:ℝ) := by
    filter_upwards [ok n] with z hz; apply hz.2.trans
    let t := ((rows n z).card:ℝ)
    have et : (Real.sqrt t)^2 = t := Real.sq_sqrt (Nat.cast_nonneg _)
    change Q.B*n*√t ≤ ρ*n^2 + (Q.B^2/(4*ρ))*t
    have eqn : Q.B^2/(4*ρ)*t = Q.B^2*t/(4*ρ) := by ring
    rw [eqn,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 4*ρ)]
    nlinarith only [sq_nonneg (2*ρ*n-Q.B*Real.sqrt t),congrArg (fun v => Q.B^2*v) et]
  have ir := Core.integrable_card (μ := μ) (mr n) (fun z => card_le_card ((sub n z).trans (win n z)))
  have hh := integral_mono_ae (Core.integrable_card (μ := μ) (Q.measurable_cells n) (fun z => card_le_card (win n z)))
    ((integrable_const (ρ*(n:ℝ)^2)).add (ir.const_mul K)) hdom
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const _) (ir.const_mul K),integral_const,probReal_univ,one_smul,integral_const_mul] at hh
  have cnt z : Keep.count (rootWindow n) (b n z) = (rows n z).card := by
    change Keep.count _ (Keep.ofFinset (rows n z)) = _; rw [Keep.count_ofFinset,inter_eq_right.mpr ((sub n z).trans (win n z))]
  rw [Keep.integral_density_eq_count_div]; simp only [id_eq,cnt]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (rootWindow_nonempty _).card_pos)).mpr
  have area : ((rootWindow n).card:ℝ) ≤ 49*(n:ℝ)^2 := by exact_mod_cast (rootWindow_card_bounds h1).2
  calc _ ≤ _ := mul_le_mul_of_nonneg_left area (by positivity : 0 ≤ ρ/(49*K))
       _ = ρ*(n:ℝ)^2/K := by ring
       _ ≤ _ := (div_le_iff₀ hK).mpr (by change (2*ρ)*(n:ℝ)^2 ≤ _ at hn; linarith)

end
end E101.Camera.Breadth
