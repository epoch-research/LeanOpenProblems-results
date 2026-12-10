import Submission.E101.Camera.BreadthDescent
import Submission.E101.Camera.BreadthAffine

/-! # Freeze the ordered outsider fraction on positive true rows -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Module Submodule Finset Function Filter
open scoped Classical
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m r : ℕ} {M : Model k m μ gap X}

abbrev slots (q : Flag → V k m) (σ : Equiv.Perm Role) (p : Cell) (i : Role) := q (p,σ i)

omit [Countable k] in
theorem Hyper.covector (H : Hyper M r) : ∀ᵐ z ∂μ, ∃ f : V k m →ₗ[k] k, M.carrier z ⊓ LinearMap.ker f = H.space z ∧
    ∀ p, (X z).live p = true → ∀ a : Role, f (M.q z (p,a)) = 0 ↔ a = H.port := by
  filter_upwards [H.codim,H.rank,H.one,H.sub] with z dim hr one sub
  obtain ⟨f,hf⟩ := exists_covector sub (dim.trans hr.symm); refine ⟨f,hf,fun p hp a => ?_⟩
  rw [← one p hp,← hf]; exact ⟨fun e => ⟨mem_rowSpan (q := M.q z) (p := p) hp (mem_univ a),e⟩,And.right⟩

/-- All good-row tests are intrinsic; changing chart cannot bias the chosen
fraction. Countability enters in freezing *one coefficient across scales*. -/
def At (M : Model k m μ gap X) (σ : Equiv.Perm Role) (α : k) (z : Ω) (p : Cell) :=
  (X z).live p = true ∧ Frame (slots (M.q z) σ p) α

theorem measurable_at (σ : Equiv.Perm Role) (α : k) (p : Cell) : Measurable fun z => At M σ α z p :=
  (((measurable_pi_apply p).comp M.measurable_live).eq_const true).and ((measurable_of_countable (fun v : Role → V k m => Frame v α)).comp
    (measurable_pi_lambda _ fun j => M.read (p,σ j)))

omit [Countable k] in
theorem at_move (σ : Equiv.Perm Role) (α : k) (g : Cell) : ∀ᵐ z ∂μ, ∀ p, At M σ α (g +ᵥ z) p ↔ At M σ α z (g+p) := by
  filter_upwards [M.transport g,M.drawing.equivariant g] with z h hx p
  unfold At; rw [hx,Code.shift_live]; exact and_congr_right fun _ => frame_iff (M.move g z) (fun j => h (p,σ j))

variable [IsProbabilityMeasure μ]

theorem freeze (H : Hyper M r) : ∃ (σ : Equiv.Perm Role) (α : k), σ 3 = H.port ∧ α ≠ 0 ∧ 1-α ≠ 0 ∧
    0 < μ.real {z | At M σ α z 0} := by
  let σ := Equiv.swap (3 : Role) H.port
  have ed : σ 3 = H.port := Equiv.swap_apply_left ..
  have any : ∀ᵐ z ∂μ, (X z).live 0 = true → ∃ α : k, α ≠ 0 ∧ 1-α ≠ 0 ∧ At M σ α z 0 := by
    filter_upwards [H.covector,M.pairs] with z ⟨f,_,hf⟩ pair hl
    obtain ⟨α,ha,hb,fr⟩ := exists_frame (v := slots (M.q z) σ 0) (P := pencil (M.q z) 0)
      (fun i j hij => pair 0 hl (σ i) (σ j) (σ.injective.ne hij)) (fun i => subset_span ⟨σ i,rfl⟩) f
      (fun i ne h => ne (σ.injective (((hf 0 hl (σ i)).1 h).trans ed.symm))) ((hf 0 hl _).2 ed)
    exact ⟨α,ha,hb,hl,fr⟩
  refine ⟨σ,?_⟩; by_contra! none
  have no (α : k) : ∀ᵐ z ∂μ, α ≠ 0 → 1-α ≠ 0 → ¬ At M σ α z 0 := by
    by_cases ha : α = 0; · exact .of_forall fun _ h => (h ha).elim
    by_cases hb : 1-α = 0; · exact .of_forall fun _ _ h => (h hb).elim
    have zero := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (le_antisymm (none α ed ha hb) measureReal_nonneg)
    have ae : ∀ᵐ z ∂μ, ¬ At M σ α z 0 := by simpa only [ae_iff,not_not] using zero
    exact ae.mono fun _ h _ _ => h
  have live : ∃ᵐ z ∂μ, (X z).live 0 = true := frequently_ae_iff.mpr M.drawing.liveEvent_pos.ne'
  obtain ⟨z,hl,h,n⟩ := (live.and_eventually (any.and (ae_all_iff.mpr no))).exists
  obtain ⟨α,ha,hb,hf⟩ := h hl; exact n _ ha hb hf

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω]

def calibratedCut (σ : Equiv.Perm Role) (α : k) (mass : 0 < μ.real {z | At M σ α z 0}) :=
  rowCut M (fun p => measurable_at σ α p) (at_move σ α) (.of_forall fun _ _ h => h.1) mass

omit [StandardBorelSpace Ω] in
/-- A dense finite crop with linear name budget on an arbitrarily specified
conull locus. The constants do not depend on the radius or the null set. -/
theorem dense_crops (D : IsDrawing μ gap X) (hg : 0 < gap) : ∃ δ > (0:ℝ), ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ G : Ω → Prop, (∀ᵐ z ∂μ, G z) → ∃ z, G z ∧ ∃ P : Finset Cell, P ⊆ Core.liveRows n (X z) ∧
    δ*n^2 ≤ (P.card:ℝ) ∧ ((Core.names (Core.table n (X z)) P).card:ℝ) ≤ B*n := by
  obtain ⟨Q⟩ := Core.exists_source D hg
  refine ⟨_,mul_pos (by norm_num : (0:ℝ) < 2) D.active,_,Q.B_pos,?_⟩
  filter_upwards [Q.expected] with n hn G hG
  have hi := Core.integrable_card (μ := μ) (Q.measurable_cells n) fun z => card_le_card ((Q.sub_liveRows n z).trans (filter_subset ..))
  obtain ⟨z,h,le⟩ := exists_notMem_null_integral_le hi (ae_iff.mp hG)
  exact ⟨z,not_not.mp h,Q.cells n z,Q.sub_liveRows n z,hn.trans le,Q.width n z⟩

end
end E101.Camera.Breadth
