import Submission.ResampleBase

/-! Finite resampling, and its consequences for independent coordinates. -/
namespace Erdos66.Law
open Finset
noncomputable section

variable {X Y Z V W : Type}

/-- The law concentrated at a single point. -/
def point (x : X) : Law X where
  avg g := g x
  repr := ⟨{x}, fun _ ↦ 1, fun _ _ ↦ zero_le_one, by simp, fun _ ↦ by simp⟩

open scoped Classical in
/-- Apply `f` to two independent samples. We sum weights over each fiber of `f`
since distinct pairs may have the same image. -/
def combine (μ : Law X) (ν : Law Y) (f : X → Y → Z) : Law Z where
  avg g := μ.avg fun x ↦ ν.avg fun y ↦ g (f x y)
  repr := by
    obtain ⟨s, w, hw, sw, hμ⟩ := μ.repr
    obtain ⟨t, v, hv, sv, hν⟩ := ν.repr
    let F (p : X × Y) := f p.1 p.2
    let u (p : X × Y) := w p.1 * v p.2
    refine ⟨(s ×ˢ t).image F, fun z ↦ ∑ p ∈ s ×ˢ t with F p = z, u p, ?_, ?_, ?_⟩
    · intro z _
      refine sum_nonneg fun p hp ↦ ?_
      obtain ⟨hx, hy⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mul_nonneg (hw _ hx) (hv _ hy)
    · calc
        _ = ∑ p ∈ s ×ˢ t, u p := sum_fiberwise_of_maps_to (fun _ ↦ mem_image_of_mem F) u
        _ = 1 := by simp [sum_product, u, ← mul_sum, sv, sw]
    · intro g
      calc
        _ = ∑ p ∈ s ×ˢ t, u p * g (F p) := by
          simp only [hμ, hν, sum_product, mul_sum, u, F, mul_assoc]
        _ = _ := by
          symm
          refine sum_image' _ fun p _ ↦ ?_
          rw [sum_mul]
          exact sum_congr rfl fun q hq ↦ by rw [(mem_filter.mp hq).2]

open scoped Classical in
/-- Resample the coordinates of `s` one at a time, leaving all other coordinates fixed. -/
theorem resampling : Resample := by
  intro V W s L
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨point, fun _ i hi ↦ (notMem_empty i hi).elim,
      fun ω _ _ h ↦ h ω fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  | @insert i s hi ih =>
    obtain ⟨ν, hind, hsupp, havg⟩ := ih
    refine ⟨fun ω ↦ combine (ν ω) (L i) (fun x y ↦ Function.update x i y), ?_, ?_, ?_⟩
    · intro ω j hj f
      simp only [combine]
      rcases mem_insert.mp hj with rfl | hj
      · simp only [Function.update_idem, avg_const]
      · -- An earlier coordinate can be resampled before the new one.
        have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
        rw [hind ω j hj]
        apply congrArg (ν ω).avg
        funext x
        simp only [Function.update_comm hji]
        exact (L j).avg_comm (L i) _
    · intro ω f g hfg
      simp only [combine]
      apply hsupp ω
      intro x hx
      apply congrArg (L i).avg
      funext y
      apply hfg
      intro j hj
      rw [mem_insert, not_or] at hj
      rw [Function.update_of_ne hj.1, hx j hj.2]
    · intro μ hμ f
      simp only [combine]
      rw [havg μ (hμ.mono (subset_insert i s))]
      exact (hμ i (mem_insert_self i s) f).symm

theorem independent [Nonempty W] (s : Finset V) (L : V → Law W) :
    ∃ μ : Law (V → W), μ.Indep s L := by
  obtain ⟨ν, hind, _⟩ := resampling s L
  obtain ⟨w⟩ := ‹Nonempty W›
  exact ⟨ν (fun _ ↦ w), hind _⟩

variable {s : Finset V} {L : V → Law W} {μ : Law (V → W)}

open scoped Classical in
/-- A bound for every fixed outside configuration also holds before resampling. -/
theorem Indep.resample_bound (hi : μ.Indep s L) (P : (V → W) → Prop) (a : ℝ)
    (h : ∀ ω : V → W, ∀ ν : Law (V → W), ν.Indep s L →
      ν.prob (fun x ↦ (∀ i ∉ s, x i = ω i) ∧ P x) ≤ a) : μ.prob P ≤ a := by
  obtain ⟨ν, hind, hsupp, havg⟩ := resampling s L
  unfold prob
  rw [← havg μ hi, ← μ.avg_const a]
  refine μ.avg_mono fun ω ↦ ?_
  refine le_of_eq_of_le ?_ (h ω (ν ω) (hind ω))
  apply hsupp ω
  intro x hx
  simp only [and_iff_right hx]

open scoped Classical in
/-- Coordinatewise conditions on independent coordinates have product probability. -/
theorem Indep.prob_conj (hi : μ.Indep s L) (P : V → W → Prop) :
    μ.prob (fun x ↦ ∀ i ∈ s, P i (x i)) = ∏ i ∈ s, (L i).prob (P i) := by
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | @insert i s his ih =>
    rw [prod_insert his, ← ih (hi.mono (subset_insert i s)), mul_comm]
    unfold prob
    rw [hi i (mem_insert_self i s), ← avg_mul]
    apply congrArg μ.avg
    funext x
    have hrest (y : W) : (∀ j ∈ s, P j (Function.update x i y j)) ↔ ∀ j ∈ s, P j (x j) := by
      refine forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj his)]
    rw [mul_comm, ← avg_mul]
    apply congrArg (L i).avg
    funext y
    by_cases hy : P i y <;> simp [hrest, hy]

end
end Erdos66.Law
