import Submission.Measure24.Greedy3Swap

/-! # Borel unit-independent maximalization up to null sets

Starting with `A` independent for almost every directed unit edge, insert
new points from the angular zero-mask in one small ball at a time.  The
symmetry of the edge measure is used before taking the union: zero outgoing
old neighbors from a new point also rules out incoming old neighbors a.e.
-/

open Set Filter Metric MeasureTheory TopologicalSpace
namespace Measure24

private theorem extend_ball {M : Set ℂ} (hM : MeasurableSet M) (hi : AEIndependent M) (b : ℂ) :
    MeasurableSet (M ∪ (ball b (1/3:ℝ) ∩ {x | g M x = 0})) ∧
    AEIndependent (M ∪ (ball b (1/3:ℝ) ∩ {x | g M x = 0})) := by
  let V := ball b (1/3:ℝ) ∩ {x | g M x = 0}
  have hV : MeasurableSet V := measurableSet_ball.inter
    (measurableSet_eq_fun (measurable_g hM) measurable_const)
  refine ⟨hM.union hV, ?_⟩
  have hv : Rel V M := (rel_iff_g_zero V M).mpr (.of_forall fun _ hx ↦ hx.2)
  have hm : Rel M V := rel_swap hV hM hv
  have hvv : AEIndependent V := aeIndependent_of_independent (by
    intro x hx y hy h
    have h₁ : dist x b < 1/3 := hx.1
    have h₂ : dist y b < 1/3 := hy.1
    linarith [dist_triangle_right x y b])
  filter_upwards [hi,hv,hm,hvv] with x hx hxv hxm hxvv
  filter_upwards [hx,hxv,hxm,hxvv] with t ht htv htm htvv
  show x ∈ M ∪ V → x + α t ∉ M ∪ V
  intro h1 h2
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact ht h1 h2
  · exact htm h1 h2
  · exact htv h1 h2
  · exact htvv h1 h2

private theorem aeIndependent_iUnion_nat {U : ℕ → Set ℂ} (mono : Monotone U)
    (hi : ∀ n, AEIndependent (U n)) : AEIndependent (⋃ n, U n) := by
  have hh : ∀ᵐ x : ℂ, ∀ n : ℕ, ∀ᵐ t : ℝ ∂σ, x ∈ U n → x + α t ∉ U n :=
    ae_all_iff.mpr hi
  filter_upwards [hh] with x hx
  filter_upwards [ae_all_iff.mpr hx] with t ht h1 h2
  obtain ⟨i, hi⟩ := mem_iUnion.mp h1
  obtain ⟨j, hj⟩ := mem_iUnion.mp h2
  exact ht (max i j) (mono (le_max_left i j) hi) (mono (le_max_right i j) hj)

/-- Enlarge a measurable a.e.-independent set to another such set containing
its entire angular zero mask and agreeing with that mask at a.e. sites. -/
theorem exists_maximal_zero_mask {A : Set ℂ} (hA : MeasurableSet A) (hI : AEIndependent A) :
    ∃ M : Set ℂ, A ⊆ M ∧ MeasurableSet M ∧ AEIndependent M ∧
      {x | g M x = 0} ⊆ M ∧ M =ᵐ[volume] {x | g M x = 0} := by
  classical
  obtain ⟨seq, hseq⟩ := exists_dense_seq ℂ
  let U : ℕ → Set ℂ := Nat.rec A fun n B ↦ B ∪
    (ball (seq n) (1/3:ℝ) ∩ {x | g B x = 0})
  have hmono : Monotone U := monotone_nat_of_le_succ fun n ↦ fun _ h ↦ Or.inl h
  have hUI : ∀ n, MeasurableSet (U n) ∧ AEIndependent (U n) := by
    intro n
    induction n with
    | zero => exact ⟨hA,hI⟩
    | succ n ih => exact extend_ball ih.1 ih.2 (seq n)
  let M := ⋃ n, U n
  have hMM : MeasurableSet M := .iUnion fun n ↦ (hUI n).1
  have hMI : AEIndependent M := aeIndependent_iUnion_nat hmono fun n ↦ (hUI n).2
  have hsub : {x | g M x = 0} ⊆ M := by
    intro x hx
    obtain ⟨n, hn⟩ := hseq.exists_dist_lt x (show (0:ℝ)<1/3 by norm_num)
    have hz : g (U n) x = 0 := by
      apply (g_zero_iff (hUI n).1 x).2
      exact ((g_zero_iff hMM x).1 hx).mono fun t ht hu ↦ ht (mem_iUnion.mpr ⟨n,hu⟩)
    exact mem_iUnion.mpr ⟨n+1, Or.inr ⟨hn,hz⟩⟩
  refine ⟨M, fun x hx ↦ mem_iUnion.mpr ⟨0,hx⟩, hMM, hMI, hsub, ?_⟩
  filter_upwards [(aeIndependent_iff_g_zero M).mp hMI] with x hx
  exact propext ⟨hx, @hsub x⟩

end Measure24
#print axioms Measure24.exists_maximal_zero_mask
