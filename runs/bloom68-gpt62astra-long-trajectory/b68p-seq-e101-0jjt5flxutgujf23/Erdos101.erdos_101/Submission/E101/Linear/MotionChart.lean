import Submission.E101.Linear.MotionMeasurable

/-!
# Exhausting finite restrictions

A uniform bound on finite lists of retained evaluations gives a genuinely
finite-dimensional restriction of full motions, not merely a bound on Lean's
`finrank` (which by itself would also allow infinite dimension). A chart is a
finite list of the actual evaluation indices. Over a countable measurable
presentation the first successful chart in any supplied enumeration is Borel.
-/

namespace E101.Motion

open Module Submodule LinearMap Set

noncomputable section

variable {J X T : Type*} {n : ℕ}

/-- Independent modulo parent equations, and spanning all of the requested
(possibly infinitely many) readings modulo those same equations. -/
def IsReadChart (R : System J X) (a : T → Sparse X) (f : Fin n → T) : Prop :=
  LinearIndependent ℝ (((rowSpan R).mkQ ∘ a) ∘ f) ∧
  ∀ i, (rowSpan R).mkQ (a i) ∈ span ℝ (((rowSpan R).mkQ ∘ a) '' Set.range f)

theorem exists_readChart_of_bounded (R : System J X) (a : T → Sparse X) (r : ℕ)
    (h : ∀ n (f : Fin n → T), readRank R (a ∘ f) ≤ r) :
    ∃ n ≤ r, ∃ f : Fin n → T, IsReadChart R a f := by
  classical
  let v := (rowSpan R).mkQ ∘ a
  have small {k} (f : Fin k → T) (hf : LinearIndependent ℝ (v ∘ f)) : k ≤ r := by
    have H := h k f
    rw [readRank_eq] at H
    change finrank ℝ (span ℝ (Set.range (v ∘ f))) ≤ r at H
    rwa [finrank_span_eq_card hf, Fintype.card_fin] at H
  obtain ⟨κ, b, _, hsp, hli⟩ := exists_linearIndependent' ℝ v
  rcases finite_or_infinite κ with hfin | hinf
  · let _ := Fintype.ofFinite κ
    let e := (Fintype.equivFin κ).symm
    have hi : LinearIndependent ℝ (v ∘ (b ∘ e)) := hli.comp e e.injective
    refine ⟨_, small _ hi, b ∘ e, hi, fun i => ?_⟩
    change v i ∈ span ℝ (v '' Set.range (b ∘ e))
    rw [e.surjective.range_comp, ← Set.range_comp, hsp]
    exact subset_span (Set.mem_range_self i)
  · let g : Fin (r+1) → κ := (Infinite.natEmbedding κ) ∘ Fin.val
    have hi : LinearIndependent ℝ (v ∘ (b ∘ g)) :=
      hli.comp g ((Infinite.natEmbedding κ).injective.comp Fin.val_injective)
    exact False.elim (Nat.not_succ_le_self r (small _ hi))

/-- Read the chart coordinates of an already restricted full motion. -/
def chartMap (R : System J X) (a : T → Sparse X) (f : Fin n → T) :
    LinearMap.range (read R a) →ₗ[ℝ] (Fin n → ℝ) := (funLeft ℝ ℝ f).comp (LinearMap.range (read R a)).subtype

theorem chartMap_bijective (R : System J X) (a : T → Sparse X) (f : Fin n → T)
    (hf : IsReadChart R a f) : Function.Bijective (chartMap R a f) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp <| LinearMap.ker_eq_bot'.mpr ?_
    rintro ⟨_, w, rfl⟩ hz
    have hk : span ℝ (((rowSpan R).mkQ ∘ a) '' Set.range f) ≤ ker (fullEquivDual R w) := by
      rw [span_le, ← Set.range_comp]
      rintro _ ⟨i, rfl⟩
      change fullEquivDual R w ((rowSpan R).mkQ (a (f i))) = 0
      rw [fullEquivDual_mkQ, ← read_apply R a w (f i)]
      exact congrFun hz i
    apply Subtype.ext; funext i
    change read R a w i = 0
    rw [read_apply, ← fullEquivDual_mkQ R w]
    exact hk (hf.2 i)
  · have hi : LinearIndependent ℝ ((rowSpan R).mkQ ∘ (a ∘ f)) := hf.1
    have hr : readRank R (a ∘ f) = n := by rw [readRank_eq, finrank_span_eq_card hi, Fintype.card_fin]
    intro z
    obtain ⟨w, hw⟩ := range_eq_top.mp (eq_top_of_finrank_eq (hr.trans (Module.finrank_fin_fun ℝ).symm)) z
    refine ⟨⟨_, (read R a).mem_range_self w⟩, ?_⟩
    funext i
    change read R a w (f i) = z i
    simpa only [read_apply, Function.comp_apply] using congrFun hw i

/-- Actual finite dimensionality of the retained parent restrictions. -/
theorem finiteDimensional_of_bounded (R : System J X) (a : T → Sparse X) (r : ℕ)
    (h : ∀ n (f : Fin n → T), readRank R (a ∘ f) ≤ r) :
    FiniteDimensional ℝ (LinearMap.range (read R a)) ∧ readRank R a ≤ r := by
  obtain ⟨n, hn, f, hf⟩ := exists_readChart_of_bounded R a r h
  let e := LinearEquiv.ofBijective _ (chartMap_bijective R a f hf)
  exact ⟨Module.Finite.equiv e.symm, (e.finrank_eq.trans (Module.finrank_fin_fun ℝ)).le.trans hn⟩

section Borel

variable {Ω : Type*} [MeasurableSpace Ω] [Countable J] [Countable X] [Countable T]
    (R : Ω → System J X) (a : Ω → T → Sparse X) (hR : MeasurableRows R) (ha : MeasurableRows a)

include hR ha

theorem measurable_isReadChart (f : Fin n → T) : Measurable fun ω => IsReadChart (R ω) (a ω) f := by
  refine Measurable.and ?_ (.forall fun i => measurable_mkQ_mem_span R a _ _ hR ha (ha i))
  simpa only [linearIndepOn_univ_iff, Function.comp_def] using
    measurable_linearIndepOn R (fun ω j => a ω (f j)) Set.univ hR (fun j => ha (f j))

/-- The first passing chart (a number in a fixed chart enumeration). There is
no claim that this choice of coordinates is invariant under a relabelling. -/
theorem exists_measurable_first_chart (r : ℕ)
    (h : ∀ ω n (f : Fin n → T), readRank (R ω) (a ω ∘ f) ≤ r)
    (enum : ℕ → (k : ℕ) × (Fin k → T)) (he : Function.Surjective enum) :
    ∃ k : Ω → ℕ, Measurable k ∧ ∀ ω,
      ((enum (k ω)).1 ≤ r ∧ IsReadChart (R ω) (a ω) (enum (k ω)).2) ∧
      ∀ m < k ω, ¬((enum m).1 ≤ r ∧ IsReadChart (R ω) (a ω) (enum m).2) := by
  classical
  let good ω m := (enum m).1 ≤ r ∧ IsReadChart (R ω) (a ω) (enum m).2
  have ex (ω) : ∃ m, good ω m := by
    obtain ⟨k, hk, f, hf⟩ := exists_readChart_of_bounded _ _ r (h ω)
    obtain ⟨m, hm⟩ := he ⟨k, f⟩
    refine ⟨m, ?_⟩
    unfold good; rw [hm]; exact ⟨hk, hf⟩
  exact ⟨fun ω => Nat.find (ex ω), measurable_find ex fun m =>
    (measurable_const.and (measurable_isReadChart R a hR ha (enum m).2)).setOf,
    fun ω => ⟨Nat.find_spec (ex ω), fun _ => Nat.find_min (ex ω)⟩⟩

end Borel
end

end E101.Motion
