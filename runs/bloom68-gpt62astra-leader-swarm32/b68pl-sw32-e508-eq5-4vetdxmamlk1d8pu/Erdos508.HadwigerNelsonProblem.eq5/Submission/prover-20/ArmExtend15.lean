import Mathlib

/-! # Extending a simplex-valued map across a closed patch -/

open Set
open scoped BigOperators
namespace HN.ArmReroute

/-- Continuous retraction from the coordinate space onto the finite simplex. -/
theorem exists_retraction15 {V : Type*} [Fintype V] [Nonempty V] :
    ∃ r : (V → ℝ) → stdSimplex ℝ V, Continuous r ∧ ∀ g : stdSimplex ℝ V, r g.val = g := by
  classical
  let j : V := Classical.choice ‹Nonempty V›
  let c (g : V → ℝ) (i : V) := max (g i) 0
  let s (g : V → ℝ) := ∑ i, c g i
  let d (g : V → ℝ) := max (1-s g) 0
  let den (g : V → ℝ) := s g + d g
  let v (g : V → ℝ) (i : V) := (c g i + (if i=j then d g else 0)) / den g
  have hden (g) : 0 < den g := by dsimp [den,d]; linarith [le_max_left (1-s g) 0]
  have hv (g) : v g ∈ stdSimplex ℝ V := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · apply div_nonneg _ (hden g).le
      exact add_nonneg (le_max_right _ _) (by split_ifs; exact le_max_right _ _; rfl)
    · simp [v, ← Finset.sum_div, Finset.sum_add_distrib]
      change den g / den g = 1
      exact div_self (hden g).ne'
  refine ⟨fun g ↦ ⟨v g,hv g⟩, ?_, ?_⟩
  · apply Continuous.subtype_mk
    apply continuous_pi; intro i
    apply Continuous.div _ _ (fun g ↦ (hden g).ne')
    · by_cases h : i=j <;> simp only [h, if_true, if_false, c, d, s] <;> fun_prop
    · dsimp [den, s, d, c]; fun_prop
  · intro g
    have hc (i) : c g.val i = g.val i := max_eq_left (g.2.1 i)
    have hs : s g.val = 1 := by simpa only [s,hc] using g.2.2
    have hd : d g.val = 0 := by simp [d, hs]
    apply Subtype.ext; ext i
    change v g.val i = g.val i
    simp [v,hc,hd,den,hs]

/-- Continuous maps from a closed subset of a metric space to a simplex extend. -/
theorem extend {X V : Type*} [MetricSpace X] [Fintype V] [Nonempty V] (K : Set X)
    (hK : IsClosed K) (g : K → stdSimplex ℝ V) (hg : Continuous g) :
    ∃ f : X → stdSimplex ℝ V, Continuous f ∧ ∀ x : K, f x = g x := by
  obtain ⟨r,hr,hrg⟩ := exists_retraction15 (V := V)
  let g' : C(K,V→ℝ) := ⟨fun x ↦ (g x).val,continuous_subtype_val.comp hg⟩
  obtain ⟨F,hF⟩ := g'.exists_restrict_eq hK
  refine ⟨r ∘ F,hr.comp F.continuous,fun x ↦ ?_⟩
  have hf : F x = (g x).val := DFunLike.congr_fun hF x
  simpa only [Function.comp_apply,hf] using hrg (g x)

end HN.ArmReroute