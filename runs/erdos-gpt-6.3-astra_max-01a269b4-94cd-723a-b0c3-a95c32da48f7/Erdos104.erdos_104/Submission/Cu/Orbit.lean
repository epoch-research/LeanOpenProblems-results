import Submission.Cu.Base
import Submission.Cu.OrbitRoots

/-! Galois sheets of the incidence over a generic vertex. -/
noncomputable section
namespace Erdos104.Cu

namespace Orbit
open Polynomial
open scoped Polynomial.Bivariate
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
variable {k : Subfield K} [Countable k] {p a b : Pt K} {F : k[X][Y]}

/-- The intersection with the defining curve is exactly one orbit over the vertex. -/
theorem sheet_iff (hp : plane k p) (ha : Arc k a) (hi : onC a p) (hF : Irreducible F)
    (hr : ev k a.1 a.2 F = 0) : b ∈ sheet k p a ↔ onC b p ∧ ev k b.1 b.2 F = 0 := by
  constructor
  · rintro ⟨σ, h₁, h₂, h₃, h₄⟩
    constructor
    · have h := congrArg σ (show (p.1 - a.1) * (p.2 - a.2) = 1 from hi)
      rwa [map_mul, map_sub, map_sub, h₁, h₂, h₃, h₄, map_one] at h
    · rw [← h₃, ← h₄, ← ev_aut, hr, map_zero]
  · rintro ⟨hj, hs⟩
    have hx := fst_generic hp ha hF hr hj hs
    exact pair_sheet hi hj (free hp hi ha.dep) (free hp hj (dep hF.ne_zero hx hs))
      (same_rel hF ha.fst hr hx hs)

/-- There are exactly twice as many sheets as values in a generic vertical fiber. -/
theorem sheet_count (hp : plane k p) (ha : Arc k a) (hi : onC a p) (hF : Irreducible F)
    (hr : ev k a.1 a.2 F = 0) :
    (sheet k p a).Finite ∧ (sheet k p a).ncard = F.natDegree + F.natDegree := by
  have him : Prod.fst '' sheet k p a = (poly p F).rootSet K := by
    ext x
    rw [mem_roots (poly_ne hp.1 hF.ne_zero)]
    constructor
    · rintro ⟨⟨u,v⟩, hb, rfl⟩
      obtain ⟨hj, hs⟩ := (sheet_iff hp ha hi hF hr).mp hb
      rw [poly_eval hj, hs, mul_zero]
    · intro hx
      obtain ⟨y, hj, hs⟩ := root_center hp.1 hF.ne_zero hx
      exact ⟨(x,y), (sheet_iff hp ha hi hF hr).mpr ⟨hj, hs⟩, rfl⟩
  have hinj : Set.InjOn Prod.fst (sheet k p a) := by
    intro b hb c hc he
    have h := inc_eq ((sheet_iff hp ha hi hF hr).mp hb).1
    have h' := inc_eq ((sheet_iff hp ha hi hF hr).mp hc).1
    rw [he] at h
    exact Prod.ext he (add_right_cancel (h.symm.trans h'))
  constructor
  · exact Set.Finite.of_finite_image (by rw [him]; exact rootSet_finite _ _) hinj
  · rw [← hinj.ncard_image, him, poly_count hp ha hF hr]

theorem sheet_alg (hs : (sheet k p a).Finite) :
    Alg (Adj k {p.1,p.2}) a.1 ∧ Alg (Adj k {p.1,p.2}) a.2 := by
  have : Countable (Adj k {p.1,p.2}) := countableAdj (by simp)
  have h (σ : Aut (Adj k {p.1,p.2})) : (σ a.1, σ a.2) ∈ sheet k p a := by
    obtain ⟨τ, ht⟩ := restrict (k := k) (fun {_} hz ↦ mem_k hz) σ
    exact ⟨τ, (ht _).trans (fix σ (mem_s (by simp))), (ht _).trans (fix σ (mem_s (by simp))),
      ht _, ht _⟩
  exact ⟨alg_finite (hs.image Prod.fst) (fun σ ↦ ⟨_, h σ, rfl⟩),
         alg_finite (hs.image Prod.snd) (fun σ ↦ ⟨_, h σ, rfl⟩)⟩

/-- Failure of separation places b on the same defining curve and makes its
vertical fiber over a₁ a singleton. -/
theorem small_degree (ha : Arc k a) (hb : Arc k b) (hF : Irreducible F)
    (hr : ev k a.1 a.2 F = 0) (h : ∀ σ : Aut k, σ b.1 = a.1 → σ b.2 = a.2) :
    ev k b.1 b.2 F = 0 ∧ F.natDegree ≤ 1 := by
  obtain ⟨σ, hσ⟩ := move hb.fst ha.fst
  have hs : ev k b.1 b.2 F = 0 := by
    apply σ.injective
    rw [ev_aut, hσ, h σ hσ, hr, map_zero]
  have uniq (y : K) (hy : y ∈ (fiber a.1 F).rootSet K) : y = a.2 := by
    have he : ev k a.1 y F = 0 := by
      rw [ev_eval, ← coe_aeval_eq_eval]
      exact (mem_rootSet.mp hy).2
    obtain ⟨τ, h₁, h₂⟩ := pair_aut (a := b) (b := (a.1,y)) (same_rel hF hb.fst hs ha.fst he)
    exact h₂.symm.trans (h τ h₁)
  refine ⟨hs, ?_⟩
  rw [← fiber_count hF ha.fst, Set.ncard_le_one_iff (rootSet_finite _ _)]
  exact fun {x y} hx hy ↦ (uniq x hx).trans (uniq y hy).symm

end Orbit

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
variable {k : Subfield K} [IsAlgClosed k] [Countable k] {p a b : Pt K}

-- Keep the stipulated algebraic-closedness hypothesis on k in both public signatures,
-- although the argument works over any countable subfield.
set_option linter.unusedSectionVars false in
theorem sheet_info (hp : plane k p) (ha : Arc k a) (hi : onC a p) :
    Alg (Adj k {p.1,p.2}) a.1 ∧ Alg (Adj k {p.1,p.2}) a.2 ∧
    (sheet k p a).Finite ∧ 2 ≤ (sheet k p a).ncard ∧ Even (sheet k p a).ncard := by
  obtain ⟨F, hF, hr⟩ := Orbit.equation ha.fst ha.dep
  obtain ⟨hf, hc⟩ := Orbit.sheet_count hp ha hi hF hr
  obtain ⟨h₁, h₂⟩ := Orbit.sheet_alg hf
  have hd := Orbit.deg_pos hF.ne_zero ha.fst hr
  exact ⟨h₁, h₂, hf, by omega, F.natDegree, hc⟩

-- either there is a specialization avoiding equal second coords or the orbit of a has at most 2 sheets
set_option linter.unusedSectionVars false in
theorem sep_or_small (hp : plane k p) (ha : Arc k a) (hb : Arc k b) (hi : onC a p)
    (hj : onC b p) : (∃ σ : Aut k, σ b.1 = a.1 ∧ σ b.2 ≠ a.2) ∨
    ((sheet k p a).ncard ≤ 2 ∧ b ∈ sheet k p a) := by
  by_cases h : ∃ σ : Aut k, σ b.1 = a.1 ∧ σ b.2 ≠ a.2
  · exact Or.inl h
  push Not at h
  obtain ⟨F, hF, hr⟩ := Orbit.equation ha.fst ha.dep
  obtain ⟨hs, hd⟩ := Orbit.small_degree ha hb hF hr h
  have hc := (Orbit.sheet_count hp ha hi hF hr).2
  exact Or.inr ⟨by omega, (Orbit.sheet_iff hp ha hi hF hr).mpr ⟨hj, hs⟩⟩

end Erdos104.Cu
