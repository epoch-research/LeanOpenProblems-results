import Submission.PhysicalWeightedPathCover

/-!
# Terminal-dependent column loads in physical endpoint rotation

Unlike a helper-weighted rank bound, `P t u` may depend on BOTH ends of a
spoke. First change gives a used-column hit only if an original attachment is
in the closure. Its total attachment count is `|Z| - 1`, so a column cap `κ`
gives total load at most `κ (|Z| - 1)`. For `κ > 0` some reachable endpoint has
load strictly below `κ`.

The physical instantiation proves that rotations starting at a high endpoint
stay high when only high terminals have incidence. A finite lexicographic
minimum (actual path count, then the sum over high endpoint loads) balances
all high endpoints simultaneously. No rotation, balance, or law is an input.
-/

set_option linter.style.openClassical false
set_option linter.unusedSectionVars false

open scoped BigOperators Classical

namespace RotationClosure

variable {T U : Type*} [DecidableEq T] [DecidableEq U]

namespace AttachmentSystem

/-- Used-neighbor load for genuinely terminal-dependent spoke weights. -/
noncomputable def mixedUsedMass (D : AttachmentSystem T U) (P : T → U → ℝ) (t : T) : ℝ :=
  ∑ u ∈ D.usedNeighbors t, P t u

lemma sum_mixedUsedMass_eq (D : AttachmentSystem T U) (P : T → U → ℝ) (Z : Finset T) :
    ∑ t ∈ Z, D.mixedUsedMass P t =
      ∑ u ∈ D.used, ∑ t ∈ D.neighborsIn Z u, P t u := by
  simp only [mixedUsedMass, usedNeighbors, neighborsIn, Finset.sum_filter]
  exact Finset.sum_comm

end AttachmentSystem

namespace Closure

variable {D : AttachmentSystem T U} {e : T} {Z : Finset T}

/-- Each hit column is charged to at least one ORIGINAL attachment in the
closure. Attachments along the rotation sequence are not frozen. -/
theorem mixed_column_le (h : Closure D e Z) (P : T → U → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hP : ∀ t ∈ D.terminals, ∀ u ∈ D.used, 0 ≤ P t u)
    (hcol : ∀ u ∈ D.used, (∑ t ∈ D.terminals, P t u) ≤ κ)
    {u : U} (hu : u ∈ D.used) :
    (∑ t ∈ D.neighborsIn Z u, P t u) ≤ κ * D.attachmentCount Z u := by
  by_cases hh : (D.neighborsIn Z u).Nonempty
  · obtain ⟨t, ht⟩ := hh
    obtain ⟨htZ, htu⟩ := D.mem_neighborsIn.mp ht
    have hk : 1 ≤ D.attachmentCount Z u :=
      Finset.card_pos.mpr (h.original_hit u hu ⟨t, htZ, htu⟩)
    have hsub : D.neighborsIn Z u ⊆ D.terminals :=
      fun t ht => h.subset_terminals (D.mem_neighborsIn.mp ht).1
    calc
      (∑ t ∈ D.neighborsIn Z u, P t u) ≤ ∑ t ∈ D.terminals, P t u :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t ht _ => hP t ht u hu)
      _ ≤ κ := hcol u hu
      _ ≤ κ * D.attachmentCount Z u := by
        have hk' : (1 : ℝ) ≤ D.attachmentCount Z u := by exact_mod_cast hk
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hk' hκ
  · rw [Finset.not_nonempty_iff_eq_empty.mp hh, Finset.sum_empty]
    exact mul_nonneg hκ (Nat.cast_nonneg _)

/-- The one-unit defect comes from the unique initial endpoint in the actual
first-change closure, not from an assumed numerical certificate. -/
theorem mixed_sum_le (h : Closure D e Z) (P : T → U → ℝ) {κ : ℝ}
    (hκ : 0 ≤ κ) (hP : ∀ t ∈ D.terminals, ∀ u ∈ D.used, 0 ≤ P t u)
    (hcol : ∀ u ∈ D.used, (∑ t ∈ D.terminals, P t u) ≤ κ) :
    ∑ t ∈ Z, D.mixedUsedMass P t ≤ κ * ((Z.card : ℝ) - 1) := by
  rw [D.sum_mixedUsedMass_eq]
  calc
    (∑ u ∈ D.used, ∑ t ∈ D.neighborsIn Z u, P t u) ≤
        ∑ u ∈ D.used, κ * D.attachmentCount Z u :=
      Finset.sum_le_sum fun u hu => h.mixed_column_le P hκ hP hcol hu
    _ = κ * ((Z.card : ℝ) - 1) := by
      rw [← Finset.mul_sum]
      congr 1
      have hc : (∑ u ∈ D.used, (D.attachmentCount Z u : ℝ)) =
          ((Z.card - 1 : ℕ) : ℝ) := by exact_mod_cast h.sum_attachmentCount
      rw [hc, Nat.cast_sub (Finset.card_pos.mpr ⟨e, h.root_mem⟩), Nat.cast_one]

theorem exists_mixed_lt (h : Closure D e Z) (P : T → U → ℝ) {κ : ℝ}
    (hκ : 0 < κ) (hP : ∀ t ∈ D.terminals, ∀ u ∈ D.used, 0 ≤ P t u)
    (hcol : ∀ u ∈ D.used, (∑ t ∈ D.terminals, P t u) ≤ κ) :
    ∃ t ∈ Z, D.mixedUsedMass P t < κ := by
  have hs := h.mixed_sum_le P hκ.le hP hcol
  have hlt : (∑ t ∈ Z, D.mixedUsedMass P t) < ∑ _t ∈ Z, κ := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    nlinarith
  exact Finset.exists_lt_of_sum_lt hlt

end Closure

namespace Dynamics

variable {D : AttachmentSystem T U} {S : Type*}

theorem exists_reachable_mixed_lt (Q : Dynamics D S) (P : T → U → ℝ) {κ : ℝ}
    (hκ : 0 < κ) (hP : ∀ t ∈ D.terminals, ∀ u ∈ D.used, 0 ≤ P t u)
    (hcol : ∀ u ∈ D.used, (∑ t ∈ D.terminals, P t u) ≤ κ) :
    ∃ q, Relation.ReflTransGen Q.step Q.initial q ∧
      D.mixedUsedMass P (Q.moving q) < κ := by
  obtain ⟨t, ht, hlow⟩ := Q.closure.exists_mixed_lt P hκ hP hcol
  obtain ⟨q, hq, hqt⟩ := Q.mem_reachableEndpoints.mp ht
  exact ⟨q, hq, by simpa only [hqt] using hlow⟩

end Dynamics
end RotationClosure

namespace PhysicalPathCover

variable {T U : Type*} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

namespace State

variable {M : Matching T} {B : T → U → Prop}

/-- Every low terminal is unattached, in EVERY admissible physical state. -/
lemma low_unattached (s : State M B) (high : Finset T)
    (hhigh : ∀ t u, B t u → t ∈ high) {t : T} (ht : t ∉ high) (u : U) :
    t ∉ s.val u := fun h => ht (hhigh t u (s.property.incidence u t h))

lemma low_endpoint (s : State M B) (high : Finset T)
    (hhigh : ∀ t u, B t u → t ∈ high) {t : T} (ht : t ∉ high) :
    t ∈ s.endpoints := mem_endpoints.mpr (s.low_unattached high hhigh ht)

noncomputable def mixedUsedMass (s : State M B) (P : T → U → ℝ) (t : T) : ℝ :=
  ∑ u ∈ s.used.filter (B t), P t u

/-- Only HIGH exposed endpoints enter the secondary potential. -/
noncomputable def mixedPotential (s : State M B) (high : Finset T) (P : T → U → ℝ) : ℝ :=
  ∑ t ∈ s.endpoints, if t ∈ high then s.mixedUsedMass P t else 0

lemma mixedPotential_eq_sum_high (s : State M B) (high : Finset T) (P : T → U → ℝ) :
    s.mixedPotential high P = ∑ t ∈ s.endpoints.filter (· ∈ high), s.mixedUsedMass P t := by
  rw [Finset.sum_filter]
  rfl

lemma mixedUsedMass_eq_of_used_eq (P : T → U → ℝ) {s s' : State M B}
    (hu : s'.used = s.used) (t : T) : s'.mixedUsedMass P t = s.mixedUsedMass P t := by
  simp only [mixedUsedMass, hu]

/-- This is an optimization conclusion, not an input assumption of balance. -/
structure MixedLexMinimum (high : Finset T) (P : T → U → ℝ) (s : State M B) : Prop where
  paths : ∀ s' : State M B, s.pathCount ≤ s'.pathCount
  potential : ∀ s' : State M B, s'.pathCount = s.pathCount →
    s.mixedPotential high P ≤ s'.mixedPotential high P

theorem exists_mixedLexMinimum (M : Matching T) (B : T → U → Prop)
    (high : Finset T) (P : T → U → ℝ) : ∃ s : State M B, s.MixedLexMinimum high P := by
  obtain ⟨s₀, _, hs₀⟩ := Finset.univ.exists_min_image
    (fun s : State M B => s.pathCount) Finset.univ_nonempty
  let ties := Finset.univ.filter fun s : State M B => s.pathCount = s₀.pathCount
  obtain ⟨s, hs, hmin⟩ := ties.exists_min_image (fun s => s.mixedPotential high P)
    ⟨s₀, by simp [ties]⟩
  have heq : s.pathCount = s₀.pathCount := (Finset.mem_filter.mp hs).2
  refine ⟨s, ⟨?_, ?_⟩⟩
  · intro s'
    rw [heq]
    exact hs₀ s' (Finset.mem_univ _)
  · intro s' hp
    exact hmin s' (by simp [ties, hp, heq])

lemma mixedPotential_replace (high : Finset T) (P : T → U → ℝ)
    {s s' : State M B} {e z : T} (he : e ∈ s.endpoints)
    (heh : e ∈ high) (hzh : z ∈ high) (hu : s'.used = s.used)
    (hz : z ∉ s.endpoints.erase e) (hend : s'.endpoints = insert z (s.endpoints.erase e)) :
    s'.mixedPotential high P + s.mixedUsedMass P e =
      s.mixedPotential high P + s.mixedUsedMass P z := by
  have hsum := Finset.sum_erase_add s.endpoints
    (fun t => if t ∈ high then s.mixedUsedMass P t else 0) he
  have hnew : s'.mixedPotential high P = s.mixedUsedMass P z +
      ∑ t ∈ s.endpoints.erase e, if t ∈ high then s.mixedUsedMass P t else 0 := by
    simp only [mixedPotential, hend, mixedUsedMass_eq_of_used_eq P hu,
      Finset.sum_insert hz, if_pos hzh]
  rw [hnew]
  simp only [if_pos heh] at hsum
  unfold mixedPotential
  linarith

end State

/-- A rotation exposes an OLD attachment, which cannot be low. -/
lemma rotation_target_high {M : Matching T} {B : T → U → Prop} (high : Finset T)
    (hhigh : ∀ t u, B t u → t ∈ high) {q q' : State M B × T} (h : Rotation q q') :
    q'.2 ∈ high := by
  obtain ⟨_, u, hu, _, _⟩ := h
  exact hhigh q'.2 u (q.1.property.incidence u q'.2 hu)

lemma reachable_moving_high {M : Matching T} {B : T → U → Prop} (high : Finset T)
    (hhigh : ∀ t u, B t u → t ∈ high) {s : State M B} {e : T} (heh : e ∈ high)
    {q : State M B × T} (hq : Relation.ReflTransGen (rotations M B).step (s, e) q) :
    q.2 ∈ high := by
  induction hq with
  | refl => exact heh
  | tail _ hstep _ => exact rotation_target_high high hhigh hstep

/-- The actual first-change moving-endpoint closure is a subset of HIGH. -/
theorem rotationClosure_subset_high {M : Matching T} {B : T → U → Prop}
    (high : Finset T) (hhigh : ∀ t u, B t u → t ∈ high)
    (s : State M B) {e : T} (he : e ∈ s.endpoints) (heh : e ∈ high) :
    ((rotations M B).dynamics s e he).reachableEndpoints ⊆ high := by
  intro t ht
  obtain ⟨q, hq, rfl⟩ := ((rotations M B).dynamics s e he).mem_reachableEndpoints.mp ht
  exact reachable_moving_high high hhigh heh ((rotations M B).forget_fiber_reachable hq)

/-- The column first-change bound, physical high-closure invariance and
secondary minimum together imply simultaneous strict high endpoint balance. -/
theorem State.MixedLexMinimum.endpoint_balance {M : Matching T} {B : T → U → Prop}
    {high : Finset T} {P : T → U → ℝ} {s : State M B}
    (hmin : s.MixedLexMinimum high P) (hhigh : ∀ t u, B t u → t ∈ high)
    {κ : ℝ} (hκ : 0 < κ) (hP : ∀ t u, 0 ≤ P t u)
    (hcol : ∀ u, (∑ t, P t u) ≤ κ) :
    ∀ e ∈ high, e ∈ s.endpoints → s.mixedUsedMass P e < κ := by
  intro e heh he
  let Q := (rotations M B).dynamics s e he
  obtain ⟨q, hq, hlow⟩ := Q.exists_reachable_mixed_lt P hκ
    (fun t _ u _ => hP t u) (fun u _ => hcol u)
  have hraw := (rotations M B).forget_fiber_reachable hq
  have hqh := reachable_moving_high high hhigh heh hraw
  obtain ⟨hu, hp, hend, hz⟩ := (rotations M B).reachable_invariants he hraw
  have hpot := State.mixedPotential_replace high P he heh hqh hu hz hend
  have hle := hmin.potential q.1 hp
  change s.mixedUsedMass P q.2 < κ at hlow
  linarith

/-- A deterministic physical minimizer, with no input certificate. -/
theorem exists_mixed_balanced_pathCover (M : Matching T) (B : T → U → Prop)
    (high : Finset T) (hhigh : ∀ t u, B t u → t ∈ high)
    (P : T → U → ℝ) {κ : ℝ} (hκ : 0 < κ) (hP : ∀ t u, 0 ≤ P t u)
    (hcol : ∀ u, (∑ t, P t u) ≤ κ) :
    ∃ s : State M B, (∀ s' : State M B, s.pathCount ≤ s'.pathCount) ∧
      (∀ e ∈ high, e ∈ s.endpoints → s.mixedUsedMass P e < κ) ∧
      (∀ e ∈ s.endpoints, ∀ f ∈ s.endpoints,
        ¬s.graph.Reachable (.inl e) (.inl f) →
        Disjoint (s.unusedNeighbors e) (s.unusedNeighbors f)) := by
  obtain ⟨s, hs⟩ := State.exists_mixedLexMinimum M B high P
  exact ⟨s, hs.paths, hs.endpoint_balance hhigh hκ hP hcol,
    fun _ he _ hf hsep => s.minimal_disjoint_unusedNeighbors hs.paths he hf hsep⟩

end PhysicalPathCover
