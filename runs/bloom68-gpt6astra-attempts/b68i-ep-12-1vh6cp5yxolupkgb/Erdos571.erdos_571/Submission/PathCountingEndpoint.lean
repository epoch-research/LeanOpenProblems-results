import Submission.PathCountingAuxiliary

/-! The finite fixed-apex light-path bound. -/

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

/-- An unoptimised but uniform packing loss. -/
def packingConstant (k M : ℕ) : ℕ := 3 ^ (k + 1) * (M + (k - 1) ^ 2 * M ^ 2)

/-- Finite colour separation, bounded conflicts, and the auxiliary graph give
the audited fixed-apex upper bound. This includes `k=1` without a special heavy
path argument. -/
theorem fixed_endpoint_light_bound
    {V W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph V) (c : V → Bool) (hc : Turan.ProperBoolColor B c)
    (hconn : B.Connected) (G : SimpleGraph W) [DecidableRel G.Adj]
    (k M Δ : ℕ) (hk : 0 < k) (hΔ : ∀ x, G.degree x ≤ Δ)
    (α C : ℝ) (hα : 0 ≤ α) (hC : 0 ≤ C)
    (hB : ∀ n : ℕ, (extremalNumber n B : ℝ) ≤ C * (n : ℝ) ^ α)
    (hfree : (Turan.UniversalApexSubdivision B c k).Free G)
    (P : Finset (OrderedPath G (k + 2))) (hP : ShortSegmentBound G P k M)
    (u v : W) (hends : ∀ p ∈ P, p.first = u ∧ p.last = v) :
    (P.card : ℝ) ≤ (packingConstant k M : ℝ) * C * (2 * (Δ : ℝ)) ^ α := by
  classical
  by_cases hne : P.Nonempty
  swap
  · simp only [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨p₀, hp₀⟩ := hne
  have huv : u ≠ v := by
    rw [← (hends p₀ hp₀).1, ← (hends p₀ hp₀).2]
    exact p₀.first_ne_last (by omega)
  let roles : OrderedPath G (k + 2) → (Fin (k + 1) ↪ W) := fun p => {
    toFun := fun i => p ⟨i.val + 1, by omega⟩
    inj' := by
      intro i i' hh
      have he := congrArg Fin.val (p.injective hh)
      apply Fin.ext
      dsimp at he
      omega }
  let pattern : Fin (k + 1) → Fin 3 := fun i => if i.val = 0 then 0 else if i.val = k then 1 else 2
  obtain ⟨paint, hpaint⟩ := exists_color_roles P (k + 1) roles pattern
  let Q := P.filter (fun p => ∀ i, paint (roles p i) = pattern i)
  have hQP : Q ⊆ P := filter_subset _ _
  have hmassQ : P.card ≤ 3 ^ (k + 1) * Q.card := by simpa [Q] using hpaint
  have hcolors (p : OrderedPath G (k + 2)) (hp : p ∈ Q) :
      paint p.middle.first = 0 ∧ paint p.middle.last = 1 ∧
        ∀ i, paint (p.middle.interior i) = 2 := by
    have hh := (mem_filter.mp hp).2
    refine ⟨?_, ?_, ?_⟩
    · simpa [roles, pattern, OrderedPath.middle, OrderedPath.first, OrderedPath.segment] using hh 0
    · have hk' : k ≠ 0 := by omega
      simpa [roles, pattern, OrderedPath.middle, OrderedPath.last, OrderedPath.segment, hk', Nat.add_comm] using
        hh (Fin.last k)
    · intro i
      have hi : i.val + 1 ≠ k := by omega
      have hh' := hh ⟨i.val + 1, by omega⟩
      dsimp only [roles, pattern] at hh'
      simp only [if_neg (show i.val + 1 ≠ 0 by omega), if_neg hi] at hh'
      change paint (p ⟨i.val + 1 + 1, by omega⟩) = 2 at hh'
      simpa only [OrderedPath.middle_interior, Nat.add_assoc] using hh'
  obtain ⟨S, hSQ, hmassS, hsep⟩ := pack_light_middle_paths hk Q (hP.mono hQP) u v
    (fun p hp => hends p (hQP hp))
  have hSP : S ⊆ P := hSQ.trans hQP
  let system : PackedPathSystem G k u v S := {
    path := fun p => p.val.middle
    pair_injective := by
      intro p q hh
      apply Subtype.ext
      by_contra hpq
      exact hsep p.val p.property q.val q.property hpq (Or.inl (Prod.mk.inj hh))
    interior_injective := by
      intro pi qi hh
      have hpq : pi.1 = qi.1 := by
        apply Subtype.ext
        by_contra hpq
        exact hsep pi.1.val pi.1.property qi.1.val qi.1.property hpq (Or.inr ⟨pi.2, qi.2, hh⟩)
      apply Prod.ext hpq
      have hh' : pi.1.val.middle.interior pi.2 = pi.1.val.middle.interior qi.2 := by
        simpa only [hpq] using hh
      exact pi.1.val.middle.interior_injective hh'
    left_ne_right := by
      intro p q hh
      have he := congrArg paint hh
      rw [(hcolors _ (hSQ p.property)).1, (hcolors _ (hSQ q.property)).2.1] at he
      exact (by decide : (0 : Fin 3) ≠ 1) he
    interior_ne_endpoints := by
      intro p q i
      constructor
      · intro hh
        have he := congrArg paint hh
        rw [(hcolors _ (hSQ p.property)).2.2 i, (hcolors _ (hSQ q.property)).1] at he
        exact (by decide : (2 : Fin 3) ≠ 0) he
      · intro hh
        have he := congrArg paint hh
        rw [(hcolors _ (hSQ p.property)).2.2 i, (hcolors _ (hSQ q.property)).2.1] at he
        exact (by decide : (2 : Fin 3) ≠ 1) he
    apex_avoid := by
      intro p i
      have hpu := (hends p.val (hSP p.property)).1
      have hpv := (hends p.val (hSP p.property)).2
      constructor
      · intro hh
        have he := congrArg Fin.val (p.val.injective (hh.trans hpu.symm))
        dsimp [OrderedPath.middle, OrderedPath.segment, OrderedPath.first] at he
        omega
      · intro hh
        have he := congrArg Fin.val (p.val.injective (hh.trans hpv.symm))
        dsimp [OrderedPath.middle, OrderedPath.segment, OrderedPath.last] at he
        omega
    left_adj := by
      intro p
      have hh := p.val.first_adj_second
      simpa only [OrderedPath.middle_first, (hends p.val (hSP p.property)).1] using hh
    right_adj := by
      intro p
      have hh := p.val.last_edge.symm
      simpa only [OrderedPath.middle_last, (hends p.val (hSP p.property)).2] using hh
    apex_ne := huv }
  have hcard : S.card ≤ extremalNumber (Fintype.card system.AuxVertex) B := by
    simpa using system.card_le_extremal B c hc hconn hk hfree
  have hn : (Fintype.card system.AuxVertex : ℝ) ≤ 2 * (Δ : ℝ) := by
    exact_mod_cast system.card_auxVertex_le hΔ
  have he : (S.card : ℝ) ≤ C * (2 * (Δ : ℝ)) ^ α := by
    calc
      (S.card : ℝ) ≤ (extremalNumber (Fintype.card system.AuxVertex) B : ℝ) := by exact_mod_cast hcard
      _ ≤ C * (Fintype.card system.AuxVertex : ℝ) ^ α := hB _
      _ ≤ C * (2 * (Δ : ℝ)) ^ α := by gcongr
  have hm : P.card ≤ packingConstant k M * S.card := by
    calc
      P.card ≤ 3 ^ (k + 1) * Q.card := hmassQ
      _ ≤ 3 ^ (k + 1) * ((M + (k - 1) ^ 2 * M ^ 2) * S.card) := Nat.mul_le_mul_left _ hmassS
      _ = packingConstant k M * S.card := by rw [packingConstant, mul_assoc]
  calc
    (P.card : ℝ) ≤ (packingConstant k M : ℝ) * S.card := by exact_mod_cast hm
    _ ≤ (packingConstant k M : ℝ) * (C * (2 * (Δ : ℝ)) ^ α) := by gcongr
    _ = (packingConstant k M : ℝ) * C * (2 * (Δ : ℝ)) ^ α := by ring

end Turan.PathCounting
