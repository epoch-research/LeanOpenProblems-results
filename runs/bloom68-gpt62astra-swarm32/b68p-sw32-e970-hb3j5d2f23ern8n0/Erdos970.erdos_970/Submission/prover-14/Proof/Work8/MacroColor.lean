import Submission.Proof.Work8.Base

/-! # One center on almost all of the first macro band

The endpoint lower bound is pointwise in the ordered pair of prefixes. Each retained
endpoint has *some* center matching both prefixes. We charge incompatible pairs to
rejected endpoints, then average over the nonduplicated part of the **second** band.
No uniqueness, exceptional set or multiplicity bound is required on the first band.
All masses are unnormalized.
-/

namespace Sec8

variable {α β δ κ : Type*}

/-- Neither blank pairs nor pairs of different colors have a common center. -/
def MacroIncompatible (C : Finset κ) (MP : κ → α → Prop) (MQ : κ → β → Prop)
    (p : α) (q : β) : Prop := ¬ ∃ c ∈ C, MP c p ∧ MQ c q

/-- Multiple lines assigned the *same* center do not cause a duplication. -/
def MacroDuplicate (C : Finset κ) (M : κ → β → Prop) (q : β) : Prop :=
  ∃ c ∈ C, ∃ e ∈ C, c ≠ e ∧ M c q ∧ M e q

variable {P : Finset α} {Q : Finset β} {C : Finset κ} {D G : Finset δ}
  {wP : α → ℝ} {wQ : β → ℝ} {W : δ → ℝ} {preP : δ → α} {preQ : δ → β}
  {MP : κ → α → Prop} {MQ : κ → β → Prop} {a ε η h : ℝ}

/-- A global duplicate bound can use the actual sum of the off-diagonal intersection
masses, even when the pairwise bounds are nonuniform. -/
theorem macro_duplicate_mass_le_sum (hQ : ∀ q ∈ Q, 0 ≤ wQ q) :
    mass Q wQ (MacroDuplicate C MQ) ≤
      ∑ x ∈ C.offDiag, mass Q wQ (fun q => MQ x.1 q ∧ MQ x.2 q) := by
  classical
  let I (q : β) (x : κ × κ) : ℝ := if MQ x.1 q ∧ MQ x.2 q then wQ q else 0
  calc
    _ ≤ ∑ q ∈ Q, ∑ x ∈ C.offDiag, I q x := by
      apply Finset.sum_le_sum
      intro q hq
      have hI (x : κ × κ) (_ : x ∈ C.offDiag) : 0 ≤ I q x := by
        dsimp only [I]; split <;> simp [hQ q hq]
      by_cases hd : MacroDuplicate C MQ q
      · rw [if_pos hd]
        obtain ⟨c, hc, e, he, hne, hm, hn⟩ := hd
        have hx : (c, e) ∈ C.offDiag := Finset.mem_offDiag.mpr ⟨hc, he, hne⟩
        simpa only [I, if_pos (And.intro hm hn)] using Finset.single_le_sum hI hx
      · rw [if_neg hd]
        exact Finset.sum_nonneg hI
    _ = ∑ x ∈ C.offDiag, ∑ q ∈ Q, I q x := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases hx : MQ x.1 q ∧ MQ x.2 q <;> simp [I, hx]

/-- Pairwise intersections of mass at most `h` cost at most `(#C)^2 * h` in total.
Only the second-band matching predicate enters this estimate. -/
theorem macro_duplicate_mass_le_card_sq (hQ : ∀ q ∈ Q, 0 ≤ wQ q) (hh : 0 ≤ h)
    (hov : ∀ c ∈ C, ∀ e ∈ C, c ≠ e → mass Q wQ (fun q => MQ c q ∧ MQ e q) ≤ h) :
    mass Q wQ (MacroDuplicate C MQ) ≤ (C.card : ℝ) ^ 2 * h := by
  have hcard : C.offDiag.card ≤ C.card ^ 2 := by
    rw [Finset.offDiag_card, pow_two]; exact Nat.sub_le _ _
  calc
    _ ≤ _ := macro_duplicate_mass_le_sum hQ
    _ ≤ ∑ _x ∈ C.offDiag, h := Finset.sum_le_sum fun x hx => by
      obtain ⟨hc, he, hne⟩ := Finset.mem_offDiag.mp hx
      exact hov _ hc _ he hne
    _ = (C.offDiag.card : ℝ) * h := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hh

/-- The ordered-prefix fibers are disjoint, and any fiber lacking a common center
lies entirely among the rejections. The alignment test is only used for retained
endpoints with prefixes in `P × Q`, even if the antichain `D` is unrestricted. -/
theorem macro_incompatible_bound [DecidableEq δ] (hW : ∀ d ∈ D, 0 ≤ W d)
    (hlower : ∀ p ∈ P, ∀ q ∈ Q,
      a * wP p * wQ q ≤ mass D W (fun d => preP d = p ∧ preQ d = q))
    (hret : ∀ d ∈ D, d ∈ G → preP d ∈ P → preQ d ∈ Q →
      ∃ c ∈ C, MP c (preP d) ∧ MQ c (preQ d)) :
    a * (∑ q ∈ Q, wQ q * mass P wP (fun p => MacroIncompatible C MP MQ p q)) ≤
      ∑ d ∈ D \ G, W d := by
  classical
  let S := (P ×ˢ Q).filter fun x => MacroIncompatible C MP MQ x.1 x.2
  let f (d : δ) := (preP d, preQ d)
  have hsub : (D.filter fun d => f d ∈ S) ⊆ D \ G := by
    intro d hd
    obtain ⟨hdD, hS⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_sdiff.mpr ⟨hdD, fun hg => ?_⟩
    obtain ⟨hpq, hinc⟩ := Finset.mem_filter.mp hS
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpq
    exact hinc (hret d hdD hg hp hq)
  calc
    _ = ∑ x ∈ S, a * wP x.1 * wQ x.2 := by
      dsimp only [S]
      rw [Finset.sum_filter, Finset.sum_product_right]
      simp only [mass, Finset.mul_sum, mul_ite, mul_zero, mul_left_comm, mul_comm]
    _ ≤ ∑ x ∈ S, ∑ d ∈ D with f d = x, W d := by
      apply Finset.sum_le_sum
      rintro ⟨p, q⟩ hx
      obtain ⟨hp, hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
      refine (hlower p hp q hq).trans_eq ?_
      rw [mass, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : preP d = p ∧ preQ d = q <;> simp [f, h]
    _ = ∑ d ∈ D with f d ∈ S, W d := Finset.sum_fiberwise_eq_sum_filter D S f W
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ =>
      hW d (Finset.mem_sdiff.mp hd).1

/-- At a nonduplicated second-band point with color `c`, incompatibility is exactly
failure to match `c` in the first band. -/
theorem macroIncompatible_iff_not {p : α} {q : β} {c : κ} (hnd : ¬ MacroDuplicate C MQ q)
    (hc : c ∈ C) (hm : MQ c q) : MacroIncompatible C MP MQ p q ↔ ¬ MP c p := by
  constructor
  · intro h hp; exact h ⟨c, hc, hp, hm⟩
  · rintro hn ⟨e, he, hep, heq⟩
    by_cases h : e = c
    · exact hn (h ▸ hep)
    · exact hnd ⟨e, he, c, hc, h, heq, hm⟩

/-- Weighted averaging over nonduplicated `q`. The smallness inequality rules out a
blank `q`, whose incompatible row would have full `P`-mass. The witness has positive
`wQ`-weight; the error is divided by a *lower* bound on the clean `Q`-mass. -/
theorem macro_dominant_of_incompatible (hP : ∀ p ∈ P, 0 ≤ wP p) (hQ : ∀ q ∈ Q, 0 ≤ wQ q)
    (ha : 0 < a)
    (hinc : a * (∑ q ∈ Q, wQ q * mass P wP (fun p => MacroIncompatible C MP MQ p q)) ≤ ε)
    (hdup : mass Q wQ (MacroDuplicate C MQ) ≤ η) (hη : η < ∑ q ∈ Q, wQ q)
    (hsmall : ε < (∑ p ∈ P, wP p) * (a * ((∑ q ∈ Q, wQ q) - η))) :
    ∃ q ∈ Q, 0 < wQ q ∧ ¬ MacroDuplicate C MQ q ∧ ∃ c ∈ C, MQ c q ∧
      mass P wP (fun p => ¬ MP c p) ≤ ε / (a * ((∑ q ∈ Q, wQ q) - η)) := by
  classical
  let m (q : β) := mass P wP (fun p => MacroIncompatible C MP MQ p q)
  let R := Q.filter fun q => ¬ MacroDuplicate C MQ q ∧ wQ q ≠ 0
  have hsplit : (∑ q ∈ R, wQ q) + mass Q wQ (MacroDuplicate C MQ) = ∑ q ∈ Q, wQ q := by
    dsimp only [R]; rw [Finset.sum_filter, mass, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    by_cases hd : MacroDuplicate C MQ q <;> by_cases hw : wQ q = 0 <;> simp [hd, hw]
  have hclean : (∑ q ∈ Q, wQ q) - η ≤ ∑ q ∈ R, wQ q := by linarith only [hsplit, hdup]
  have hpos := sub_pos.mpr hη
  have hden := mul_pos ha hpos
  have hR : R.Nonempty := Finset.nonempty_of_sum_ne_zero (hpos.trans_le hclean).ne'
  obtain ⟨q, hqR, hmin⟩ := R.exists_min_image m hR
  obtain ⟨hq, hnd, hnz⟩ := Finset.mem_filter.mp hqR
  have hm (r : β) : 0 ≤ m r := by
    apply Finset.sum_nonneg
    intro p hp; split <;> simp [hP p hp]
  have havg : m q * ((∑ r ∈ Q, wQ r) - η) ≤ ∑ r ∈ Q, wQ r * m r := calc
    _ ≤ m q * ∑ r ∈ R, wQ r := mul_le_mul_of_nonneg_left hclean (hm q)
    _ = ∑ r ∈ R, wQ r * m q := by rw [Finset.mul_sum]; simp only [mul_comm]
    _ ≤ ∑ r ∈ R, wQ r * m r := Finset.sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_left (hmin r hr) (hQ r (Finset.mem_filter.mp hr).1)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r hr _ =>
      mul_nonneg (hQ r hr) (hm r)
  have hbound : m q ≤ ε / (a * ((∑ r ∈ Q, wQ r) - η)) := by
    apply (le_div_iff₀ hden).mpr
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left havg ha.le).trans hinc
  have hlt := hbound.trans_lt ((div_lt_iff₀ hden).mpr hsmall)
  obtain ⟨c, hc, hmc⟩ : ∃ c ∈ C, MQ c q := by
    by_contra! hnone
    have hb (p : α) : MacroIncompatible C MP MQ p q := fun ⟨c, hc, _, hmq⟩ => hnone c hc hmq
    have hblank : m q = ∑ p ∈ P, wP p := by simp [m, mass, hb]
    exact hlt.ne hblank
  refine ⟨q, hq, lt_of_le_of_ne (hQ q hq) hnz.symm, hnd, c, hc, hmc, ?_⟩
  have heq : (fun p => MacroIncompatible C MP MQ p q) = (fun p => ¬ MP c p) :=
    funext fun _ => propext (macroIncompatible_iff_not hnd hc hmc)
  simpa only [m, heq] using hbound

/-- **Finite macro-color theorem.** A per-pair lower bound with constant `a`, rejection
budget `ε`, and duplicate `Q`-mass budget `η` give one center with `P` off-mass at most
`ε / (a * (Qmass - η))`. In particular `η ≤ Qmass / 2` loses at most a factor of two.
No center assignment for rejected nodes, nor even `C.Nonempty`, is assumed. -/
theorem macro_dominant [DecidableEq δ] (hP : ∀ p ∈ P, 0 ≤ wP p) (hQ : ∀ q ∈ Q, 0 ≤ wQ q)
    (hW : ∀ d ∈ D, 0 ≤ W d) (ha : 0 < a)
    (hlower : ∀ p ∈ P, ∀ q ∈ Q,
      a * wP p * wQ q ≤ mass D W (fun d => preP d = p ∧ preQ d = q))
    (hret : ∀ d ∈ G, ∃ c ∈ C, MP c (preP d) ∧ MQ c (preQ d))
    (hbad : (∑ d ∈ D \ G, W d) ≤ ε) (hdup : mass Q wQ (MacroDuplicate C MQ) ≤ η)
    (hη : η < ∑ q ∈ Q, wQ q) (hsmall : ε < (∑ p ∈ P, wP p) * (a * ((∑ q ∈ Q, wQ q) - η))) :
    ∃ c ∈ C, mass P wP (fun p => ¬ MP c p) ≤ ε / (a * ((∑ q ∈ Q, wQ q) - η)) := by
  have hinc := macro_incompatible_bound hW hlower (fun d _ hg _ _ => hret d hg)
  obtain ⟨_, _, _, _, c, hc, _, hoff⟩ := macro_dominant_of_incompatible hP hQ ha
    (hinc.trans hbad) hdup hη hsmall
  exact ⟨c, hc, hoff⟩

/-- Direct pairwise-overlap form for the macro bands. If `(#C)^2 * h ≤ Qmass/2`,
then a budget `ε < Pmass * a * (Qmass/2)` guarantees off-mass `≤ 2*ε/(a*Qmass)`.
Alignment is required only inside the tested prefix rectangle. -/
theorem macro_dominant_of_pairwise [DecidableEq δ] (hP : ∀ p ∈ P, 0 ≤ wP p)
    (hQ : ∀ q ∈ Q, 0 ≤ wQ q) (hW : ∀ d ∈ D, 0 ≤ W d) (ha : 0 < a)
    (hlower : ∀ p ∈ P, ∀ q ∈ Q,
      a * wP p * wQ q ≤ mass D W (fun d => preP d = p ∧ preQ d = q))
    (hret : ∀ d ∈ D, d ∈ G → preP d ∈ P → preQ d ∈ Q →
      ∃ c ∈ C, MP c (preP d) ∧ MQ c (preQ d))
    (hbad : (∑ d ∈ D \ G, W d) ≤ ε) (hh : 0 ≤ h)
    (hov : ∀ c ∈ C, ∀ e ∈ C, c ≠ e → mass Q wQ (fun q => MQ c q ∧ MQ e q) ≤ h)
    (hQpos : 0 < ∑ q ∈ Q, wQ q) (hhalf : (C.card : ℝ) ^ 2 * h ≤ (∑ q ∈ Q, wQ q) / 2)
    (hsmall : ε < (∑ p ∈ P, wP p) * (a * ((∑ q ∈ Q, wQ q) / 2))) :
    ∃ c ∈ C, mass P wP (fun p => ¬ MP c p) ≤ 2 * ε / (a * ∑ q ∈ Q, wQ q) := by
  let T := ∑ q ∈ Q, wQ q
  have ht : T - T / 2 = T / 2 := by ring
  have hη : T / 2 < T := half_lt_self hQpos
  obtain ⟨_, _, _, _, c, hc, _, hoff⟩ := macro_dominant_of_incompatible hP hQ ha
    ((macro_incompatible_bound hW hlower hret).trans hbad)
    ((macro_duplicate_mass_le_card_sq hQ hh hov).trans hhalf) hη (by rwa [ht])
  refine ⟨c, hc, hoff.trans_eq ?_⟩
  change ε / (a * (T - T / 2)) = 2 * ε / (a * T)
  rw [show a * (T - T / 2) = a * T / 2 by ring, div_div_eq_mul_div, mul_comm ε]

end Sec8
