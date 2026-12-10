import Submission.LatinBase

/-!
# Approximate closure of near-Latin permutation families

`approximate_closure` bounds the total distance of products to chosen family members
by `3 * (commErr p + Fintype.card X * holes ok)`. The choice in the stronger
`approximate_closure_via_row` is made using just one evaluation row: extend its
partial map from labels to values to a permutation `q`, and route `(s,t)` to
`q.symm (p s (q t))`. For fixed `s` this is a bijective change of label `t`.
-/

namespace Erdos713.Latin

open Finset

variable {X : Type*} [Fintype X]

/-- At a fixed row the original label-to-value map is a partial injection. -/
private theorem extend_row (p : X → Equiv.Perm X) (ok : X → Finset X)
    (hv : Valid p ok) (h : X) : ∃ q : Equiv.Perm X, ∀ z, h ∈ ok z → q z = p z h := by
  let D := {z : X // h ∈ ok z}
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_extending_pair (fun z : D => z.val)
    (fun z : D => p z.val h) Subtype.val_injective
    (fun a b he => Subtype.ext (hv a.val b.val h a.property b.property he))
  exact ⟨q, fun z hz => hq ⟨z, hz⟩⟩

private def route (q g : Equiv.Perm X) : Equiv.Perm X := (q.trans g).trans q.symm

private noncomputable def flag (P : Prop) : ℕ := by classical exact if P then 1 else 0

private theorem flag_zero {P : Prop} : flag P = 0 ↔ ¬P := by
  classical by_cases h : P <;> simp [flag, h]

private theorem flag_le_of_zero {P : Prop} {k : ℕ} (h : k = 0 → ¬P) : flag P ≤ k := by
  classical
  by_cases hP : P
  · simpa [flag, hP] using (Nat.one_le_iff_ne_zero.mpr fun hk => h hk hP)
  · simp [flag, hP]

private theorem sum_flag (P : X → Prop) [DecidablePred P] :
    (∑ x, flag (P x)) = (univ.filter P).card := by
  classical
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [flag, hx]

private theorem dh_flags (g k : Equiv.Perm X) : dh g k = ∑ x, flag (g x ≠ k x) := by
  classical rw [sum_flag]; rfl

private theorem dh_sample (g k q : Equiv.Perm X) : dh g k = ∑ z, flag (g (q z) ≠ k (q z)) :=
  (dh_flags g k).trans (Equiv.sum_comp q fun x => flag (g x ≠ k x)).symm

private noncomputable def cAt (p : X → Equiv.Perm X) (h s z : X) : ℕ :=
  flag (p s (p z h) ≠ p z (p s h))

private noncomputable def mAt (ok : X → Finset X) (h z : X) : ℕ := flag (h ∉ ok z)

private theorem cAt_total (p : X → Equiv.Perm X) :
    (∑ h, ∑ s, ∑ z, cAt p h s z) = commErr p := by
  calc
    _ = ∑ s, ∑ h, ∑ z, cAt p h s z := sum_comm
    _ = ∑ s, ∑ z, ∑ h, cAt p h s z := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_congr rfl fun s _ => sum_congr rfl fun z _ => (dh_flags (p s * p z) (p z * p s)).symm

private theorem mAt_total (ok : X → Finset X) : (∑ h, ∑ z, mAt ok h z) = holes ok := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  unfold mAt
  rw [sum_flag]
  congr 1
  ext h
  simp

omit [Fintype X] in
/-- Compare the two permutations at `q z`. If all six charges vanish, commute
`t` past `z`, commute `s` past `z`, use the choice of routed label at `h`,
and finally commute that label past `z`. -/
private theorem closure_charge (p : X → Equiv.Perm X) (ok : X → Finset X) (h : X)
    (q : Equiv.Perm X) (hq : ∀ z, h ∈ ok z → q z = p z h) (s t z : X) :
    flag (p s (p t (q z)) ≠ p (route q (p s) t) (q z)) ≤
      cAt p h t z + cAt p (p t h) s z + cAt p h (route q (p s) t) z +
      mAt ok h z + mAt ok h t + mAt ok h (route q (p s) t) := by
  apply flag_le_of_zero
  simp only [Nat.add_eq_zero_iff, cAt, mAt, flag_zero, ne_eq, not_not]
  rintro ⟨⟨⟨⟨⟨htz, hsz⟩, hrz⟩, hz⟩, ht⟩, hr⟩
  have he : p (route q (p s) t) h = p s (p t h) := calc
    _ = q (route q (p s) t) := (hq _ hr).symm
    _ = p s (q t) := q.apply_symm_apply _
    _ = _ := congrArg (p s) (hq _ ht)
  rw [hq _ hz, htz, hsz, ← he, hrz]

/-- Exact count of the six charges. The middle commutation is sampled at `p t h`;
all the charges involving a routed label are sampled along a permutation `R h s`. -/
private theorem charge_total (p : X → Equiv.Perm X) (ok : X → Finset X)
    (R : X → X → Equiv.Perm X) :
    (∑ h, ∑ s, ∑ t, ∑ z, (cAt p h t z + cAt p (p t h) s z + cAt p h (R h s t) z +
      mAt ok h z + mAt ok h t + mAt ok h (R h s t))) =
        Fintype.card X * (3 * (commErr p + Fintype.card X * holes ok)) := by
  have hmid : (∑ h, ∑ s, ∑ t, ∑ z, cAt p (p t h) s z) = Fintype.card X * commErr p := calc
    _ = ∑ h, ∑ t, ∑ s, ∑ z, cAt p (p t h) s z := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ t, ∑ h, ∑ s, ∑ z, cAt p (p t h) s z := sum_comm
    _ = ∑ _ : X, ∑ h, ∑ s, ∑ z, cAt p h s z :=
      sum_congr rfl fun t _ => Equiv.sum_comp (p t) fun h => ∑ s, ∑ z, cAt p h s z
    _ = _ := by simp only [cAt_total, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  have hrC (h s) : (∑ t, ∑ z, cAt p h (R h s t) z) = ∑ t, ∑ z, cAt p h t z :=
    Equiv.sum_comp (R h s) fun t => ∑ z, cAt p h t z
  have hrM (h s) : (∑ t, mAt ok h (R h s t)) = ∑ t, mAt ok h t :=
    Equiv.sum_comp (R h s) fun t => mAt ok h t
  simp only [sum_add_distrib, hmid, hrC, hrM, sum_const, card_univ, nsmul_eq_mul,
    Nat.cast_id, ← mul_sum, cAt_total, mAt_total]
  ring

/-- One common row completion `q` routes every product to an approximant. In
particular the chosen index `q.symm (p s (q t))` permutes `t` for fixed `s`.
No uniform lower bound on the individual original domains is required. -/
theorem approximate_closure_via_row [Nonempty X] (p : X → Equiv.Perm X) (ok : X → Finset X)
    (hv : Valid p ok) : ∃ (h : X) (q : Equiv.Perm X), (∀ z, h ∈ ok z → q z = p z h) ∧
      (∑ s, ∑ t, dh (p s * p t) (p (q.symm (p s (q t))))) ≤
        3 * (commErr p + Fintype.card X * holes ok) := by
  classical
  choose q hq using extend_row p ok hv
  let R (h s : X) := route (q h) (p s)
  have havg : (∑ h, ∑ s, ∑ t, dh (p s * p t) (p (R h s t))) ≤
      ∑ _ : X, 3 * (commErr p + Fintype.card X * holes ok) := calc
    _ ≤ ∑ h, ∑ s, ∑ t, ∑ z, (cAt p h t z + cAt p (p t h) s z + cAt p h (R h s t) z +
          mAt ok h z + mAt ok h t + mAt ok h (R h s t)) := by
      refine sum_le_sum fun h _ => sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
      rw [dh_sample _ _ (q h)]
      exact sum_le_sum fun z _ => closure_charge p ok h (q h) (hq h) s t z
    _ = _ := by simpa only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] using charge_total p ok R
  obtain ⟨h, _, hh⟩ := exists_le_of_sum_le univ_nonempty havg
  exact ⟨h, q h, hq h, hh⟩

/-- Quantitative approximate closure from approximate commutation and the
Latin property on the original domains, with absolute constant `3`. -/
theorem approximate_closure [Nonempty X] (p : X → Equiv.Perm X) (ok : X → Finset X)
    (hv : Valid p ok) : ∃ r : X → X → X,
      (∑ s, ∑ t, dh (p s * p t) (p (r s t))) ≤
        3 * (commErr p + Fintype.card X * holes ok) := by
  obtain ⟨_, q, _, hq⟩ := approximate_closure_via_row p ok hv
  exact ⟨fun s t => q.symm (p s (q t)), hq⟩

end Erdos713.Latin
