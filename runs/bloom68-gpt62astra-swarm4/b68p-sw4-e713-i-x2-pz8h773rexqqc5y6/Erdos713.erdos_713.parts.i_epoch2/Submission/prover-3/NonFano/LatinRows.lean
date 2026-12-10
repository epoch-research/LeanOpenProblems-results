import Submission.NonFano.LatinBase

/-! # Completing and normalizing the rows of a partial Latin table -/

namespace NonFano.Latin

open Finset
open scoped Classical

/-- Complete one partial injection. Only its values on its original domain are prescribed. -/
private lemma extend_line {q : ℕ} (c : Fin q → Option (Fin q))
    (hc : ∀ {x z y}, c x = some y → c z = some y → x = z) :
    ∃ F : Perm q, ∀ {x y}, c x = some y → F x = y := by
  let A := {x : Fin q // ∃ y, c x = some y}
  let f : A → Fin q := fun a => a.property.choose
  have hf (a : A) : c a.val = some (f a) := a.property.choose_spec
  have hi : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (hc (hf a) ((hf b).trans (congrArg some hab.symm)))
  obtain ⟨F, hF⟩ := Equiv.Perm.exists_extending_pair (fun a : A => a.val) f
    Subtype.val_injective hi
  refine ⟨F, fun {x y} hxy => ?_⟩
  let a : A := ⟨x, y, hxy⟩
  exact (hF a).trans (Option.some.inj ((hf a).symm.trans hxy))

private def Filled {q : ℕ} (T : Table q) (s x : Fin q) : Prop := ∃ y, T.cell s x = some y

private noncomputable def filledCells {q : ℕ} (T : Table q) : Finset (Fin q × Fin q) :=
  univ.filter fun a => Filled T a.1 a.2

private lemma missing_eq_sum {α : Type*} [Fintype α] (P : α → Prop) :
    Fintype.card α - (univ.filter P).card = ∑ i, if P i then 0 else 1 := by
  have h := card_filter_add_card_filter_not (s := univ) P
  rw [card_univ] at h
  rw [← h, Nat.add_sub_cancel_left, card_filter]
  simp only [ite_not]

private lemma failure_sum {q : ℕ} (T : Table q) :
    q^3 - successCount T = ∑ s, ∑ t, ∑ x, if Success T s t x then 0 else 1 := by
  have hc : Fintype.card (Fin q × Fin q × Fin q) = q^3 := by simp [pow_succ, mul_assoc]
  rw [successCount, ← hc, missing_eq_sum]
  simp only [Fintype.sum_prod_type]

private lemma filled_hole_bound {q : ℕ} (T : Table q) :
    q * holes (filledCells T) ≤ q^3 - successCount T := by
  have hc : Fintype.card (Fin q × Fin q) = q^2 := by simp [pow_two]
  rw [holes, filledCells, ← hc, missing_eq_sum, Fintype.sum_prod_type, failure_sum]
  calc
    q * (∑ s, ∑ x, if Filled T s x then 0 else 1) =
        ∑ s, ∑ _t : Fin q, ∑ x, if Filled T s x then 0 else 1 := by
          simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_sum]
    _ ≤ _ := by
      refine sum_le_sum fun s _ => sum_le_sum fun t _ => sum_le_sum fun x _ => ?_
      by_cases h : Success T s t x
      · have hs : Filled T s x := by
          obtain ⟨_, y, _, hxy, _⟩ := h
          exact ⟨y, hxy⟩
        simp [h, hs]
      · by_cases hs : Filled T s x <;> simp [h, hs]

/-- The number of points where a permutation fails to square to the identity. -/
private def defect {q : ℕ} (u : Perm q) : ℕ := ham (u * u) 1

private lemma success_fixed {q : ℕ} {T : Table q} {F : Fin q → Perm q}
    (hF : ∀ s {x y}, T.cell s x = some y → F s x = y)
    {s t x : Fin q} (h : Success T s t x) :
    (((F t)⁻¹ * F s) * ((F t)⁻¹ * F s)) x = x := by
  obtain ⟨z, y, w, hsx, htz, hsz, htx⟩ := h
  have hx : ((F t)⁻¹ * F s) x = z := by
    change (F t).symm (F s x) = z
    rw [hF s hsx, ← hF t htz, Equiv.symm_apply_apply]
  have hz : ((F t)⁻¹ * F s) z = x := by
    change (F t).symm (F s z) = x
    rw [hF s hsz, ← hF t htx, Equiv.symm_apply_apply]
  rw [Equiv.Perm.mul_apply, hx, hz]

private lemma relative_bound {q : ℕ} {T : Table q} {F : Fin q → Perm q}
    (hF : ∀ s {x y}, T.cell s x = some y → F s x = y) :
    (∑ s, ∑ t, defect ((F t)⁻¹ * F s)) ≤ q^3 - successCount T := by
  rw [failure_sum]
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
  rw [defect, ham, hammingDist, card_filter]
  refine sum_le_sum fun x _ => ?_
  by_cases h : Success T s t x
  · simp [h, Equiv.Perm.one_apply, success_fixed hF h]
  · rw [if_neg h]
    split <;> decide

/-- A row minimizing the sum of relative defects is no worse than the average. -/
private lemma good_reference {q E : ℕ} (hq : 0 < q) (F : Fin q → Perm q)
    (htotal : (∑ s, ∑ t, defect ((F t)⁻¹ * F s)) ≤ E) :
    ∃ e, q * ∑ s, defect ((F e)⁻¹ * F s) ≤ E := by
  let score (t : Fin q) := ∑ s, defect ((F t)⁻¹ * F s)
  have hne : (univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, mem_univ _⟩
  obtain ⟨e, _, he⟩ := exists_min_image univ score hne
  refine ⟨e, ?_⟩
  calc
    q * score e = ∑ _t : Fin q, score e := by
      simp only [sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
    _ ≤ ∑ t, score t := sum_le_sum (he · ·)
    _ = ∑ s, ∑ t, defect ((F t)⁻¹ * F s) := sum_comm
    _ ≤ E := htotal

private lemma ham_inv_eq_defect {q : ℕ} (u : Perm q) : ham u u⁻¹ = defect u := by
  simpa only [defect, inv_mul_cancel] using (ham_mul_right u u u⁻¹).symm

/-- Compare `u*v`, `u⁻¹*v`, `v⁻¹*u`, and `v*u` in this order. -/
private lemma comm_le {q : ℕ} (u v : Perm q) :
    ham (u * v) (v * u) ≤ defect u + defect (v⁻¹ * u) + defect v := by
  have hmid : ham (u⁻¹ * v) (v⁻¹ * u) = defect (v⁻¹ * u) := by
    rw [ham_symm]
    simpa only [mul_inv_rev, inv_inv] using ham_inv_eq_defect (v⁻¹ * u)
  calc
    _ ≤ ham (u * v) (v⁻¹ * u) + ham (v⁻¹ * u) (v * u) := ham_triangle ..
    _ ≤ ham (u * v) (u⁻¹ * v) + ham (u⁻¹ * v) (v⁻¹ * u) + ham (v⁻¹ * u) (v * u) :=
      Nat.add_le_add_right (ham_triangle ..) _
    _ = _ := by
      rw [ham_mul_right, ham_inv_eq_defect, hmid, ham_mul_right, ham_symm v⁻¹ v, ham_inv_eq_defect]

private lemma total_comm_bound {q E : ℕ} (g : Fin q → Perm q)
    (hinv : q * ∑ s, defect (g s) ≤ E)
    (hrel : (∑ a, ∑ b, defect ((g b)⁻¹ * g a)) ≤ E) :
    (∑ a, ∑ b, ham (g a * g b) (g b * g a)) ≤ 3 * E := by
  calc
    _ ≤ ∑ a, ∑ b, (defect (g a) + defect ((g b)⁻¹ * g a) + defect (g b)) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => comm_le (g a) (g b)
    _ = q * (∑ a, defect (g a)) + (∑ a, ∑ b, defect ((g b)⁻¹ * g a)) +
        q * (∑ b, defect (g b)) := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_sum]
    _ ≤ 3 * E := by omega

/-- Complete the rows and columns separately, then normalize both by the same reference row. -/
theorem approx_exists {q : ℕ} (hq : 0 < q) (T : Table q) :
    Nonempty (ApproxData q (q^3 - successCount T)) := by
  choose F hF using fun s : Fin q =>
    extend_line (T.cell s) (fun {_ _ _} hx hz => T.rowInj hx hz)
  have htotal := relative_bound (T := T) (F := F) hF
  obtain ⟨e, he⟩ := good_reference hq F htotal
  let g (s : Fin q) := (F e)⁻¹ * F s
  have hg (a b : Fin q) : (g b)⁻¹ * g a = (F b)⁻¹ * F a := by simp [g, mul_assoc]
  choose C hC using fun x : Fin q =>
    extend_line (fun s => T.cell s x) (fun {_ _ _} hs ht => T.colInj hs ht)
  refine ⟨{ g := g, p := fun x => (F e)⁻¹ * C x, D := filledCells T, agree := ?_,
            holeBound := filled_hole_bound T, invBound := he,
            commBound := total_comm_bound g he (by simpa only [hg] using htotal) }⟩
  intro s x hsx
  obtain ⟨y, hy⟩ : Filled T s x := (mem_filter.mp hsx).2
  change (F e).symm (C x s) = (F e).symm (F s x)
  rw [hC x hy, hF s hy]

end NonFano.Latin
