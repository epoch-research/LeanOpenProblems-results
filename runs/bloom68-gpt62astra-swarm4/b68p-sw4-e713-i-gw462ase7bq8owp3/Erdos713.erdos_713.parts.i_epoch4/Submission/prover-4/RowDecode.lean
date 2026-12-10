import Submission.LatinDefs

/-! # Decoding products of dense permutation rows

At a base point `x`, match rows at `v x` to rows at `x` by their common outputs.
Extend this partial matching to a permutation of the row set: this lets us sum
commutation errors for the decoded rows without assuming they are uniform or independent.
-/

open Finset

namespace E713.Scale

variable {m : ℕ} {e : ℝ}

private abbrev Perm (m : ℕ) := Equiv.Perm (Fin m)

/-- Use *all* outputs. The active rows already give distinct outputs, and allowing
extra outputs can only reduce the number of holes in the column. -/
private noncomputable def outputs (Q : DenseRows m e) (x : Fin m) : Finset (Fin m) :=
  univ.image (fun u : Q.A => u.val x)

private noncomputable def holes (Q : DenseRows m e) (x : Fin m) : ℕ := (outputs Q x)ᶜ.card

private theorem total_holes (Q : DenseRows m e) (he : 0 ≤ e) :
    (∑ x, (holes Q x : ℝ)) ≤ 2*e*(m : ℝ)^2 := by
  classical
  let C (x : Fin m) := univ.filter (fun u : Q.A => x ∈ Q.act u.val)
  have split (x : Fin m) : holes Q x + (C x).card ≤ m := by
    have inj : Set.InjOn (fun u : Q.A => u.val x) (C x) := by
      intro u hu v hv h
      exact Subtype.ext (Q.det u.property v.property (mem_filter.mp hu).2 (mem_filter.mp hv).2 h)
    have size : (C x).card ≤ (outputs Q x).card := calc
      _ = ((C x).image (fun u => u.val x)).card := (card_image_of_injOn inj).symm
      _ ≤ _ := card_le_card (image_subset_image (subset_univ _))
    calc
      _ ≤ holes Q x + (outputs Q x).card := Nat.add_le_add_left size _
      _ = m := (card_compl_add_card _).trans (Fintype.card_fin _)
  have activeSum : ∑ x, (C x).card = ∑ u : Q.A, (Q.act u.val).card := by
    simp only [C, card_filter]
    rw [sum_comm]
    simp
  have total : (∑ x, (holes Q x : ℝ)) + ∑ u : Q.A, ((Q.act u.val).card : ℝ) ≤ (m : ℝ)^2 := by
    exact_mod_cast (calc
      (∑ x, holes Q x) + ∑ u : Q.A, (Q.act u.val).card = ∑ x, (holes Q x + (C x).card) := by
        rw [sum_add_distrib, activeSum]
      _ ≤ ∑ _ : Fin m, m := sum_le_sum fun x _ => split x
      _ = m^2 := by simp [sq])
  have activeLower : (Q.A.card : ℝ)*((1-e)*m) ≤ ∑ u : Q.A, ((Q.act u.val).card : ℝ) := calc
    _ = ∑ _ : Q.A, ((1-e)*m) := by simp
    _ ≤ _ := sum_le_sum fun u _ => Q.full u.val u.property
  have sizeUpper : (Q.A.card : ℝ) ≤ m := by exact_mod_cast Q.card_le
  nlinarith only [total, activeLower, mul_le_mul_of_nonneg_right Q.card_ge (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right sizeUpper (mul_nonneg he (Nat.cast_nonneg m))]

/-- Match a representative for each common output of two columns. The matching extends
bijectively to the entire row set, and only holes can cause base-point errors. -/
private theorem match_columns (Q : DenseRows m e) (x y : Fin m) :
    ∃ d : Equiv.Perm Q.A,
      (univ.filter (fun u : Q.A => u.val y ≠ (d u).val x)).card ≤ holes Q x + holes Q y := by
  classical
  let I := outputs Q x ∩ outputs Q y
  have repr (s : Fin m) (hs : I ⊆ outputs Q s) :
      ∃ f : I → Q.A, Function.Injective f ∧ ∀ z : I, (f z).val s = z.val := by
    have h (z : I) : ∃ r : Q.A, r.val s = z.val := by
      obtain ⟨r, _, hr⟩ := mem_image.mp (hs z.property)
      exact ⟨r, hr⟩
    choose f hf using h
    refine ⟨f, ?_, hf⟩
    intro i j hij
    exact Subtype.ext ((hf i).symm.trans ((congrArg (fun r : Q.A => r.val s) hij).trans (hf j)))
  obtain ⟨f, fi, hf⟩ := repr y inter_subset_right
  obtain ⟨g, gi, hg⟩ := repr x inter_subset_left
  obtain ⟨d, hd⟩ := Equiv.Perm.exists_extending_pair f g fi gi
  refine ⟨d, ?_⟩
  let S := univ.image f
  have sub : (univ.filter (fun u : Q.A => u.val y ≠ (d u).val x)) ⊆ Sᶜ := by
    intro u hu
    apply mem_compl.mpr
    rintro h
    obtain ⟨z, _, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hu).2 (by rw [hd, hf, hg])
  have hS : S.card = I.card := (card_image_of_injective _ fi).trans (by simp)
  have hsize : Sᶜ.card + I.card ≤ m := by
    rw [← hS, card_compl_add_card, Fintype.card_coe]
    exact Q.card_le
  have hI : Iᶜ.card + I.card = m := (card_compl_add_card _).trans (Fintype.card_fin _)
  have hholes : Iᶜ.card ≤ holes Q x + holes Q y := by
    rw [show Iᶜ = (outputs Q x)ᶜ ∪ (outputs Q y)ᶜ from compl_inter _ _]
    exact card_union_le _ _
  exact (card_le_card sub).trans ((show Sᶜ.card ≤ Iᶜ.card by omega).trans hholes)

/-- Rows which fail to commute with `p` at `x`. -/
private noncomputable def conflicts (Q : DenseRows m e) (p : Perm m) (x : Fin m) : Finset Q.A :=
  univ.filter (fun t : Q.A => (p*t.val) x ≠ (t.val*p) x)

/-- Transport agreement at `x` to the outputs `t x`. Inputs not tested are column holes;
at a tested input where the permutations disagree at least one of the two commutations fails. -/
private theorem transport (Q : DenseRows m e) (p w : Perm m) (x : Fin m) :
    err p w ≤ holes Q x + (conflicts Q p x).card + (conflicts Q w x).card +
      (if p x ≠ w x then m else 0) := by
  classical
  by_cases h : p x = w x
  · simp only [h, ne_self_iff_false, if_false, add_zero]
    let N := conflicts Q p x ∪ conflicts Q w x
    have cover : (univ.filter (fun z => p z ≠ w z)) ⊆
        (outputs Q x)ᶜ ∪ N.image (fun t => t.val x) := by
      intro z hz
      by_cases hc : z ∈ outputs Q x
      · obtain ⟨t, _, rfl⟩ := mem_image.mp hc
        apply mem_union_right
        apply mem_image_of_mem
        by_contra hn
        have hp : (p*t.val) x = (t.val*p) x := by
          by_contra hp
          exact hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hp⟩))
        have hw : (w*t.val) x = (t.val*w) x := by
          by_contra hw
          exact hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hw⟩))
        exact (mem_filter.mp hz).2 (hp.trans ((congrArg t.val h).trans hw.symm))
      · exact mem_union_left _ (mem_compl.mpr hc)
    calc
      err p w ≤ ((outputs Q x)ᶜ ∪ N.image (fun t => t.val x)).card := card_le_card cover
      _ ≤ holes Q x + (N.image (fun t => t.val x)).card := card_union_le _ _
      _ ≤ holes Q x + ((conflicts Q p x).card + (conflicts Q w x).card) :=
        Nat.add_le_add_left (card_image_le.trans (card_union_le _ _)) _
      _ = _ := (Nat.add_assoc ..).symm
  · simp only [if_pos h]
    have hle : err p w ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin _)
    omega

/-- Sum the transported error over the bijective decoding of a whole column. -/
private theorem cost_at (Q : DenseRows m e) (v : Perm m) (x : Fin m) :
    ∃ d : Equiv.Perm Q.A, (∑ u : Q.A, err (u.val*v) (d u).val) ≤
      Q.A.card * holes Q x + (∑ u : Q.A, (conflicts Q (u.val*v) x).card) +
      (∑ w : Q.A, (conflicts Q w.val x).card) + (holes Q x + holes Q (v x))*m := by
  classical
  obtain ⟨d, hd⟩ := match_columns Q x (v x)
  let P (u : Q.A) := u.val (v x) ≠ (d u).val x
  have hmismatch : (∑ u : Q.A, if P u then m else 0) = (univ.filter P).card*m := by
    rw [← sum_filter]
    simp
  refine ⟨d, ?_⟩
  calc
    _ ≤ ∑ u : Q.A, (holes Q x + (conflicts Q (u.val*v) x).card + (conflicts Q (d u).val x).card +
        (if P u then m else 0)) := sum_le_sum fun u _ => transport Q _ _ x
    _ = Q.A.card * holes Q x + (∑ u : Q.A, (conflicts Q (u.val*v) x).card) +
        (∑ w : Q.A, (conflicts Q w.val x).card) + (univ.filter P).card*m := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, hmismatch]
      rw [Equiv.sum_comp d (fun w : Q.A => (conflicts Q w.val x).card)]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _

/-- Commuting `t` past `v` and then past `u` costs at most `24*e*m` inputs. -/
private theorem prod_comm (Q : DenseRows m e) (u v t : Q.A) :
    (err ((u.val*v.val)*t.val) (t.val*(u.val*v.val)) : ℝ) ≤ 24*e*m := by
  classical
  have left : err ((u.val*v.val)*t.val) ((u.val*t.val)*v.val) =
      err (v.val*t.val) (t.val*v.val) := by
    apply congrArg Finset.card
    ext x
    constructor <;> intro hx
    · exact mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hx).2 (congrArg u.val h)⟩
    · exact mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hx).2 (u.val.injective h)⟩
  have right : err ((u.val*t.val)*v.val) (t.val*(u.val*v.val)) =
      err (u.val*t.val) (t.val*u.val) := by
    apply card_equiv v.val
    intro x
    constructor <;> intro h <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
  have tri : err ((u.val*v.val)*t.val) (t.val*(u.val*v.val)) ≤
      err ((u.val*v.val)*t.val) ((u.val*t.val)*v.val) +
      err ((u.val*t.val)*v.val) (t.val*(u.val*v.val)) := hammingDist_triangle (β := fun _ : Fin m => Fin m) _ _ _
  rw [left, right] at tri
  have tri' : (err ((u.val*v.val)*t.val) (t.val*(u.val*v.val)) : ℝ) ≤
      (err (v.val*t.val) (t.val*v.val) : ℝ) + err (u.val*t.val) (t.val*u.val) := by exact_mod_cast tri
  linarith only [tri', Q.comm_bound _ v.property _ t.property, Q.comm_bound _ u.property _ t.property]

private theorem total_conflicts (Q : DenseRows m e) (p : Q.A → Perm m) (c : ℝ)
    (h : ∀ u t : Q.A, (err (p u*t.val) (t.val*p u) : ℝ) ≤ c) :
    (∑ x, ∑ u : Q.A, ((conflicts Q (p u) x).card : ℝ)) ≤ (Q.A.card : ℝ)^2*c := by
  classical
  have flip (w : Perm m) : (∑ x, ((conflicts Q w x).card : ℝ)) =
      ∑ t : Q.A, (err (w*t.val) (t.val*w) : ℝ) := by
    exact_mod_cast (show ∑ x, (conflicts Q w x).card = ∑ t : Q.A, err (w*t.val) (t.val*w) by
      simp only [conflicts, err, card_filter]
      rw [sum_comm])
  rw [sum_comm]
  calc
    _ = ∑ u : Q.A, ∑ t : Q.A, (err (p u*t.val) (t.val*p u) : ℝ) := sum_congr rfl fun u _ => flip (p u)
    _ ≤ ∑ _u : Q.A, ∑ _t : Q.A, c := sum_le_sum fun u _ => sum_le_sum fun t _ => h u t
    _ = _ := by simp [sq, mul_assoc]

private noncomputable def farRows (Q : DenseRows m e) (ρ : ℝ) (v : Perm m) : Finset Q.A :=
  univ.filter (fun u : Q.A => ∀ w ∈ Q.A, ρ*m < (err (u.val*v) w : ℝ))

/-- For a fixed right factor every far left factor costs at least `ρ*m` at *every*
base point. Sum this lower bound directly, without sequential Markov cuts. -/
private theorem far_weight (Q : DenseRows m e) (he : 0 ≤ e) (ρ : ℝ) (v : Q.A) :
    (m : ℝ) * ((farRows Q ρ v.val).card * (ρ*m)) ≤ 42*e*m^3 := by
  classical
  have pointwise (x : Fin m) : ((farRows Q ρ v.val).card : ℝ) * (ρ*m) ≤
      Q.A.card * (holes Q x : ℝ) + (∑ u : Q.A, ((conflicts Q (u.val*v.val) x).card : ℝ)) +
      (∑ w : Q.A, ((conflicts Q w.val x).card : ℝ)) + ((holes Q x : ℝ) + holes Q (v.val x))*m := by
    obtain ⟨d, hd⟩ := cost_at Q v.val x
    calc
      _ = ∑ _ ∈ farRows Q ρ v.val, ρ*m := by simp
      _ ≤ ∑ u ∈ farRows Q ρ v.val, (err (u.val*v.val) (d u).val : ℝ) :=
        sum_le_sum fun u hu => le_of_lt ((mem_filter.mp hu).2 (d u).val (d u).property)
      _ ≤ ∑ u : Q.A, (err (u.val*v.val) (d u).val : ℝ) := sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ ≤ _ := by exact_mod_cast hd
  have summed := sum_le_sum (s := univ) (fun x _ => pointwise x)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
    ← sum_mul, Equiv.sum_comp v.val (fun x => (holes Q x : ℝ))] at summed
  have hH := total_holes Q he
  have ha : (Q.A.card : ℝ) ≤ m := by exact_mod_cast Q.card_le
  have ha₂ := pow_le_pow_left₀ (Nat.cast_nonneg Q.A.card) ha 2
  have cost₁ := (total_conflicts Q (fun u => u.val*v.val) _ (fun u t => prod_comm Q u v t)).trans
    (mul_le_mul_of_nonneg_right ha₂ (by positivity))
  have cost₂ := (total_conflicts Q Subtype.val _ (fun u t => Q.comm_bound _ u.property _ t.property)).trans
    (mul_le_mul_of_nonneg_right ha₂ (by positivity))
  have holes₁ := mul_le_mul ha hH (by positivity) (Nat.cast_nonneg m)
  have holes₂ := mul_le_mul_of_nonneg_right (add_le_add hH hH) (Nat.cast_nonneg m)
  nlinarith only [summed, holes₁, holes₂, cost₁, cost₂]

private theorem far_rows_le (Q : DenseRows m e) {ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/10) (he : 0 ≤ e) (he' : e ≤ ρ^4/10000) (v : Q.A) :
    ((farRows Q ρ v.val).card : ℝ) ≤ ρ * Q.A.card := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hρ₁ : ρ ≤ 1 := by linarith only [hρ']
  have hs : ρ^4 ≤ ρ^2 := pow_le_pow_of_le_one hρ.le hρ₁ (by decide)
  have hehalf : e ≤ 1/2 := by linarith only [he', hs, pow_le_one₀ (n := 2) hρ.le hρ₁]
  have small : 42*e ≤ ρ^2/2 := by linarith only [he', hs, sq_nonneg ρ]
  have half : (m : ℝ)/2 ≤ Q.A.card := by
    linarith only [Q.card_ge, mul_le_mul_of_nonneg_right hehalf hm'.le]
  apply le_of_mul_le_mul_right (a := ρ) _ hρ
  calc
    ((farRows Q ρ v.val).card : ℝ)*ρ ≤ 42*e*m := by
      apply le_of_mul_le_mul_right (a := (m : ℝ)^2) _ (by positivity)
      nlinarith only [far_weight Q he ρ v]
    _ ≤ (ρ^2/2)*m := mul_le_mul_of_nonneg_right small hm'.le
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left half (sq_nonneg ρ)]

/-- At most a `ρ` fraction of ordered row products have no row within `ρ*m`
Hamming errors. In particular the decoder may be chosen from the original row set. -/
theorem DenseRows.bad_pairs_le (Q : DenseRows m e) {ρ : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/10) (he : 0 ≤ e) (he' : e ≤ ρ^4/10000) :
    (((Q.A ×ˢ Q.A).filter (fun z => ∀ w ∈ Q.A, ρ*m < (err (z.1*z.2) w : ℝ))).card : ℝ) ≤
      ρ * (Q.A.card : ℝ)^2 := by
  classical
  have split : ((Q.A ×ˢ Q.A).filter (fun z => ∀ w ∈ Q.A, ρ*m < (err (z.1*z.2) w : ℝ))).card =
      ∑ v : Q.A, (farRows Q ρ v.val).card := by
    let f (u v : Perm m) : ℕ := if ∀ w ∈ Q.A, ρ*m < (err (u*v) w : ℝ) then 1 else 0
    simp only [farRows, card_filter, sum_product]
    rw [sum_comm]
    change (∑ v ∈ Q.A, ∑ u ∈ Q.A, f u v) = ∑ v : Q.A, ∑ u : Q.A, f u.val v.val
    symm
    calc
      _ = ∑ v : Q.A, ∑ u ∈ Q.A, f u v.val := sum_congr rfl fun v _ => sum_coe_sort Q.A (fun u => f u v.val)
      _ = _ := sum_coe_sort Q.A (fun v => ∑ u ∈ Q.A, f u v)
  calc
    _ = ∑ v : Q.A, ((farRows Q ρ v.val).card : ℝ) := by exact_mod_cast split
    _ ≤ ∑ _ : Q.A, ρ*(Q.A.card : ℝ) := sum_le_sum fun v _ => far_rows_le Q hm hρ hρ' he he' v
    _ = _ := by simp [sq]; ring

end E713.Scale
