import Submission.LinearRemovalRegular

/-!
# Counting a linear family in a regular part tuple

`On` counts maps of roles, without an injectivity requirement. The crucial
point in `count_regular` is that after freezing the complement of a row, all
the other row constraints together select a *rectangle* in the remaining
three coordinates. No test by functions of two coordinates is needed.
-/

namespace Shadow713.LinearRemoval
open Finset Function
noncomputable section

/-- Each row has three different roles, and each other row meets it in at
most one coordinate. For disjoint rows the distinguished slot is arbitrary. -/
def Linear {m v : ℕ} (r : Fin m → Triple (Fin v)) : Prop :=
  (∀ i, Injective (r i)) ∧
    ∀ i e, i ≠ e → ∃ j, ∀ a b, r i a = r e b → a = j

open scoped Classical in
/-- Indicator of an ordered triple relation. -/
def bit {X : Type*} (E : Finset (Triple X)) (x : Triple X) : ℝ := if x ∈ E then 1 else 0

theorem bit_mem {X : Type*} (E : Finset (Triple X)) (x : Triple X) : bit E x ∈ Set.Icc 0 1 := by
  unfold bit; split <;> norm_num

open scoped Classical in
/-- The labeled homomorphisms on a prescribed tuple of parts, imposing the rows in `s`. -/
def On {X : Type*} {m v : ℕ} (P : Fin v → Finset X) (r : Fin m → Triple (Fin v))
    (E : Fin m → Finset (Triple X)) (s : Finset (Fin m)) :=
  (box P).filter fun x ↦ ∀ i ∈ s, x ∘ r i ∈ E i

private abbrev Outside {V : Type*} (r : Triple V) := {v : V // ¬ ∃ j, r j = v}

open scoped Classical in
private def glue {V X : Type*} (r : Triple V) (z : Outside r → X) (t : Triple X) (v : V) :=
  if h : ∃ j, r j = v then t h.choose else z ⟨v,h⟩

private theorem glue_row {V X : Type*} {r : Triple V} (hr : Injective r)
    (z : Outside r → X) (t : Triple X) (j : Fin 3) : glue r z t (r j) = t j := by
  have h : ∃ a, r a = r j := ⟨j,rfl⟩
  simp only [glue, dif_pos h, hr h.choose_spec]

private theorem glue_out {V X : Type*} {r : Triple V} (z : Outside r → X) (t : Triple X)
    (j : Outside r) : glue r z t j.val = z j := by simp only [glue, dif_neg j.property]

private theorem glue_restore {V X : Type*} (r : Triple V) (x : V → X) :
    glue r (fun j ↦ x j.val) (x ∘ r) = x := by
  funext v; dsimp only [glue]; split
  next h => exact congrArg x h.choose_spec
  next => rfl

private theorem sum_split {v : ℕ} {X : Type*} (P : Fin v → Finset X) (r : Triple (Fin v))
    (hr : Injective r) (f : (Fin v → X) → ℝ) :
    ∑ x ∈ box P, f x = ∑ z ∈ box (fun j : Outside r ↦ P j.val),
      ∑ t ∈ box (P ∘ r), f (glue r z t) := by
  classical
  rw [← sum_product']
  apply sum_nbij' (fun x ↦ ((fun j : Outside r ↦ x j.val), x ∘ r))
    (fun u ↦ glue r u.1 u.2)
  · intro x hx
    exact mem_product.mpr ⟨mem_box.mpr fun j ↦ mem_box.mp hx j.val,
      mem_box.mpr fun i ↦ mem_box.mp hx (r i)⟩
  · intro u hu
    obtain ⟨hz, ht⟩ := mem_product.mp hu
    apply mem_box.mpr; intro j
    by_cases h : ∃ i, r i = j
    · obtain ⟨i,rfl⟩ := h
      rw [glue_row hr]; exact mem_box.mp ht i
    · rw [glue, dif_neg h]; exact mem_box.mp hz ⟨j,h⟩
  · exact fun x _ ↦ glue_restore r x
  · rintro ⟨z,t⟩ _
    exact Prod.ext (funext (glue_out z t)) (funext (glue_row hr z t))
  · exact fun x _ ↦ congrArg f (glue_restore r x).symm

private theorem split_volume {v : ℕ} {X : Type*} (P : Fin v → Finset X) (r : Triple (Fin v))
    (hr : Injective r) : ((box P).card : ℝ) =
      (box (fun j : Outside r ↦ P j.val)).card * ((box (P ∘ r)).card : ℝ) := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using sum_split P r hr (fun _ ↦ (1:ℝ))

/-- Fixing the outside variables makes the constraints from all previously
imposed rows equivalent to membership in a coordinatewise sub-box. -/
private theorem rectangle {v m : ℕ} {X : Type*} (P : Fin v → Finset X)
    (r : Fin m → Triple (Fin v)) (hr : Linear r) (E : Fin m → Finset (Triple X))
    (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) (z : Outside (r i) → X) :
    ∃ W : Fin 3 → Finset X, (∀ j, W j ⊆ P (r i j)) ∧
      ∀ t ∈ box (P ∘ r i), (∀ e ∈ s, glue (r i) z t ∘ r e ∈ E e) ↔ t ∈ box W := by
  classical
  have hslot (e) (he : e ∈ s) := hr.2 i e (fun h ↦ hi (h ▸ he))
  let slot (e) := if h : e ∈ s then (hslot e h).choose else 0
  have hcoord (e) (he : e ∈ s) (a b) (h : r i a = r e b) : a = slot e := by
    simpa [slot, he] using (hslot e he).choose_spec a b h
  have heq (e) (he : e ∈ s) (t : Triple X) : glue (r i) z t ∘ r e =
      glue (r i) z (fun _ ↦ t (slot e)) ∘ r e := by
    funext b; dsimp only [comp_apply, glue]; split
    next h => exact congrArg t (hcoord e he _ b h.choose_spec)
    next => rfl
  let W (j) := (P (r i j)).filter fun x ↦
    ∀ e ∈ s, slot e = j → glue (r i) z (fun _ ↦ x) ∘ r e ∈ E e
  refine ⟨W, fun _ ↦ filter_subset .., ?_⟩
  intro t ht
  constructor
  · intro h; apply mem_box.mpr; intro j
    refine mem_filter.mpr ⟨mem_box.mp ht j, ?_⟩
    rintro e he rfl
    exact heq e he t ▸ h e he
  · intro h e he
    rw [heq e he t]
    exact (mem_filter.mp (mem_box.mp h (slot e))).2 e he rfl

private theorem count_insert {m v : ℕ} {X : Type*} (P : Fin v → Finset X)
    (r : Fin m → Triple (Fin v)) (hr : Linear r) (E : Fin m → Finset (Triple X))
    (s : Finset (Fin m)) (i : Fin m) (hi : i ∉ s) (d η : ℝ)
    (hreg : Regular (bit (E i)) (P ∘ r i) d η) :
    d * (On P r E s).card - η * (box P).card ≤ (On P r E (insert i s)).card := by
  classical
  let ok (x : Fin v → X) := ∀ e ∈ s, x ∘ r e ∈ E e
  let F (x : Fin v → X) := if ok x then bit (E i) (x ∘ r i) - d else 0
  have hslice (z : Outside (r i) → X) :
      -(η * (box (P ∘ r i)).card) ≤ ∑ t ∈ box (P ∘ r i), F (glue (r i) z t) := by
    obtain ⟨W,hW,hw⟩ := rectangle P r hr E s i hi z
    have hsub : box W ⊆ box (P ∘ r i) := Fintype.piFinset_subset _ _ hW
    have hsum : (∑ t ∈ box (P ∘ r i), F (glue (r i) z t)) = ∑ t ∈ box W, (bit (E i) t-d) := by
      calc _ = ∑ t ∈ box (P ∘ r i), if t ∈ box W then bit (E i) t-d else 0 := by
             apply sum_congr rfl; intro t ht
             have ht' : glue (r i) z t ∘ r i = t := funext (glue_row (hr.1 i) z t)
             simp only [F, ok, hw t ht, ht']
           _ = _ := by rw [sum_ite_mem, inter_eq_right.mpr hsub]
    rw [hsum]
    exact (abs_le.mp (hreg W hW)).1
  have hsum := sum_le_sum (s := box (fun j : Outside (r i) ↦ P j.val)) fun z _ ↦ hslice z
  rw [← sum_split P (r i) (hr.1 i) F, sum_const, nsmul_eq_mul] at hsum
  have hsum' : -(η * (box P).card) ≤ ∑ x ∈ box P, F x := by
    rw [split_volume P (r i) (hr.1 i)]
    linarith only [hsum]
  have hdiff : (∑ x ∈ box P, F x) = (On P r E (insert i s)).card - d * (On P r E s).card := by
    calc _ = ∑ x ∈ box P, ((if ∀ e ∈ insert i s, x ∘ r e ∈ E e then (1:ℝ) else 0) -
                              d * (if ok x then 1 else 0)) := by
           apply sum_congr rfl; intro x _
           have hh : (∀ e ∈ insert i s, x ∘ r e ∈ E e) ↔ x ∘ r i ∈ E i ∧ ok x := forall_mem_insert _ _ _
           simp only [hh]
           by_cases hs : ok x <;> by_cases he : x ∘ r i ∈ E i <;> simp [F, bit, hs, he]
         _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole, sum_boole]; rfl
  linarith only [hdiff, hsum']

/-- Counting lemma. On a tuple of parts with every row regular with model at
least `δ`, the homomorphism density is at least `δ^m - m*η`. -/
theorem count_regular {m v : ℕ} {X : Type*} (P : Fin v → Finset X)
    (r : Fin m → Triple (Fin v)) (hr : Linear r) (E : Fin m → Finset (Triple X))
    (d : Fin m → ℝ) (δ η : ℝ) (hδ : δ ∈ Set.Icc 0 1) (hη : 0 ≤ η)
    (hd : ∀ i, δ ≤ d i) (hreg : ∀ i, Regular (bit (E i)) (P ∘ r i) (d i) η) :
    (δ^m - m*η) * (box P).card ≤ (On P r E univ).card := by
  classical
  suffices h : ∀ s : Finset (Fin m), (δ^s.card - s.card*η) * (box P).card ≤ (On P r E s).card by
    simpa only [card_univ, Fintype.card_fin] using h univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [On]
  | @insert i s hi ih =>
    have h := count_insert P r hr E s i hi (d i) η (hreg i)
    rw [card_insert_of_notMem hi, Nat.cast_succ, pow_succ]
    have hc : 0 ≤ ((box P).card : ℝ) := by positivity
    have herror : 0 ≤ (1-δ) * (s.card*η) * (box P).card := by
      apply mul_nonneg _ hc; exact mul_nonneg (sub_nonneg.mpr hδ.2) (by positivity)
    nlinarith only [h, herror, mul_le_mul_of_nonneg_left ih hδ.1,
      mul_le_mul_of_nonneg_right (hd i) (show 0 ≤ ((On P r E s).card : ℝ) by positivity)]

end
end Shadow713.LinearRemoval
