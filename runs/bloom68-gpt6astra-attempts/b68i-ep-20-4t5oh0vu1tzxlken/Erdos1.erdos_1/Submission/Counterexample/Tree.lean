import Submission.Counterexample.TreeBase

/-!
# Boolean-tree fronts

Observation together with count determines a tree. Fronts are exactly the
minimum-count trees in their observation fibers, and every fiber has a unique
front. Their cardinalities satisfy the defining recurrence for `modulus`.
-/

namespace Erdos1Counterexample

theorem cube_card (k : ℕ) : Fintype.card (Cube k) = cubeSize k := by
  induction k with
  | zero => change Fintype.card Bool = 2; decide
  | succ k ih =>
      change Fintype.card (Cube k × Bool × Cube k) = 2 * cubeSize k ^ 2
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ih]
      ring

/-- A tree is determined by its observation and its count. -/
theorem observe_count_injective (k : ℕ) :
    ∀ x y : Cube k, observe k x = observe k y → count k x = count k y → x = y := by
  induction k with
  | zero =>
      intro x y _ hc
      change x.toNat = y.toNat at hc
      cases x <;> cases y <;> first | rfl | simp at hc
  | succ k ih =>
      rintro ⟨xl, xb, xr⟩ ⟨yl, yb, yr⟩ ho hc
      have hd : (count k xl : ℤ) - count k xr = (count k yl : ℤ) - count k yr :=
        congrArg Prod.fst ho
      have hl : observe k xl = observe k yl := congrArg (fun z => z.2.1) ho
      have hr : observe k xr = observe k yr := congrArg (fun z => z.2.2) ho
      change count k xl + xb.toNat + count k xr =
        count k yl + yb.toNat + count k yr at hc
      have hxb : xb.toNat ≤ 1 := by cases xb <;> decide
      have hyb : yb.toNat ≤ 1 := by cases yb <;> decide
      have hcl : count k xl = count k yl := by omega
      have hcr : count k xr = count k yr := by omega
      have hb : xb = yb := by
        have hb' : xb.toNat = yb.toNat := by omega
        cases xb <;> cases yb <;> simp_all
      exact Prod.ext (ih xl yl hl hcl) (Prod.ext hb (ih xr yr hr hcr))

/-- Every non-front has a tree in the same observation fiber with count one less. -/
theorem not_front_exists_predecessor (k : ℕ) :
    ∀ x : Cube k, ¬ IsFront k x →
      ∃ y : Cube k, observe k y = observe k x ∧ count k y + 1 = count k x := by
  induction k with
  | zero =>
      intro x hx
      cases x with
      | false => exact (hx rfl).elim
      | true => exact ⟨false, rfl, rfl⟩
  | succ k ih =>
      rintro ⟨l, b, r⟩ hx
      cases b with
      | true =>
          refine ⟨(l, false, r), rfl, ?_⟩
          simp only [count, Bool.toNat_false, Bool.toNat_true]
          omega
      | false =>
          have hl : ¬ IsFront k l := fun hl => hx ⟨rfl, Or.inl hl⟩
          have hr : ¬ IsFront k r := fun hr => hx ⟨rfl, Or.inr hr⟩
          obtain ⟨l', hol, hcl⟩ := ih l hl
          obtain ⟨r', hor, hcr⟩ := ih r hr
          refine ⟨(l', true, r'), ?_, ?_⟩
          · have hd : (count k l' : ℤ) - count k r' =
                (count k l : ℤ) - count k r := by omega
            exact Prod.ext hd (Prod.ext hol hor)
          · simp only [count, Bool.toNat_false, Bool.toNat_true]
            omega

/-- A front has minimum count in its observation fiber. -/
theorem front_minimal_count (k : ℕ) :
    ∀ x y : Cube k, IsFront k x → observe k x = observe k y → count k x ≤ count k y := by
  induction k with
  | zero =>
      intro x y hx _
      change x = false at hx
      subst x
      exact Nat.zero_le _
  | succ k ih =>
      rintro ⟨xl, xb, xr⟩ ⟨yl, yb, yr⟩ ⟨rfl, hf⟩ ho
      have hd : (count k xl : ℤ) - count k xr = (count k yl : ℤ) - count k yr :=
        congrArg Prod.fst ho
      have hl : observe k xl = observe k yl := congrArg (fun z => z.2.1) ho
      have hr : observe k xr = observe k yr := congrArg (fun z => z.2.2) ho
      simp only [count, Bool.toNat_false, Nat.add_zero]
      rcases hf with hf | hf
      · have hc := ih xl yl hf hl
        omega
      · have hc := ih xr yr hf hr
        omega

/-- Every realized observation has a front representative. -/
theorem front_exists (k : ℕ) (x : Cube k) :
    ∃ y : Cube k, IsFront k y ∧ observe k y = observe k x := by
  classical
  generalize hn : count k x = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
      by_cases hx : IsFront k x
      · exact ⟨x, hx, rfl⟩
      · obtain ⟨z, ho, hc⟩ := not_front_exists_predecessor k x hx
        obtain ⟨y, hy, hyo⟩ := ih (count k z) (by omega) z rfl
        exact ⟨y, hy, hyo.trans ho⟩

/-- Two fronts with the same observation coincide. -/
theorem front_unique (k : ℕ) {x y : Cube k}
    (hx : IsFront k x) (hy : IsFront k y) (ho : observe k x = observe k y) : x = y :=
  observe_count_injective k x y ho
    (Nat.le_antisymm (front_minimal_count k x y hx ho)
      (front_minimal_count k y x hy ho.symm))

@[simp] theorem mem_fronts (k : ℕ) (x : Cube k) : x ∈ fronts k ↔ IsFront k x := by
  classical
  simp [fronts]

/-- The front set is a subset of the full Boolean cube. -/
theorem fronts_card_le_cubeSize (k : ℕ) : (fronts k).card ≤ cubeSize k := by
  calc
    (fronts k).card ≤ Fintype.card (Cube k) := Finset.card_le_univ _
    _ = cubeSize k := cube_card k

/-- Inclusion–exclusion for fronts with a front left or right child. -/
theorem fronts_card_succ_add (k : ℕ) :
    (fronts (k + 1)).card + (fronts k).card ^ 2 =
      2 * cubeSize k * (fronts k).card := by
  classical
  let F : Finset (Cube k × Bool × Cube k) := fronts (k + 1)
  have hF (l : Cube k) (b : Bool) (r : Cube k) :
      (l, b, r) ∈ F ↔ b = false ∧ (IsFront k l ∨ IsFront k r) :=
    mem_fronts (k + 1) (l, b, r)
  let L : Finset (Cube k × Bool × Cube k) :=
    (fronts k).product (({false} : Finset Bool).product (Finset.univ : Finset (Cube k)))
  let R : Finset (Cube k × Bool × Cube k) :=
    (Finset.univ : Finset (Cube k)).product (({false} : Finset Bool).product (fronts k))
  change F.card + (fronts k).card ^ 2 = 2 * cubeSize k * (fronts k).card
  have hU : F = L ∪ R := by
    ext ⟨l, b, r⟩
    simp only [hF, L, R, Finset.mem_union, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_singleton, Finset.mem_univ, mem_fronts, and_true, true_and]
    tauto
  have hI : L ∩ R =
      (fronts k).product (({false} : Finset Bool).product (fronts k)) := by
    ext ⟨l, b, r⟩
    simp only [L, R, Finset.mem_inter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true, true_and]
    tauto
  calc
    F.card + (fronts k).card ^ 2 = (L ∪ R).card + (L ∩ R).card := by
      rw [← hU, hI]
      simp only [Finset.product_eq_sprod, Finset.card_product, Finset.card_singleton, one_mul, pow_two]
    _ = L.card + R.card := Finset.card_union_add_card_inter L R
    _ = 2 * cubeSize k * (fronts k).card := by
      simp only [L, R, Finset.product_eq_sprod, Finset.card_product, Finset.card_singleton, Finset.card_univ,
        one_mul, cube_card]
      ring

/-- The natural-number form of the front-cardinality recurrence. -/
theorem fronts_card_succ (k : ℕ) :
    (fronts (k + 1)).card = (fronts k).card * (2 * cubeSize k - (fronts k).card) := by
  have h := fronts_card_succ_add k
  calc
    (fronts (k + 1)).card = 2 * cubeSize k * (fronts k).card - (fronts k).card ^ 2 := by
      omega
    _ = (fronts k).card * (2 * cubeSize k - (fronts k).card) := by
      rw [Nat.mul_sub_left_distrib]
      congr 1 <;> ring

/-- There are exactly `modulus k` front representatives at depth `k`. -/
theorem fronts_card (k : ℕ) : (fronts k).card = modulus k := by
  induction k with
  | zero =>
      have h : fronts 0 = ({(false : Cube 0)} : Finset (Cube 0)) := by
        apply Finset.ext
        intro b
        exact (mem_fronts 0 b).trans Finset.mem_singleton.symm
      exact (congrArg Finset.card h).trans (Finset.card_singleton _)
  | succ k ih =>
      rw [fronts_card_succ, ih]
      rfl

end Erdos1Counterexample
