import Submission.TreeBasic

/-!
# Trees of prescribed signed height and their integer charges

A finite recursive approximation to the height-one first-passage tree has mass
arbitrarily close to one.  Grafting copies gives mass at least one half at every
natural signed height.  The charge lemmas below use only the recursive integer
output equations, not a probabilistic interpretation.
-/

namespace Erdos1.TreeCodes

open scoped BigOperators

noncomputable section

/-- Local mass bounds, named separately from the determinant module. -/
theorem height_mass_nonneg (t : Tree) : 0 ≤ mass t := by
  induction t with
  | empty => norm_num [mass]
  | leaf => norm_num [mass]
  | node l r hl hr => exact div_nonneg (add_nonneg hl hr) (by norm_num)

theorem height_mass_le_one (t : Tree) : mass t ≤ 1 := by
  induction t with
  | empty => norm_num [mass]
  | leaf => norm_num [mass]
  | node l r hl hr =>
    change (mass l + mass r) / 2 ≤ 1
    linarith

/-- Substitution at every leaf multiplies the recursive masses. -/
theorem mass_graft (t u : Tree) : mass (graft t u) = mass t * mass u := by
  induction t with
  | empty => simp [graft, mass]
  | leaf => simp [graft, mass]
  | node l r hl hr =>
    simp only [graft, mass, hl, hr]
    ring

/-- Substitution adds signed terminal heights. -/
theorem AllHeight_graft (t u : Tree) (h k : ℤ)
    (ht : AllHeight t h) (hu : AllHeight u k) :
    AllHeight (graft t u) (h + k) := by
  induction t generalizing h with
  | empty => trivial
  | leaf =>
    have hh : h = 0 := ht
    simpa [graft, hh] using hu
  | node l r hl hr =>
    rcases ht with ⟨htl, htr⟩
    change AllHeight (graft l u) (h + k - 1) ∧
      AllHeight (graft r u) (h + k + 1)
    constructor
    · convert hl (h - 1) htl using 1
      ring
    · convert hr (h + 1) htr using 1
      ring

/-- The finite height-one approximation: missing tree initially, then one
successful left leaf and two successive copies on the right branch. -/
def height_oneTree : ℕ → Tree
  | 0 => .empty
  | n + 1 => .node .leaf (graft (height_oneTree n) (height_oneTree n))

theorem height_oneTree_allHeight (n : ℕ) : AllHeight (height_oneTree n) 1 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change AllHeight .leaf (1 - 1) ∧
      AllHeight (graft (height_oneTree n) (height_oneTree n)) (1 + 1)
    exact ⟨by norm_num [AllHeight], AllHeight_graft _ _ 1 1 ih ih⟩

theorem height_oneTree_mass_succ (n : ℕ) :
    mass (height_oneTree (n + 1)) = (1 + mass (height_oneTree n) ^ 2) / 2 := by
  simp only [height_oneTree, mass, mass_graft]
  ring

/-- An explicit error bound, proved solely from `p' = (1 + p²) / 2`. -/
theorem height_oneTree_deficit (n : ℕ) :
    1 - mass (height_oneTree n) ≤ 2 / ((n : ℝ) + 2) := by
  induction n with
  | zero => norm_num [height_oneTree, mass]
  | succ n ih =>
    let p := mass (height_oneTree n)
    have hp0 : 0 ≤ p := height_mass_nonneg _
    have hp1 : p ≤ 1 := height_mass_le_one _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd : 0 < (n : ℝ) + 2 := by positivity
    have ha : 2 / ((n : ℝ) + 2) ≤ 1 := (div_le_one hd).2 (by linarith)
    have hprod : 0 ≤ (2 / ((n : ℝ) + 2) - (1 - p)) *
        (2 - 2 / ((n : ℝ) + 2) - (1 - p)) :=
      mul_nonneg (sub_nonneg.mpr ih) (by linarith)
    calc
      1 - mass (height_oneTree (n + 1)) = 1 - (1 + p ^ 2) / 2 := by
        rw [height_oneTree_mass_succ]
      _ ≤ 2 / ((n : ℝ) + 2) - (2 / ((n : ℝ) + 2)) ^ 2 / 2 := by
        nlinarith [hprod]
      _ = 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2 := by
        field_simp
        ring
      _ ≤ 2 / (((n + 1 : ℕ) : ℝ) + 2) := by
        rw [Nat.cast_add, Nat.cast_one]
        apply (div_le_div_iff₀ (sq_pos_of_pos hd) (by positivity)).2
        nlinarith

/-- Repeated leaf substitution, with the leaf as its zeroth power. -/
def height_graftPower (t : Tree) : ℕ → Tree
  | 0 => .leaf
  | n + 1 => graft t (height_graftPower t n)

theorem height_graftPower_mass (t : Tree) (n : ℕ) :
    mass (height_graftPower t n) = mass t ^ n := by
  induction n with
  | zero => simp [height_graftPower, mass]
  | succ n ih => simp [height_graftPower, mass_graft, ih, pow_succ, mul_comm]

theorem height_graftPower_allHeight (t : Tree) (h : ℤ)
    (ht : AllHeight t h) (n : ℕ) :
    AllHeight (height_graftPower t n) ((n : ℤ) * h) := by
  induction n with
  | zero => simp [height_graftPower, AllHeight]
  | succ n ih =>
    simpa [height_graftPower, Nat.cast_add, Nat.cast_one, add_mul, add_comm] using
      AllHeight_graft t (height_graftPower t n) h ((n : ℤ) * h) ht ih

/-- The elementary Bernoulli bound for a nonnegative tree mass. -/
theorem height_mass_pow_lower (t : Tree) (n : ℕ) :
    1 - (n : ℝ) * (1 - mass t) ≤ mass t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (height_mass_nonneg t)
    have hsq := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (1 - mass t))
    nlinarith

/-- Every natural signed height admits a finite tree of mass at least one half. -/
theorem exists_allHeight_mass_ge_half (H : ℕ) :
    ∃ t : Tree, AllHeight t (H : ℤ) ∧ (1 / 2 : ℝ) ≤ mass t := by
  let t := height_oneTree (4 * H)
  refine ⟨height_graftPower t H, ?_, ?_⟩
  · simpa using height_graftPower_allHeight t 1 (height_oneTree_allHeight (4 * H)) H
  · rw [height_graftPower_mass]
    have hdef : 1 - mass t ≤ 2 / (4 * (H : ℝ) + 2) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using height_oneTree_deficit (4 * H)
    have hmul := mul_le_mul_of_nonneg_left hdef (Nat.cast_nonneg (α := ℝ) H)
    have hconst : (H : ℝ) * (2 / (4 * (H : ℝ) + 2)) ≤ 1 / 2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 4 * (H : ℝ) + 2)).2
      nlinarith
    have hpow := height_mass_pow_lower t H
    linarith

/-! ## Integer charges -/

private lemma height_leafSum_empty (e : Vertex .empty → ℤ) : leafSum .empty e = 0 := by
  unfold leafSum
  exact Finset.sum_eq_zero (fun x _ => nomatch x)

private lemma height_leafSum_leaf (e : Vertex .leaf → ℤ) : leafSum .leaf e = e () := by
  unfold leafSum
  change (∑ x : Unit, e ()) = e ()
  exact Fintype.sum_unique _

private lemma height_leafSum_node (l r : Tree) (e : Vertex (.node l r) → ℤ) :
    leafSum (.node l r) e =
      leafSum l (fun x => e (.inr (.inl x))) +
      leafSum r (fun x => e (.inr (.inr x))) := by
  unfold leafSum
  change (∑ x : Leaf l ⊕ Leaf r, e (leafEmbed (.node l r) x)) = _
  rw [Fintype.sum_sum_type]
  rfl

private lemma height_sum_node (l r : Tree) (e : Vertex (.node l r) → ℤ) :
    (∑ x, e x) = e (.inl ()) + (∑ x : Vertex l, e (.inr (.inl x))) +
      ∑ x : Vertex r, e (.inr (.inr x)) := by
  change Unit ⊕ (Vertex l ⊕ Vertex r) → ℤ at e
  change (∑ x : Unit ⊕ (Vertex l ⊕ Vertex r), e x) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  ring

/-- For a kernel vector on a tree of signed height `h`, total integer charge is
`(1 - h)` times the terminal charge.  No coefficient bound is required. -/
theorem sum_eq_height_leafSum (t : Tree) (h : ℤ) (e : Vertex t → ℤ)
    (ht : AllHeight t h) (hout : output t e = 0) :
    (∑ v, e v) = (1 - h) * leafSum t e := by
  induction t generalizing h with
  | empty =>
    rw [height_leafSum_empty, mul_zero]
    exact Finset.sum_eq_zero (fun x _ => nomatch x)
  | leaf =>
    have hh : h = 0 := ht
    subst h
    rw [height_leafSum_leaf]
    change (∑ v : Unit, e v) = (1 - (0 : ℤ)) * e ()
    simp only [sub_zero, one_mul]
    exact Fintype.sum_unique _
  | node l r hl hr =>
    have houtl : output l (fun x => e (.inr (.inl x))) = 0 := by
      funext x
      exact congrFun hout (.inr (.inl x))
    have houtr : output r (fun x => e (.inr (.inr x))) = 0 := by
      funext x
      exact congrFun hout (.inr (.inr x))
    have hroot : e (.inl ()) + leafSum l (fun x => e (.inr (.inl x))) -
        leafSum r (fun x => e (.inr (.inr x))) = 0 := congrFun hout (.inl ())
    rw [height_sum_node, height_leafSum_node,
      hl (h - 1) _ ht.1 houtl, hr (h + 1) _ ht.2 houtr]
    nlinarith

/-- A ternary kernel vector with zero terminal charge is identically zero.
At each internal vertex the child charges sum to zero, and their difference is
in `[-1,1]`; integrality forces both child charges to vanish. -/
theorem kernel_leafSum_zero (t : Tree) (e : Vertex t → ℤ)
    (he : ∀ v, |e v| ≤ 1) (hout : output t e = 0) (hs : leafSum t e = 0) :
    e = 0 := by
  induction t with
  | empty =>
    funext x
    exact nomatch x
  | leaf =>
    rw [height_leafSum_leaf] at hs
    funext x
    cases x
    exact hs
  | node l r hl hr =>
    have houtl : output l (fun x => e (.inr (.inl x))) = 0 := by
      funext x
      exact congrFun hout (.inr (.inl x))
    have houtr : output r (fun x => e (.inr (.inr x))) = 0 := by
      funext x
      exact congrFun hout (.inr (.inr x))
    have hroot : e (.inl ()) + leafSum l (fun x => e (.inr (.inl x))) -
        leafSum r (fun x => e (.inr (.inr x))) = 0 := congrFun hout (.inl ())
    rw [height_leafSum_node] at hs
    obtain ⟨hlo, hhi⟩ := abs_le.mp (he (.inl ()))
    have hsl : leafSum l (fun x => e (.inr (.inl x))) = 0 := by omega
    have hsr : leafSum r (fun x => e (.inr (.inr x))) = 0 := by omega
    have hel := hl _ (fun x => he (.inr (.inl x))) houtl hsl
    have her := hr _ (fun x => he (.inr (.inr x))) houtr hsr
    funext v
    rcases v with u | (x | x)
    · cases u
      change e (.inl ()) = 0
      omega
    · exact congrFun hel x
    · exact congrFun her x

/-- The absolute terminal charge of a ternary vector is bounded by the number
of terminal leaves.  This does not require the kernel or height hypotheses. -/
theorem abs_leafSum_le (t : Tree) (e : Vertex t → ℤ) (he : ∀ v, |e v| ≤ 1) :
    |leafSum t e| ≤ (Fintype.card (Leaf t) : ℤ) := by
  calc
    |leafSum t e| = |∑ x : Leaf t, e (leafEmbed t x)| := rfl
    _ ≤ ∑ x : Leaf t, |e (leafEmbed t x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Leaf t, (1 : ℤ) := Finset.sum_le_sum (fun x _ => he (leafEmbed t x))
    _ = (Fintype.card (Leaf t) : ℤ) := by simp

end

end Erdos1.TreeCodes
