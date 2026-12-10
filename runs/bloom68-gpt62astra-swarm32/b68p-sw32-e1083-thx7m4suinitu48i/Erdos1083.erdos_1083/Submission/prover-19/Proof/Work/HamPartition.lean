import Submission.Proof.Work.HamBasic

/-!
# Polynomial bisections and strict sign cells

`SandwichOracle` is an input, not an axiom of this file. It is the homogeneous finite
ham sandwich theorem in the coordinates and strict-side convention of `Work.HamBasic`.
`exists_bisect` bisects all `m` colors with a nonzero polynomial of degree at most
`d * m^(1/d)`. `exists_sign_partition` constructs `t` factors with product degree at most
`2 * d² * 2^(t/d)` and at most `⌊n / 2^t⌋` labels in each strict sign condition.
Labels need not have distinct locations. The cells cover the complement of the product
zero set, with no bound asserted on the number of labels on the zero set itself.
-/

namespace HamCut.Partition

universe u

noncomputable section

open scoped Classical

/-- The sole geometric input, polymorphic in the number of colors and in the label type. -/
abbrev SandwichOracle : Prop := ∀ (m : ℕ) (β : Type u) [Fintype β]
  (col : β → Fin m) (v : β → Coeff m), ∃ h : Coeff m, h ≠ 0 ∧ Balanced col v h

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ
abbrev Exponent (d : ℕ) := Fin d →₀ ℕ

/-- False denotes the strictly negative side and true the strictly positive side. -/
def StrictSide : Bool → ℝ → Prop
  | false, z => z < 0
  | true, z => 0 < z

/-- Each open side contains at most half the labels of each color. -/
def Bisects {α : Type*} [Fintype α] {d m : ℕ} (pts : α → Point d)
    (col : α → Fin m) (f : Poly d) : Prop :=
  ∀ (i : Fin m) (b : Bool),
    2 * (Finset.univ.filter fun a => col a = i ∧ StrictSide b (MvPolynomial.eval (pts a) f)).card ≤
      (Finset.univ.filter fun a => col a = i).card

/-- Veronese-type lift with a freely chosen list of exponents. -/
def veronese {d m : ℕ} (e : Fin (m + 1) → Exponent d) (x : Point d) : Coeff m :=
  fun i => (e i).prod fun j n => x j ^ n

/-- Translate a homogeneous cut of the lifted vectors into a polynomial cut. -/
def cutPoly {d m : ℕ} (e : Fin (m + 1) → Exponent d) (h : Coeff m) : Poly d :=
  ∑ i, MvPolynomial.monomial (e i) (h i)

theorem eval_cutPoly {d m : ℕ} (e : Fin (m + 1) → Exponent d) (h : Coeff m) (x : Point d) :
    MvPolynomial.eval x (cutPoly e h) = dotH (veronese e x) h := by
  simp only [cutPoly, map_sum, MvPolynomial.eval_monomial, dotH, veronese, mul_comm]

theorem coeff_cutPoly {d m : ℕ} (e : Fin (m + 1) ↪ Exponent d) (h : Coeff m) (i : Fin (m + 1)) :
    MvPolynomial.coeff (e i) (cutPoly e h) = h i := by
  simp [cutPoly, MvPolynomial.coeff_sum, e.injective.eq_iff]

theorem cutPoly_ne_zero {d m : ℕ} (e : Fin (m + 1) ↪ Exponent d) {h : Coeff m} (hh : h ≠ 0) :
    cutPoly e h ≠ 0 := by
  intro hz
  apply hh
  funext i
  rw [← coeff_cutPoly e h i, hz, MvPolynomial.coeff_zero]
  rfl

theorem totalDegree_cutPoly_le {d m D : ℕ} (e : Fin (m + 1) → Exponent d) (h : Coeff m)
    (he : ∀ i, (e i).sum (fun _ n => n) ≤ D) : (cutPoly e h).totalDegree ≤ D :=
  MvPolynomial.totalDegree_finsetSum_le fun i _ =>
    (MvPolynomial.totalDegree_monomial_le (e i) (h i)).trans (he i)

/-- Obtain the coefficients of a bisecting linear combination of the specified monomials. -/
theorem exists_bisect_coeffs (oracle : SandwichOracle.{u}) {α : Type u} [Fintype α]
    {d m : ℕ} (pts : α → Point d) (col : α → Fin m) (e : Fin (m + 1) → Exponent d) :
    ∃ h : Coeff m, h ≠ 0 ∧ Bisects pts col (cutPoly e h) := by
  obtain ⟨h, hh, hb⟩ := oracle m α col (fun a => veronese e (pts a))
  refine ⟨h, hh, fun i b => ?_⟩
  cases b with
  | false => simpa only [StrictSide, eval_cutPoly] using (hb i).1
  | true => simpa only [StrictSide, eval_cutPoly] using (hb i).2

/-- Any `m+1` different monomials of degree at most `D` suffice for an `m`-color cut. -/
theorem exists_bisect_of_exponents (oracle : SandwichOracle.{u}) {α : Type u} [Fintype α]
    {d m D : ℕ} (pts : α → Point d) (col : α → Fin m) (e : Fin (m + 1) ↪ Exponent d)
    (he : ∀ i, (e i).sum (fun _ n => n) ≤ D) :
    ∃ f : Poly d, f ≠ 0 ∧ f.totalDegree ≤ D ∧ Bisects pts col f := by
  obtain ⟨h, hh, hb⟩ := exists_bisect_coeffs oracle pts col e
  exact ⟨cutPoly e h, cutPoly_ne_zero e hh, totalDegree_cutPoly_le e h he, hb⟩

/-- The exponent box `{0,…,q}^d` supplies `(q+1)^d` monomials of degree at most `d*q`. -/
theorem exists_box_exponents {d m q : ℕ} (hbox : m + 1 ≤ (q + 1) ^ d) :
    ∃ e : Fin (m + 1) ↪ Exponent d, ∀ i, (e i).sum (fun _ n => n) ≤ d * q := by
  obtain ⟨w⟩ : Nonempty (Fin (m + 1) ↪ (Fin d → Fin (q + 1))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hbox)
  let E (i : Fin (m + 1)) : Exponent d := Finsupp.equivFunOnFinite.symm fun j => (w i j).val
  have hE : Function.Injective E := by
    intro i j h
    exact w.injective (funext fun k => Fin.ext (congrArg (fun s : Exponent d => s k) h))
  refine ⟨⟨E, hE⟩, fun i => ?_⟩
  change (E i).sum (fun _ n => n) ≤ d * q
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ j, E i j ≤ ∑ _j : Fin d, q := Finset.sum_le_sum fun j _ => Nat.le_of_lt_succ (w i j).isLt
       _ = d * q := by simp

/-- Polynomial ham sandwich with an integer coordinate-degree budget. -/
theorem exists_bisect_box (oracle : SandwichOracle.{u}) {α : Type u} [Fintype α]
    {d m q : ℕ} (pts : α → Point d) (col : α → Fin m) (hbox : m + 1 ≤ (q + 1) ^ d) :
    ∃ f : Poly d, f ≠ 0 ∧ f.totalDegree ≤ d * q ∧ Bisects pts col f := by
  obtain ⟨e, he⟩ := exists_box_exponents hbox
  exact exists_bisect_of_exponents oracle pts col e he

/-- Guth-style polynomial bisection: degree at most `d * m^(1/d)`, including `m = 0`. -/
theorem exists_bisect (oracle : SandwichOracle.{u}) {α : Type u} [Fintype α]
    {d m : ℕ} (hd : 0 < d) (pts : α → Point d) (col : α → Fin m) :
    ∃ f : Poly d, f ≠ 0 ∧ (f.totalDegree : ℝ) ≤ d * (m : ℝ) ^ (d : ℝ)⁻¹ ∧ Bisects pts col f := by
  let r := (m : ℝ) ^ (d : ℝ)⁻¹
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hpow : r ^ d = m := Real.rpow_inv_natCast_pow (Nat.cast_nonneg m) hd.ne'
  have hbox : m < (⌊r⌋₊ + 1) ^ d := by
    have hlt := pow_lt_pow_left₀ (Nat.lt_floor_add_one r) hr hd.ne'
    rw [hpow] at hlt
    exact_mod_cast hlt
  obtain ⟨f, hf, hD, hbis⟩ := exists_bisect_box oracle pts col hbox
  refine ⟨f, hf, ?_, hbis⟩
  calc (f.totalDegree : ℝ) ≤ (d : ℝ) * ⌊r⌋₊ := by exact_mod_cast hD
       _ ≤ d * r := mul_le_mul_of_nonneg_left (Nat.floor_le hr) (Nat.cast_nonneg d)

/- Bisecting a family of label sets -/

/-- A separate copy of each label in each set where it is to be counted. -/
private abbrev FamilyLabels {α : Type*} {m : ℕ} (S : Fin m → Finset α) :=
  {p : Fin m × α // p.2 ∈ S p.1}

private theorem card_family_fiber {α : Type*} [Fintype α] {m : ℕ} (S : Fin m → Finset α)
    (i : Fin m) (A : α → Prop) :
    (Finset.univ.filter (fun p : FamilyLabels S => p.1.1 = i ∧ A p.1.2)).card =
      ((S i).filter A).card := by
  apply Finset.card_bij (fun p _ => p.1.2)
  · intro p hp
    obtain ⟨hi, hA⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨hi ▸ p.2, hA⟩
  · intro p hp p' hp' he
    apply Subtype.ext
    exact Prod.ext ((Finset.mem_filter.mp hp).2.1.trans (Finset.mem_filter.mp hp').2.1.symm) he
  · intro a ha
    obtain ⟨hS, hA⟩ := Finset.mem_filter.mp ha
    exact ⟨⟨(i, a), hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hA⟩, rfl⟩

/-- Simultaneously bisect any `m` finite label sets. They may be empty or overlap. -/
theorem exists_bisect_family (oracle : SandwichOracle.{u}) {α : Type u} [Fintype α]
    {d m : ℕ} (hd : 0 < d) (pts : α → Point d) (S : Fin m → Finset α) :
    ∃ f : Poly d, f ≠ 0 ∧ (f.totalDegree : ℝ) ≤ d * (m : ℝ) ^ (d : ℝ)⁻¹ ∧
      ∀ (i : Fin m) (b : Bool),
        2 * ((S i).filter fun a => StrictSide b (MvPolynomial.eval (pts a) f)).card ≤ (S i).card := by
  obtain ⟨f, hf, hD, hB⟩ := exists_bisect oracle hd (fun p : FamilyLabels S => pts p.1.2)
    (fun p => p.1.1)
  refine ⟨f, hf, hD, fun i b => ?_⟩
  have hbase := card_family_fiber S i (fun _ => True)
  simp only [and_true, Finset.filter_true] at hbase
  simpa only [card_family_fiber S i (fun a => StrictSide b (MvPolynomial.eval (pts a) f)), hbase]
    using hB i b

/- Iteration on strict sign cells -/

/-- Membership in an open sign condition (one strict inequality for every factor). -/
def InSignCell {d t : ℕ} (F : Fin t → Poly d) (s : Fin t → Bool) (x : Point d) : Prop :=
  ∀ j, StrictSide (s j) (MvPolynomial.eval x (F j))

/-- The finite set of labels whose locations realize a given strict sign condition. -/
def cellLabels {α : Type*} [Fintype α] {d t : ℕ} (pts : α → Point d) (F : Fin t → Poly d)
    (s : Fin t → Bool) : Finset α := Finset.univ.filter fun a => InSignCell F s (pts a)

@[simp] theorem mem_cellLabels {α : Type*} [Fintype α] {d t : ℕ} (pts : α → Point d)
    (F : Fin t → Poly d) (s : Fin t → Bool) (a : α) :
    a ∈ cellLabels pts F s ↔ InSignCell F s (pts a) := by simp [cellLabels]

theorem strictSide_iff {b : Bool} {z : ℝ} : StrictSide b z ↔ z ≠ 0 ∧ b = decide (0 < z) := by
  cases b <;> simp [StrictSide] <;> grind

/-- The sign cells partition exactly the complement of the product zero set. -/
theorem eval_prod_ne_zero_iff_existsUnique_sign {d t : ℕ} (F : Fin t → Poly d) (x : Point d) :
    MvPolynomial.eval x (∏ j, F j) ≠ 0 ↔ ∃! s : Fin t → Bool, InSignCell F s x := by
  simp only [map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
  constructor
  · intro h
    refine ⟨fun j => decide (0 < MvPolynomial.eval x (F j)), fun j => strictSide_iff.2 ⟨h j, rfl⟩, ?_⟩
    intro s hs
    exact funext fun j => (strictSide_iff.1 (hs j)).2
  · rintro ⟨s, hs, _⟩ j
    exact (strictSide_iff.1 (hs j)).1

theorem cellLabels_snoc {α : Type*} [Fintype α] {d t : ℕ} (pts : α → Point d)
    (F : Fin t → Poly d) (f : Poly d) (s : Fin (t + 1) → Bool) :
    cellLabels pts (Fin.snoc F f) s = (cellLabels pts F (Fin.init s)).filter
      (fun a => StrictSide (s (Fin.last t)) (MvPolynomial.eval (pts a) f)) := by
  ext a
  simp only [Finset.mem_filter, mem_cellLabels, InSignCell, Fin.forall_fin_succ',
    Fin.snoc_castSucc, Fin.snoc_last, Fin.init]

/-- At stage `j` bisect the actual `2^j` open cells, not an arbitrary assignment of their
boundary labels to colors. This gives both a degree budget per factor and an exact count. -/
theorem exists_sign_cuts (oracle : SandwichOracle.{u}) {α : Type u} [Fintype α]
    {d : ℕ} (hd : 0 < d) (pts : α → Point d) (t : ℕ) :
    ∃ F : Fin t → Poly d,
      (∀ j, F j ≠ 0 ∧ ((F j).totalDegree : ℝ) ≤ d * (2 : ℝ) ^ ((j.val : ℝ) / d)) ∧
      ∀ s : Fin t → Bool, 2 ^ t * (cellLabels pts F s).card ≤ Fintype.card α := by
  induction t with
  | zero =>
    refine ⟨Fin.elim0, fun j => j.elim0, fun s => ?_⟩
    simpa only [pow_zero, one_mul] using (cellLabels pts Fin.elim0 s).card_le_univ
  | succ t ih =>
    obtain ⟨F, hF, hc⟩ := ih
    let e : (Fin t → Bool) ≃ Fin (2 ^ t) := Fintype.equivFinOfCardEq (by simp)
    let S (i : Fin (2 ^ t)) := cellLabels pts F (e.symm i)
    obtain ⟨f, hf, hD, hbis⟩ := exists_bisect_family oracle hd pts S
    refine ⟨Fin.snoc F f, ?_, fun s => ?_⟩
    · rw [Fin.forall_fin_succ']
      constructor
      · intro j
        simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using hF j
      · simp only [Fin.snoc_last, Fin.val_last]
        refine ⟨hf, ?_⟩
        rw [div_eq_mul_inv, Real.rpow_natCast_mul (by norm_num)]
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hD
    · have hhalf : 2 * (cellLabels pts (Fin.snoc F f) s).card ≤
          (cellLabels pts F (Fin.init s)).card := by
        rw [cellLabels_snoc]
        simpa only [S, Equiv.symm_apply_apply] using hbis (e (Fin.init s)) (s (Fin.last t))
      simpa only [pow_succ, Nat.mul_assoc] using
        (Nat.mul_le_mul_left (2 ^ t) hhalf).trans (hc (Fin.init s))

/- Total degree of the product -/

/-- Sum the geometric sequence of stage degrees. For `a = 2^(1/d)`, `a^d - 1 = 1`,
so the sum up to `t` is `(a^t - 1)` times the sum up to `d`. The latter is at most `2d`. -/
theorem totalDegree_partition_product {d t : ℕ} (hd : 0 < d) (F : Fin t → Poly d)
    (hD : ∀ j, ((F j).totalDegree : ℝ) ≤ d * (2 : ℝ) ^ ((j.val : ℝ) / d)) :
    ((∏ j, F j).totalDegree : ℝ) ≤ 2 * (d : ℝ) ^ 2 * (2 : ℝ) ^ ((t : ℝ) / d) := by
  let a := (2 : ℝ) ^ (d : ℝ)⁻¹
  have ha : 1 ≤ a := (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2)
    (inv_pos.mpr (Nat.cast_pos.mpr hd))).le
  have had : a ^ d = 2 := Real.rpow_inv_natCast_pow (by norm_num) hd.ne'
  have he (i : ℕ) : (2 : ℝ) ^ ((i : ℝ) / d) = a ^ i := by
    rw [div_eq_mul_inv, mul_comm, Real.rpow_mul_natCast (by norm_num)]
  let S (n : ℕ) := ∑ i ∈ Finset.range n, a ^ i
  have htel (n : ℕ) : S n * (a - 1) = a ^ n - 1 := geom_sum_mul a n
  have hsd : S d ≤ (d : ℝ) * 2 := by
    calc S d ≤ ∑ _i ∈ Finset.range d, (2 : ℝ) := Finset.sum_le_sum fun i hi =>
          had ▸ pow_le_pow_right₀ ha (Finset.mem_range.mp hi).le
         _ = _ := by simp
  have hst : S t ≤ ((d : ℝ) * 2) * a ^ t := by
    calc S t = S t * (S d * (a - 1)) := by rw [htel, had]; ring
         _ = S d * (S t * (a - 1)) := by ring
         _ = S d * (a ^ t - 1) := by rw [htel]
         _ ≤ ((d : ℝ) * 2) * a ^ t :=
           mul_le_mul hsd (by linarith) (sub_nonneg.mpr (one_le_pow₀ ha)) (by positivity)
  calc ((∏ j, F j).totalDegree : ℝ) ≤ ∑ j, ((F j).totalDegree : ℝ) := by
          exact_mod_cast MvPolynomial.totalDegree_finsetProd Finset.univ F
       _ ≤ ∑ j : Fin t, (d : ℝ) * a ^ j.val :=
          Finset.sum_le_sum fun j _ => (he j.val) ▸ hD j
       _ = (d : ℝ) * S t := by rw [← Finset.mul_sum]; exact congrArg _ (Fin.sum_univ_eq_sum_range _ _)
       _ ≤ (d : ℝ) * (((d : ℝ) * 2) * a ^ t) := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg d)
       _ = _ := by rw [he]; ring

/-- Finite polynomial partition into strict sign conditions, for every dimension `d ≥ 1`
and every number of stages `t`. Integer division rounds the cell size bound down. -/
theorem exists_sign_partition (oracle : SandwichOracle.{u}) {α : Type u} [Fintype α]
    {d : ℕ} (hd : 0 < d) (pts : α → Point d) (t : ℕ) :
    ∃ F : Fin t → Poly d, (∏ j, F j) ≠ 0 ∧
      ((∏ j, F j).totalDegree : ℝ) ≤ 2 * (d : ℝ) ^ 2 * (2 : ℝ) ^ ((t : ℝ) / d) ∧
      ∀ s : Fin t → Bool, (cellLabels pts F s).card ≤ Fintype.card α / 2 ^ t := by
  obtain ⟨F, hF, hc⟩ := exists_sign_cuts oracle hd pts t
  refine ⟨F, Finset.prod_ne_zero_iff.mpr (fun j _ => (hF j).1),
    totalDegree_partition_product hd F (fun j => (hF j).2), fun s => ?_⟩
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  simpa only [mul_comm] using hc s

/-- Finset version for labels in an arbitrary ambient type. For a finite point set,
use `pts := id`; no finite ambient space or injectivity hypothesis is needed. -/
theorem exists_sign_partition_finset (oracle : SandwichOracle.{u}) {α : Type u} {d : ℕ}
    (hd : 0 < d) (pts : α → Point d) (P : Finset α) (t : ℕ) :
    ∃ F : Fin t → Poly d, (∏ j, F j) ≠ 0 ∧
      ((∏ j, F j).totalDegree : ℝ) ≤ 2 * (d : ℝ) ^ 2 * (2 : ℝ) ^ ((t : ℝ) / d) ∧
      ∀ s : Fin t → Bool, (P.filter fun a => InSignCell F s (pts a)).card ≤ P.card / 2 ^ t := by
  obtain ⟨F, hF, hD, hc⟩ := exists_sign_partition oracle hd (fun a : P => pts a.val) t
  refine ⟨F, hF, hD, fun s => ?_⟩
  simpa only [cellLabels, Finset.univ_eq_attach, Finset.filter_attach (fun a => InSignCell F s (pts a)),
    Finset.card_map, Finset.card_attach, Fintype.card_coe] using hc s

/-- At `d*k` stages the partition has the entirely integral degree bound `2*d²*2^k`. -/
theorem exists_sign_partition_blocks (oracle : SandwichOracle.{u}) {α : Type u} [Fintype α]
    {d : ℕ} (hd : 0 < d) (pts : α → Point d) (k : ℕ) :
    ∃ F : Fin (d * k) → Poly d, (∏ j, F j) ≠ 0 ∧
      (∏ j, F j).totalDegree ≤ 2 * d ^ 2 * 2 ^ k ∧
      ∀ s : Fin (d * k) → Bool, (cellLabels pts F s).card ≤ Fintype.card α / 2 ^ (d * k) := by
  obtain ⟨F, hF, hD, hc⟩ := exists_sign_partition oracle hd pts (d * k)
  refine ⟨F, hF, ?_, hc⟩
  have he : ((d * k : ℕ) : ℝ) / d = (k : ℝ) := by
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hd.ne']
  rw [he, Real.rpow_natCast] at hD
  exact_mod_cast hD

end

end HamCut.Partition
