import Submission.Erdos30Upper
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Two-row obstruction for unwrapped modular products

The theorem below is a one-period fragment of the product obstruction.  It
allows ordinary integer Sidon sets, for which reducing modulo the period need
not preserve Sidonicity.  It does not assert the Erdős 30 conjecture.
-/

namespace Erdos30ProductBarrier

/-- A nonnegative difference shorter than the modulus is determined by its
    residue. -/
lemma nat_sub_eq_of_zmod {v a b c d : ℕ} (ha : a < v) (hc : c < v)
    (hab : b ≤ a) (hcd : d ≤ c)
    (h : (a : ZMod v) - (b : ZMod v) = (c : ZMod v) - (d : ZMod v)) :
    a - b = c - d := by
  have hcast : ((a - b : ℕ) : ZMod v) = ((c - d : ℕ) : ZMod v) := by
    rw [Nat.cast_sub hab, Nat.cast_sub hcd]
    exact h
  have hval := congrArg ZMod.val hcast
  have h1 : a - b < v := by omega
  have h2 : c - d < v := by omega
  simpa only [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] using hval

/-- In one period, two rows of an additively separated cyclic encoding have at
    most two common retained columns.  The two possibilities arise from the
    two signs of an ordinary integer difference. -/
theorem common_columns_le_two {κ : Type*} [DecidableEq κ] {v : ℕ}
    (A : Finset ℕ) (hs : IsSidon (A : Set ℕ)) (T : Finset κ)
    (f g : κ → ℕ)
    (hf : ∀ j ∈ T, f j ∈ A ∧ f j < v)
    (hg : ∀ j ∈ T, g j ∈ A ∧ g j < v)
    (hne : ∀ j ∈ T, f j ≠ g j)
    (hinj : Set.InjOn f (T : Set κ))
    (hrect : ∀ j ∈ T, ∀ k ∈ T,
      (f j : ZMod v) - (g j : ZMod v) = (f k : ZMod v) - (g k : ZMod v)) :
    T.card ≤ 2 := by
  classical
  let Tlo := T.filter (fun j => f j < g j)
  let Thi := T.filter (fun j => ¬ f j < g j)
  have hlo : Tlo.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro j k hj hk
    have hjT : j ∈ T := (Finset.mem_filter.mp hj).1
    have hkT : k ∈ T := (Finset.mem_filter.mp hk).1
    have hjlt : f j < g j := (Finset.mem_filter.mp hj).2
    have hklt : f k < g k := (Finset.mem_filter.mp hk).2
    have hm := hrect j hjT k hkT
    have hmrev : (g j : ZMod v) - (f j : ZMod v) =
        (g k : ZMod v) - (f k : ZMod v) := by
      have hh := congrArg Neg.neg hm
      simpa only [neg_sub] using hh
    have hd := nat_sub_eq_of_zmod (hg j hjT).2 (hg k hkT).2
      (le_of_lt hjlt) (le_of_lt hklt) hmrev
    have heq : g j + f k = g k + f j := by omega
    have he := Erdos30Upper.sidon_difference_unique hs (hg j hjT).1 (hf j hjT).1
      (hg k hkT).1 (hf k hkT).1 (by omega) heq
    exact hinj hjT hkT he.2
  have hhi : Thi.card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro j k hj hk
    have hjT : j ∈ T := (Finset.mem_filter.mp hj).1
    have hkT : k ∈ T := (Finset.mem_filter.mp hk).1
    have hjle : g j ≤ f j := Nat.le_of_not_gt (Finset.mem_filter.mp hj).2
    have hkle : g k ≤ f k := Nat.le_of_not_gt (Finset.mem_filter.mp hk).2
    have hd := nat_sub_eq_of_zmod (hf j hjT).2 (hf k hkT).2 hjle hkle
      (hrect j hjT k hkT)
    have heq : f j + g k = f k + g j := by omega
    have he := Erdos30Upper.sidon_difference_unique hs (hf j hjT).1 (hg j hjT).1
      (hf k hkT).1 (hg k hkT).1 (hne j hjT) heq
    exact hinj hjT hkT he.1
  have hsplit : Tlo.card + Thi.card = T.card := by
    simpa only [Tlo, Thi] using
      (Finset.card_filter_add_card_filter_not (s := T) (fun j => f j < g j))
  omega

/-- For a two-row product, at most two columns can occur in both rows.
    In particular, even arbitrary correlated deletion cannot retain almost
    all of a `2 × s` product as `s → ∞`. -/
theorem two_rows_card_le {κ : Type*} [DecidableEq κ] {v : ℕ}
    (A : Finset ℕ) (hs : IsSidon (A : Set ℕ)) (S T₁ T₂ : Finset κ)
    (hS₁ : T₁ ⊆ S) (hS₂ : T₂ ⊆ S)
    (f g : κ → ℕ)
    (hf : ∀ j ∈ T₁, f j ∈ A ∧ f j < v)
    (hg : ∀ j ∈ T₂, g j ∈ A ∧ g j < v)
    (hne : ∀ j ∈ T₁ ∩ T₂, f j ≠ g j)
    (hinj : Set.InjOn f (T₁ : Set κ))
    (hrect : ∀ j ∈ T₁ ∩ T₂, ∀ k ∈ T₁ ∩ T₂,
      (f j : ZMod v) - (g j : ZMod v) = (f k : ZMod v) - (g k : ZMod v)) :
    T₁.card + T₂.card ≤ S.card + 2 := by
  have hcommon : (T₁ ∩ T₂).card ≤ 2 := by
    apply common_columns_le_two A hs (T₁ ∩ T₂) f g
    · intro j hj
      exact hf j (Finset.mem_inter.mp hj).1
    · intro j hj
      exact hg j (Finset.mem_inter.mp hj).2
    · exact hne
    · intro j hj k hk h
      exact hinj (Finset.mem_inter.mp hj).1 (Finset.mem_inter.mp hk).1 h
    · exact hrect
  have hunion : (T₁ ∪ T₂).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset hS₁ hS₂)
  have hsplit := Finset.card_union_add_card_inter T₁ T₂
  omega

/-- The Cauchy--Schwarz step in the general multi-row codegree bound. -/
theorem degree_square_bound {κ : Type*} (S : Finset κ) (degree : κ → ℕ)
    (r D : ℕ) (hpairs : (∑ j ∈ S, degree j * (degree j - 1)) ≤ D * r * (r - 1)) :
    (∑ j ∈ S, degree j) ^ 2 ≤ S.card * ((∑ j ∈ S, degree j) + D * r * (r - 1)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) S degree (fun _ => 1)
  have hcs' : (∑ j ∈ S, degree j) ^ 2 ≤ S.card * ∑ j ∈ S, (degree j) ^ 2 := by
    simpa [mul_comm] using hcs
  have hsquare : (∑ j ∈ S, (degree j) ^ 2) =
      (∑ j ∈ S, degree j) + ∑ j ∈ S, degree j * (degree j - 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    cases degree j with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one]; ring
  rw [hsquare] at hcs'
  exact hcs'.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hpairs _))

/-- The retained row indices at one column. -/
noncomputable def columnRows {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (R : Finset ι) (rows : ι → Finset κ) (j : κ) : Finset ι :=
  R.filter (fun i => j ∈ rows i)

lemma columnRows_offDiag {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (R : Finset ι) (rows : ι → Finset κ) (j : κ) :
    (columnRows R rows j).offDiag = R.offDiag.filter
      (fun p => j ∈ rows p.1 ∧ j ∈ rows p.2) := by
  ext ⟨i, k⟩
  simp only [columnRows, Finset.mem_offDiag, Finset.mem_filter]
  tauto

/-- Double-count ordered row pairs sharing a retained column. -/
theorem codegree_pair_count {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (R : Finset ι) (S : Finset κ) (rows : ι → Finset κ)
    (hsub : ∀ i ∈ R, rows i ⊆ S) (D : ℕ)
    (hcodegree : ∀ i ∈ R, ∀ k ∈ R, i ≠ k → (rows i ∩ rows k).card ≤ D) :
    (∑ j ∈ S, (columnRows R rows j).card * ((columnRows R rows j).card - 1)) ≤
      D * R.card * (R.card - 1) := by
  classical
  have hpoint (j : κ) :
      (columnRows R rows j).card * ((columnRows R rows j).card - 1) =
      ∑ p ∈ R.offDiag, if j ∈ rows p.1 ∧ j ∈ rows p.2 then 1 else 0 := by
    rw [Nat.mul_sub, Nat.mul_one, ← Finset.offDiag_card, columnRows_offDiag]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsection (p : ι × ι) (hp : p ∈ R.offDiag) :
      (∑ j ∈ S, if j ∈ rows p.1 ∧ j ∈ rows p.2 then 1 else 0) =
        (rows p.1 ∩ rows p.2).card := by
    have hp1 : p.1 ∈ R := (Finset.mem_offDiag.mp hp).1
    have hi : S.filter (fun j => j ∈ rows p.1 ∧ j ∈ rows p.2) = rows p.1 ∩ rows p.2 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨hsub p.1 hp1 h.1, h⟩
    rw [← Finset.sum_filter, hi]
    simp
  calc
    (∑ j ∈ S, (columnRows R rows j).card * ((columnRows R rows j).card - 1)) =
        ∑ j ∈ S, ∑ p ∈ R.offDiag,
          if j ∈ rows p.1 ∧ j ∈ rows p.2 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hpoint j
    _ = ∑ p ∈ R.offDiag, ∑ j ∈ S,
          if j ∈ rows p.1 ∧ j ∈ rows p.2 then 1 else 0 := Finset.sum_comm
    _ = ∑ p ∈ R.offDiag, (rows p.1 ∩ rows p.2).card := by
      apply Finset.sum_congr rfl
      intro p hp
      exact hsection p hp
    _ ≤ ∑ _p ∈ R.offDiag, D := by
      apply Finset.sum_le_sum
      intro p hp
      rcases Finset.mem_offDiag.mp hp with ⟨hi, hk, hne⟩
      exact hcodegree p.1 hi p.2 hk hne
    _ = D * R.card * (R.card - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card]
      have heq : R.card * R.card - R.card = R.card * (R.card - 1) := by
        rw [Nat.mul_sub, Nat.mul_one]
      simp only [heq, Nat.cast_id]
      ring

/-- Count retained positions by columns rather than rows. -/
lemma column_degree_sum {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (R : Finset ι) (S : Finset κ) (rows : ι → Finset κ)
    (hsub : ∀ i ∈ R, rows i ⊆ S) :
    (∑ j ∈ S, (columnRows R rows j).card) = ∑ i ∈ R, (rows i).card := by
  classical
  have hpoint (j : κ) : (columnRows R rows j).card =
      ∑ i ∈ R, if j ∈ rows i then 1 else 0 := by
    simp only [columnRows, Finset.card_eq_sum_ones, Finset.sum_filter]
  have hsection (i : ι) (hi : i ∈ R) :
      (∑ j ∈ S, if j ∈ rows i then 1 else 0) = (rows i).card := by
    have hfilter : S.filter (fun j => j ∈ rows i) = rows i := by
      ext j
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hsub i hi h, h⟩⟩
    rw [← Finset.sum_filter, hfilter]
    simp
  calc
    (∑ j ∈ S, (columnRows R rows j).card) =
        ∑ j ∈ S, ∑ i ∈ R, if j ∈ rows i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hpoint j
    _ = ∑ i ∈ R, ∑ j ∈ S, if j ∈ rows i then 1 else 0 := Finset.sum_comm
    _ = ∑ i ∈ R, (rows i).card := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hsection i hi

/-- General finite codegree inequality, with all double-counting and
    Cauchy--Schwarz steps checked. -/
theorem codegree_square_bound {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (R : Finset ι) (S : Finset κ) (rows : ι → Finset κ)
    (hsub : ∀ i ∈ R, rows i ⊆ S) (D : ℕ)
    (hcodegree : ∀ i ∈ R, ∀ k ∈ R, i ≠ k → (rows i ∩ rows k).card ≤ D) :
    (∑ i ∈ R, (rows i).card) ^ 2 ≤
      S.card * ((∑ i ∈ R, (rows i).card) + D * R.card * (R.card - 1)) := by
  have hpairs := codegree_pair_count R S rows hsub D hcodegree
  have hb := degree_square_bound S (fun j => (columnRows R rows j).card) R.card D hpairs
  rw [column_degree_sum R S rows hsub] at hb
  exact hb

/-- A one-period ordinary Sidon selection from any additively separated
    modular product has the stated quadratic cardinality bound. -/
theorem modular_product_sidon_bound {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {v : ℕ} (A : Finset ℕ) (hs : IsSidon (A : Set ℕ))
    (R : Finset ι) (S : Finset κ) (rows : ι → Finset κ)
    (hsub : ∀ i ∈ R, rows i ⊆ S) (f : ι → κ → ℕ)
    (hf : ∀ i ∈ R, ∀ j ∈ rows i, f i j ∈ A ∧ f i j < v)
    (hinj : ∀ i ∈ R, ∀ j ∈ rows i, ∀ k ∈ R, ∀ l ∈ rows k,
      f i j = f k l → i = k ∧ j = l)
    (hrect : ∀ i ∈ R, ∀ k ∈ R, ∀ j ∈ rows i ∩ rows k, ∀ l ∈ rows i ∩ rows k,
      (f i j : ZMod v) - (f k j : ZMod v) =
      (f i l : ZMod v) - (f k l : ZMod v)) :
    (∑ i ∈ R, (rows i).card) ^ 2 ≤
      S.card * ((∑ i ∈ R, (rows i).card) + 2 * R.card * (R.card - 1)) := by
  apply codegree_square_bound R S rows hsub 2
  intro i hi k hk hik
  apply common_columns_le_two A hs (rows i ∩ rows k) (f i) (f k)
  · intro j hj
    exact hf i hi j (Finset.mem_inter.mp hj).1
  · intro j hj
    exact hf k hk j (Finset.mem_inter.mp hj).2
  · intro j hj heq
    have he := hinj i hi j (Finset.mem_inter.mp hj).1 k hk j
      (Finset.mem_inter.mp hj).2 heq
    exact hik he.1
  · intro j hj l hl heq
    exact (hinj i hi j (Finset.mem_inter.mp hj).1 i hi l
      (Finset.mem_inter.mp hl).1 heq).2
  · exact hrect i hi k hk

/-- A full 2-by-2 CRT rectangle can be Sidon after an ordinary cut: the
    two cyclic collisions have different integer lifts. -/
def sharpExample : Finset ℕ := {0, 2, 5, 12}

theorem sharpExample_sidon : IsSidon (sharpExample : Set ℕ) := by
  decide

theorem sharpExample_rows :
    ({(0 : ℕ), 12} ∪ {5, 2} : Finset ℕ) = sharpExample := by decide

/-- The corresponding cyclic rectangle equation is not an integer sum
    equality: `0 + 2` differs from `5 + 12` by 15. -/
theorem sharpExample_cyclic_rectangle :
    (0 : ZMod 15) + 2 = 5 + 12 ∧ (0 : ℕ) + 2 ≠ 5 + 12 := by decide

#print axioms common_columns_le_two
#print axioms two_rows_card_le
#print axioms degree_square_bound
#print axioms codegree_pair_count
#print axioms codegree_square_bound
#print axioms modular_product_sidon_bound
#print axioms sharpExample_sidon

end Erdos30ProductBarrier
