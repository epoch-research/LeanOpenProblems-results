import Submission.UltrametricEnergy

/-!
# A cubic bound for compatible signed ultrametric similarities

The kernels `ultrametricK` and `ultrametricF` use the same local similarities and
Boolean signs. Strict positivity of `ultrametricF` on distinct pairs, together
with the factor-two three-point inequality for `ultrametricK`, implies
`A.card ≤ 8 * (S.card + 1)^3`.

All hypotheses are localized to the finite vertex set `A` and label set `S`.
In particular, there are no assumptions on diagonal similarities or on vertices
and labels outside these sets. The proof uses `ultrametric_energy_le`, a diameter
pair, and a cover by at most `2 * S.card` constant-sign deep balls.
-/

open scoped BigOperators

namespace Erdos126

variable {X J : Type*}

/-- The sum of the local similarities on pairs with opposite Boolean signs. -/
def ultrametricK (S : Finset J) (h : J → X → X → ℝ) (ε : J → X → Bool)
    (i j : X) : ℝ :=
  ∑ p ∈ S, if ε p i ≠ ε p j then h p i j else 0

/-- The compatible signed sum: opposite signs contribute `h`, equal signs `-h`.
Only its values on distinct pairs are used in the cardinality theorem. -/
def ultrametricF (S : Finset J) (h : J → X → X → ℝ) (ε : J → X → Bool)
    (i j : X) : ℝ :=
  ∑ p ∈ S, if ε p i ≠ ε p j then h p i j else -h p i j

private lemma ultrametricK_symm (S : Finset J) (h : J → X → X → ℝ)
    (ε : J → X → Bool) {i j : X} (hsymm : ∀ p ∈ S, h p i j = h p j i) :
    ultrametricK S h ε i j = ultrametricK S h ε j i := by
  apply Finset.sum_congr rfl
  intro p hp
  simp only [hsymm p hp, ne_comm]

/-- Positivity bounds even the same-sign local depths by the positive kernel. -/
private lemma ultrametricK_pos_and_depth_le (S : Finset J)
    (h : J → X → X → ℝ) (ε : J → X → Bool) (i j : X)
    (hnonneg : ∀ p ∈ S, 0 ≤ h p i j) (hpositive : 0 < ultrametricF S h ε i j) :
    0 < ultrametricK S h ε i j ∧ ∀ p ∈ S, h p i j ≤ ultrametricK S h ε i j := by
  classical
  let D : ℝ := ∑ p ∈ S, if ε p i ≠ ε p j then 0 else h p i j
  have hDnonneg : 0 ≤ D := by
    apply Finset.sum_nonneg
    intro p hp
    split_ifs
    · exact le_rfl
    · exact hnonneg p hp
  have hidentity : ultrametricF S h ε i j = ultrametricK S h ε i j - D := by
    dsimp [ultrametricF, ultrametricK, D]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    split_ifs <;> ring
  have hDK : D < ultrametricK S h ε i j := by linarith
  refine ⟨lt_of_le_of_lt hDnonneg hDK, ?_⟩
  intro p hp
  by_cases heps : ε p i ≠ ε p j
  · have hsingle := Finset.single_le_sum
        (s := S) (f := fun q => if ε q i ≠ ε q j then h q i j else 0)
        (fun q hq => by split_ifs; exact hnonneg q hq; exact le_rfl) hp
    simpa only [ultrametricK, if_pos heps] using hsingle
  · have hsingle := Finset.single_le_sum
        (s := S) (f := fun q => if ε q i ≠ ε q j then 0 else h q i j)
        (fun q hq => by split_ifs; exact le_rfl; exact hnonneg q hq) hp
    have hpD : h p i j ≤ D := by simpa only [if_neg heps] using hsingle
    exact hpD.trans hDK.le

private lemma bool_eq_of_ne_same {a b c : Bool} (hab : a ≠ b) (hac : a ≠ c) :
    b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

variable [DecidableEq X] [DecidableEq J]

/-- The energy budget bounds a constant-sign set deep at the shifted diameter scale. -/
private lemma pure_set_card_le (U : Finset X) (S : Finset J)
    (h : J → X → X → ℝ) (ε : J → X → Bool) (Δ : ℝ) (hΔ : 0 < Δ)
    (hpositive : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 0 ≤ ultrametricF S h ε i j)
    (henergy : ∀ q ∈ S,
      (∑ i ∈ U, ∑ j ∈ U.erase i, if ε q i ≠ ε q j then h q i j else -h q i j) ≤
        (U.card : ℝ) * Δ)
    {p : J} (hp : p ∈ S)
    (hsign : ∀ i ∈ U, ∀ j ∈ U, ε p i = ε p j)
    (hdeep : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      Δ / (4 * ((S.card : ℝ) + 1)) ≤ h p i j) :
    U.card ≤ 4 * (S.card + 1) ^ 2 := by
  classical
  by_cases hkzero : U.card = 0
  · simp [hkzero]
  have hkpos : 0 < (U.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hkzero
  have hkone : 1 ≤ U.card := Nat.one_le_iff_ne_zero.mpr hkzero
  let t : ℝ := Δ / (4 * ((S.card : ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have htΔ : t * (4 * ((S.card : ℝ) + 1)) = Δ := by
    exact div_mul_cancel₀ _ (by positivity)
  let E : J → ℝ := fun q =>
    ∑ i ∈ U, ∑ j ∈ U.erase i, if ε q i ≠ ε q j then h q i j else -h q i j
  have htotal : (∑ q ∈ S, E q) =
      ∑ i ∈ U, ∑ j ∈ U.erase i, ultrametricF S h ε i j := by
    dsimp [E, ultrametricF]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_comm
  have htotal_nonneg : 0 ≤ ∑ q ∈ S, E q := by
    rw [htotal]
    apply Finset.sum_nonneg
    intro i hi
    apply Finset.sum_nonneg
    intro j hj
    exact hpositive i hi j (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1.symm
  have hothers : (∑ q ∈ S.erase p, E q) ≤ (S.card : ℝ) * (U.card : ℝ) * Δ := by
    calc
      (∑ q ∈ S.erase p, E q) ≤ ∑ _q ∈ S.erase p, (U.card : ℝ) * Δ := by
        apply Finset.sum_le_sum
        intro q hq
        exact henergy q (Finset.mem_of_mem_erase hq)
      _ ≤ ∑ _q ∈ S, (U.card : ℝ) * Δ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p S)
        intro q hq hqp
        positivity
      _ = (S.card : ℝ) * (U.card : ℝ) * Δ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  have hdistinguished : E p ≤ -((U.card : ℝ) * ((U.card : ℝ) - 1) * t) := by
    calc
      E p ≤ ∑ i ∈ U, ∑ _j ∈ U.erase i, -t := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        have hjU := Finset.mem_of_mem_erase hj
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp only [hsign i hi j hjU, ne_self_iff_false, if_false]
        exact neg_le_neg (hdeep i hi j hjU hij)
      _ = ∑ _i ∈ U, ((U.card : ℝ) - 1) * -t := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
          Nat.cast_sub hkone, Nat.cast_one]
      _ = -((U.card : ℝ) * ((U.card : ℝ) - 1) * t) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  have herase := Finset.sum_erase_add S E hp
  have hraw : (U.card : ℝ) * (((U.card : ℝ) - 1) * t) ≤
      (U.card : ℝ) * ((S.card : ℝ) * Δ) := by
    nlinarith [hothers, hdistinguished, htotal_nonneg, herase]
  have hcancel : ((U.card : ℝ) - 1) * t ≤ (S.card : ℝ) * Δ :=
    (mul_le_mul_iff_right₀ hkpos).mp hraw
  have hbound : (U.card : ℝ) - 1 ≤ 4 * (S.card : ℝ) * ((S.card : ℝ) + 1) := by
    apply (mul_le_mul_iff_left₀ ht).mp
    calc
      ((U.card : ℝ) - 1) * t ≤ (S.card : ℝ) * Δ := hcancel
      _ = (4 * (S.card : ℝ) * ((S.card : ℝ) + 1)) * t := by rw [← htΔ]; ring
  have hfinal : (U.card : ℝ) ≤ 4 * ((S.card : ℝ) + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card]
  exact_mod_cast hfinal

/-- A universal cubic bound for compatible signed ultrametric similarities.

The similarities are symmetric on `A`, nonnegative off the diagonal, and satisfy
the reverse ultrametric inequality on pairwise distinct triples. The signed sum
is strictly positive on distinct pairs, and its compatible positive kernel
satisfies the factor-two three-point inequality. No hypotheses are required on
any diagonal value, or outside `A` and `S`. Empty and singleton sets are included.
-/
theorem ultrametric_card_le (A : Finset X) (S : Finset J)
    (h : J → X → X → ℝ) (ε : J → X → Bool)
    (hsymm : ∀ p ∈ S, ∀ i ∈ A, ∀ j ∈ A, h p i j = h p j i)
    (hnonneg : ∀ p ∈ S, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 ≤ h p i j)
    (hultra : ∀ p ∈ S, ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A,
      i ≠ j → i ≠ k → j ≠ k → min (h p i k) (h p k j) ≤ h p i j)
    (hpositive : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 0 < ultrametricF S h ε i j)
    (hthree : ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i ≠ j → i ≠ k → j ≠ k →
      ultrametricK S h ε i j ≤
        2 * (ultrametricK S h ε i k + ultrametricK S h ε j k)) :
    A.card ≤ 8 * (S.card + 1) ^ 3 := by
  classical
  by_cases hsmall : A.card ≤ 1
  · have : 0 < 8 * (S.card + 1) ^ 3 := by positivity
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hsmall)
  -- A positive diameter exists on the nonempty set of ordered distinct pairs.
  let P := (A ×ˢ A).filter (fun v : X × X => v.1 ≠ v.2)
  have hP : P.Nonempty := ⟨(i, j), by simp [P, hi, hj, hij]⟩
  obtain ⟨⟨a, b⟩, habP, hmax⟩ :=
    P.exists_max_image (fun v => ultrametricK S h ε v.1 v.2) hP
  obtain ⟨⟨ha, hb⟩, hab⟩ : (a ∈ A ∧ b ∈ A) ∧ a ≠ b := by
    simpa only [P, Finset.mem_filter, Finset.mem_product] using habP
  let Δ := ultrametricK S h ε a b
  have hΔ : 0 < Δ := (ultrametricK_pos_and_depth_le S h ε a b
    (fun p hp => hnonneg p hp a ha b hb hab) (hpositive a ha b hb hab)).1
  have hKbound : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ultrametricK S h ε i j ≤ Δ := by
    intro i hi j hj hij
    exact hmax (i, j) (by simp [P, hi, hj, hij])
  have hdepth : ∀ p ∈ S, ∀ i ∈ A, ∀ j ∈ A, i ≠ j → h p i j ≤ Δ := by
    intro p hp i hi j hj hij
    exact ((ultrametricK_pos_and_depth_le S h ε i j
      (fun q hq => hnonneg q hq i hi j hj hij) (hpositive i hi j hj hij)).2 p hp).trans
        (hKbound i hi j hj hij)
  have henergy : ∀ U : Finset X, U ⊆ A → ∀ p ∈ S,
      (∑ i ∈ U, ∑ j ∈ U.erase i, if ε p i ≠ ε p j then h p i j else -h p i j) ≤
        (U.card : ℝ) * Δ := by
    intro U hU p hp
    exact ultrametric_energy_le U (h p) (ε p) Δ hΔ.le
      (fun i hi j hj => hsymm p hp i (hU hi) j (hU hj))
      (fun i hi j hj hij => hnonneg p hp i (hU hi) j (hU hj) hij)
      (fun i hi j hj hij => hdepth p hp i (hU hi) j (hU hj) hij)
      (fun i hi j hj k hk hij hik hjk =>
        hultra p hp i (hU hi) j (hU hj) k (hU hk) hij hik hjk)
  let t : ℝ := Δ / (4 * ((S.card : ℝ) + 1))
  have ht : 0 < t := by dsimp [t]; positivity
  have htΔ : t * (4 * ((S.card : ℝ) + 1)) = Δ := by
    exact div_mul_cancel₀ _ (by positivity)
  -- Each opposite-sign ball has one sign and is deep on every distinct pair.
  let B : X → J → Finset X := fun z p =>
    A.filter (fun x => x ≠ z ∧ ε p z ≠ ε p x ∧ t ≤ h p z x)
  have hBsub : ∀ z p, B z p ⊆ A := fun z p => Finset.filter_subset _ _
  have hBcard : ∀ z ∈ A, ∀ p ∈ S, (B z p).card ≤ 4 * (S.card + 1) ^ 2 := by
    intro z hz p hp
    apply pure_set_card_le (B z p) S h ε Δ hΔ
      (fun i hi j hj hij => (hpositive i (hBsub z p hi) j (hBsub z p hj) hij).le)
      (henergy (B z p) (hBsub z p)) hp
    · intro x hx y hy
      exact bool_eq_of_ne_same (Finset.mem_filter.mp hx).2.2.1
        (Finset.mem_filter.mp hy).2.2.1
    · intro x hx y hy hxy
      obtain ⟨hxA, hxz, hxε, hxt⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA, hyz, hyε, hyt⟩ := Finset.mem_filter.mp hy
      have hxzdeep : t ≤ h p x z := by rw [hsymm p hp x hxA z hz]; exact hxt
      exact (le_min hxzdeep hyt).trans (hultra p hp x hxA y hyA z hz hxy hxz hyz)
  -- An anchor entry of size at least Δ/4 supplies a ball containing the vertex.
  have hfind : ∀ z ∈ A, ∀ x ∈ A, z ≠ x → Δ / 4 ≤ ultrametricK S h ε z x →
      ∃ p ∈ S, x ∈ B z p := by
    intro z hz x hx hzx hlarge
    have hex : ∃ p ∈ S, t ≤ (if ε p z ≠ ε p x then h p z x else 0) := by
      by_contra! hsmall
      have hsum : ultrametricK S h ε z x ≤ (S.card : ℝ) * t := by
        calc
          ultrametricK S h ε z x ≤ ∑ _p ∈ S, t :=
            Finset.sum_le_sum (fun p hp => (hsmall p hp).le)
          _ = (S.card : ℝ) * t := by simp only [Finset.sum_const, nsmul_eq_mul]
      have hgap : (S.card : ℝ) * t < Δ / 4 := by nlinarith [htΔ, ht]
      linarith
    obtain ⟨p, hp, hpt⟩ := hex
    have heps : ε p z ≠ ε p x := by
      by_contra heq
      simp only [heq, ne_self_iff_false, if_false] at hpt
      linarith
    refine ⟨p, hp, Finset.mem_filter.mpr ⟨hx, hzx.symm, heps, ?_⟩⟩
    simpa only [if_pos heps] using hpt
  let C : X → Finset X := fun z => S.biUnion (B z)
  have hCcard : ∀ z ∈ A, (C z).card ≤ S.card * (4 * (S.card + 1) ^ 2) := by
    intro z hz
    exact Finset.card_biUnion_le_card_mul S (B z) _ (hBcard z hz)
  have hCmem : ∀ z ∈ A, ∀ x ∈ A, z ≠ x → Δ / 4 ≤ ultrametricK S h ε z x →
      x ∈ C z := by
    intro z hz x hx hzx hlarge
    exact Finset.mem_biUnion.mpr (hfind z hz x hx hzx hlarge)
  -- The anchors cover one another; elsewhere the three-point inequality applies.
  have hcover : A ⊆ C a ∪ C b := by
    intro x hx
    by_cases hxa : x = a
    · subst x
      apply Finset.mem_union.mpr
      right
      apply hCmem b hb a ha hab.symm
      rw [ultrametricK_symm S h ε (fun p hp => hsymm p hp b hb a ha)]
      change Δ / 4 ≤ Δ
      linarith
    by_cases hxb : x = b
    · subst x
      apply Finset.mem_union.mpr
      left
      apply hCmem a ha b hb hab
      change Δ / 4 ≤ Δ
      linarith
    have hthree' := hthree a ha b hb x hx hab (Ne.symm hxa) (Ne.symm hxb)
    change Δ ≤ 2 * (ultrametricK S h ε a x + ultrametricK S h ε b x) at hthree'
    by_cases hax : Δ / 4 ≤ ultrametricK S h ε a x
    · exact Finset.mem_union.mpr (Or.inl (hCmem a ha x hx (Ne.symm hxa) hax))
    · exact Finset.mem_union.mpr (Or.inr (hCmem b hb x hx (Ne.symm hxb) (by linarith)))
  calc
    A.card ≤ (C a ∪ C b).card := Finset.card_le_card hcover
    _ ≤ (C a).card + (C b).card := Finset.card_union_le _ _
    _ ≤ S.card * (4 * (S.card + 1) ^ 2) + S.card * (4 * (S.card + 1) ^ 2) :=
      Nat.add_le_add (hCcard a ha) (hCcard b hb)
    _ = 8 * S.card * (S.card + 1) ^ 2 := by ring
    _ ≤ 8 * (S.card + 1) * (S.card + 1) ^ 2 := by gcongr; omega
    _ = 8 * (S.card + 1) ^ 3 := by ring

end Erdos126
