import Mathlib

/-!
# Expanding a digit weight into binary weights

A row with no nonzero relation with coefficients in `(-2^l,2^l)` is a proper
row for `l` binary digits per position. Reversing individual signs does not
change the existence of such a relation, so all the expanded weights may be
positive naturals.
-/

namespace Guarded

open Finset

private def word {l : ℕ} (f : Fin l → Bool) : ℕ :=
  ∑ j, if f j then 2^j.val else 0

private lemma word_zero (f : Fin 0 → Bool) : word f = 0 := by simp [word]

private lemma word_succ {l : ℕ} (f : Fin (l+1) → Bool) :
    word f = (if f 0 then 1 else 0) + 2 * word (fun j => f j.succ) := by
  simp only [word, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp [Nat.mul_comm]

private lemma word_lt {l : ℕ} (f : Fin l → Bool) : word f < 2^l := by
  induction l with
  | zero => simp [word]
  | succ l ih =>
    rw [word_succ, pow_succ]
    have := ih (fun j => f j.succ)
    split_ifs <;> omega

private lemma word_inj {l : ℕ} : Function.Injective (word (l := l)) := by
  induction l with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ l ih =>
    intro f g h
    rw [word_succ, word_succ] at h
    have h₀ : f 0 = g 0 := by
      cases hf : f 0 <;> cases hg : g 0 <;> simp_all <;> omega
    have ht : (fun j : Fin l => f j.succ) = fun j => g j.succ := by
      apply ih
      rw [h₀] at h
      omega
    funext j
    exact Fin.cases h₀ (congrFun ht) j

private def flag {n l : ℕ} (S : Finset (Fin n × Fin l)) (i : Fin n) (j : Fin l) : Bool :=
  decide ((i,j) ∈ S)

private def digitWeight {n l : ℕ} (a : Fin n → ℤ) (u : Fin n × Fin l) : ℕ :=
  (a u.1).natAbs * 2^u.2.val

private lemma weight_sum {n l : ℕ} (a : Fin n → ℤ) (S : Finset (Fin n × Fin l)) :
    S.sum (digitWeight a) = ∑ i, (a i).natAbs * word (flag S i) := by
  calc _ = ∑ u, if u ∈ S then digitWeight a u else 0 := by rw [sum_ite_mem, univ_inter]
       _ = _ := by
         rw [Fintype.sum_prod_type]
         simp only [word, flag, digitWeight, decide_eq_true_eq, mul_sum, mul_ite, mul_zero]

private theorem subset_inj {n l : ℕ} (a : Fin n → ℤ)
    (hk : ∀ z : Fin n → ℤ, (∀ i, |z i| < (2^l : ℤ)) → (∑ i, a i * z i) = 0 → z = 0) :
    Function.Injective (fun S : Finset (Fin n × Fin l) => S.sum (digitWeight a)) := by
  intro S T he
  change S.sum (digitWeight a) = T.sum (digitWeight a) at he
  rw [weight_sum, weight_sum] at he
  let d := fun i => (word (flag S i) : ℤ) - word (flag T i)
  let z := fun i => if 0 ≤ a i then d i else -d i
  have hrel : ∑ i, a i * z i = 0 := by
    have he' : (∑ i, ((a i).natAbs : ℤ) * (word (flag S i) : ℤ)) =
        ∑ i, ((a i).natAbs : ℤ) * (word (flag T i) : ℤ) := by exact_mod_cast he
    calc ∑ i, a i * z i = ∑ i, ((a i).natAbs : ℤ) * d i := by
           apply sum_congr rfl; intro i _
           simp only [z, Int.natCast_natAbs]
           split_ifs with h
           · rw [abs_of_nonneg h]
           · rw [abs_of_neg (lt_of_not_ge h)]; ring
         _ = 0 := by simp only [d, mul_sub, sum_sub_distrib, he', sub_self]
  have hz : z = 0 := hk z (fun i => by
    have h₁ : (word (flag S i) : ℤ) < 2^l := by exact_mod_cast word_lt (flag S i)
    have h₂ : (word (flag T i) : ℤ) < 2^l := by exact_mod_cast word_lt (flag T i)
    dsimp only [z, d]; split_ifs <;> rw [abs_lt] <;> omega) hrel
  ext ⟨i,j⟩
  have hv := congrFun hz i
  have hw : word (flag S i) = word (flag T i) := by
    change (if 0 ≤ a i then d i else - d i) = 0 at hv
    dsimp [d] at hv
    split_ifs at hv <;> omega
  simpa [flag] using congrFun (word_inj hw) j

/-- Binary expansion of a proper digit row. The bound on individual weights is
charged only once, whereas each of the `n` coordinates contributes `l` bits. -/
theorem binary_set {n l : ℕ} (p : Fin n) (hl : 0 < l) (a : Fin n → ℤ) (e : ℚ)
    (hb : ∀ i, |(a i : ℚ)| * (2^l : ℚ) < e * (2^l : ℚ)^n)
    (hk : ∀ z : Fin n → ℤ, (∀ i, |z i| < (2^l : ℤ)) → (∑ i, a i * z i) = 0 → z = 0) :
    ∃ (N : ℕ) (A : Finset ℕ), N ≠ 0 ∧ A ⊆ Icc 1 N ∧
      Set.InjOn (fun S : Finset ℕ => S.sum id) (A.powerset : Set (Finset ℕ)) ∧
      (N : ℚ) < e * 2^A.card := by
  classical
  let w := digitWeight (l := l) a
  have h := subset_inj (l := l) a hk
  have hinj : Function.Injective w := by
    intro u v huv
    apply Finset.singleton_injective
    apply h
    simpa [w] using huv
  have hpos (u) : 0 < w u := by
    by_contra! hu
    have hh : ({u} : Finset (Fin n × Fin l)) = ∅ := h (by simp [w, Nat.le_zero.mp hu] at *)
    simpa using congrArg Finset.card hh
  let A := univ.image w
  have hA : A.Nonempty := ⟨w (p, ⟨0,hl⟩), mem_image_of_mem w (mem_univ _)⟩
  let N := A.max' hA
  have hN := A.max'_mem hA
  obtain ⟨u, _, hu⟩ := mem_image.mp hN
  have hu' : w u = N := hu
  have hcard : A.card = l*n := by simp [A, card_image_of_injective _ hinj, Nat.mul_comm]
  refine ⟨N, A, hu' ▸ (hpos u).ne', ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨hpos v, A.le_max' _ hx⟩
  · have im {S : Finset ℕ} (hS : S ⊆ A) : (univ.filter (fun u => w u ∈ S)).image w = S := by
      ext v
      constructor
      · rintro hv
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
        exact (mem_filter.mp hu).2
      · intro hv
        obtain ⟨u, hu, huv⟩ := mem_image.mp (hS hv)
        exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, huv ▸ hv⟩, huv⟩
    intro S hS T hT he
    have ei := im (mem_powerset.mp hS)
    have ej := im (mem_powerset.mp hT)
    rw [← ei, ← ej] at he ⊢
    simp only [sum_image hinj.injOn, id_eq] at he
    exact congrArg (image w) (h he)
  · rw [hcard, pow_mul, ← hu']
    refine lt_of_le_of_lt ?_ (hb u.1)
    dsimp [w, digitWeight]
    push_cast
    have hh : (((a u.1).natAbs : ℕ) : ℚ) = |(a u.1 : ℚ)| := by
      calc _ = ((((a u.1).natAbs : ℤ)) : ℚ) := by simp
           _ = _ := by rw [Int.natCast_natAbs, Int.cast_abs]
    rw [hh]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) u.2.isLt.le) (abs_nonneg _)

end Guarded
