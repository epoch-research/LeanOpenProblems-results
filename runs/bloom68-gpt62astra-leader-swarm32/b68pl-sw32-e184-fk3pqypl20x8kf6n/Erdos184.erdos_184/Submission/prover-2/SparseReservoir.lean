import FormalConjecturesUtil

/-! Small vertex reservoirs uniformly hitting a polynomial-size family of large sets.
No probabilistic prerequisites: count sampling words that miss a member. -/

namespace Erdos184.Reservoir
open Finset

private lemma miss_estimate {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n) :
    2 * (n - s) ^ (n / s + 1) ≤ n ^ (n / s + 1) := by
  let a := n - s
  let j := n / s
  have h : a ≤ (j + 1) * s := le_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) <|
    (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self (n / s)))
  have heq : a + s = n := Nat.sub_add_cancel hsn
  have hb := pow_add_mul_le_add_pow (a := a) (b := s) (Nat.zero_le _) (Nat.zero_le _) (j+1)
  rw [heq, Nat.add_sub_cancel] at hb
  calc
    2 * a ^ (j+1) = a ^ (j+1) + a ^ j * a := by rw [pow_succ a j]; omega
    _ ≤ a ^ (j+1) + a ^ j * ((j+1)*s) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
    _ = a ^ (j+1) + (j+1) * a ^ j * s := by ring
    _ ≤ _ := hb

private lemma union_estimate {n s : ℕ} (hs : 0 < s) (hsn : s ≤ n) (m : ℕ) :
    m * (n - s) ^ ((n / s + 1) * (m.log2 + 1)) <
      n ^ ((n / s + 1) * (m.log2 + 1)) := by
  let k := n / s + 1
  let r := m.log2 + 1
  have hr : m < 2 ^ r := by simpa [r, Nat.log2_eq_log_two] using
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  by_cases heq : n = s
  · subst n
    have hk : 0 < k*r := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    change m * (s-s)^(k*r) < s^(k*r)
    rw [Nat.sub_self, Nat.zero_pow hk, mul_zero]
    exact Nat.pow_pos hs
  have ha : 0 < (n-s)^(k*r) := Nat.pow_pos (by omega)
  have hb := Nat.pow_le_pow_left (miss_estimate hs hsn) r
  calc
    m * (n-s)^(k*r) < (2^r) * (n-s)^(k*r) := Nat.mul_lt_mul_of_pos_right hr ha
    _ = (2 * (n-s)^k)^r := by rw [mul_pow, pow_mul]
    _ ≤ (n^k)^r := hb
    _ = n^(k*r) := (pow_mul _ _ _).symm

/-- Pick one set of at most `ceil(n/s) * (log₂ #I + 1)` vertices meeting every member
of a family of sets of size at least `s` (we use `n/s+1` for the ceiling). -/
theorem hitting {V I : Type*} [Fintype V] [Fintype I] (A : I → Finset V)
    (s : ℕ) (hs : 0 < s) (h : ∀ i, s ≤ (A i).card) :
    ∃ T : Finset V, T.card ≤ (Fintype.card V / s + 1) * ((Fintype.card I).log2 + 1) ∧
      ∀ i, ∃ x ∈ T, x ∈ A i := by
  classical
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨∅, by simp, isEmptyElim⟩
  | inr hi =>
    let n := Fintype.card V
    let m := Fintype.card I
    let k := (n / s + 1) * (m.log2 + 1)
    have hsn : s ≤ n := (h hi.some).trans (card_le_univ _)
    let bad (i : I) := univ.filter fun f : Fin k → V ↦ ∀ j, f j ∉ A i
    have hbad (i : I) : (bad i).card ≤ (n-s)^k := by
      let g (f : bad i) (j : Fin k) : ↥((A i)ᶜ : Finset V) :=
        ⟨f.val j, mem_compl.mpr ((mem_filter.mp f.prop).2 j)⟩
      have hg : Function.Injective g := fun f t he ↦ Subtype.ext (funext (fun j ↦
        congrArg Subtype.val (congrFun he j)))
      have H := Fintype.card_le_of_injective g hg
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, card_compl] at H
      exact H.trans (Nat.pow_le_pow_left (Nat.sub_le_sub_left (h i) n) _)
    have hall : (univ.biUnion bad).card < Fintype.card (Fin k → V) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      apply lt_of_le_of_lt (card_biUnion_le_card_mul univ bad ((n-s)^k) (fun i _ ↦ hbad i))
      simpa [k, m, n] using union_estimate hs hsn m
    have hex : ∃ f : Fin k → V, f ∉ univ.biUnion bad := by
      by_contra! H
      exact ((card_lt_iff_ne_univ _).mp hall) (eq_univ_of_forall H)
    obtain ⟨f, hf⟩ := hex
    refine ⟨univ.image f, (card_image_le.trans (by simp [k, n, m])), ?_⟩
    intro i
    have hi' : f ∉ bad i := fun hmem ↦ hf (mem_biUnion.mpr ⟨i, mem_univ i, hmem⟩)
    simp [bad] at hi'
    obtain ⟨j, hj⟩ := hi'
    exact ⟨f j, mem_image_of_mem f (mem_univ j), hj⟩

/-- Simultaneously hit every member in at least `t` vertices. With `s` much larger than
`t`, the required reserve has size `O(|V| * (t / s) * log(|I|+2))`. -/
theorem exists_reservoir {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    (A : I → Finset V) (s t : ℕ) (hs : 0 < s) (h : ∀ i, s + t ≤ (A i).card) :
    ∃ T : Finset V,
      T.card ≤ t * ((Fintype.card V / s + 1) * ((Fintype.card I).log2 + 1)) ∧
      ∀ i, t ≤ ((A i) ∩ T).card := by
  classical
  let budget := (Fintype.card V / s + 1) * ((Fintype.card I).log2 + 1)
  have go (k : ℕ) (hk : k ≤ t) : ∃ T : Finset V,
      T.card ≤ k * budget ∧ ∀ i, k ≤ ((A i) ∩ T).card := by
    induction k with
    | zero => exact ⟨∅, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨T, hT, hprev⟩ := ih (by omega)
      let B (i : I) := if ((A i) ∩ T).card ≤ k then A i \ T else A i
      have hb (i : I) : s ≤ (B i).card := by
        dsimp [B]
        split_ifs with hsmall
        · have := card_sdiff_add_card_inter (A i) T
          have := h i
          omega
        · exact (Nat.le_add_right s t).trans (h i)
      obtain ⟨X, hX, hhit⟩ := hitting B s hs hb
      refine ⟨T ∪ X, ((card_union_le T X).trans ?_), ?_⟩
      · rw [Nat.succ_mul]
        exact Nat.add_le_add hT hX
      · intro i
        have hsub : A i ∩ T ⊆ A i ∩ (T ∪ X) :=
          fun x hx ↦ mem_inter.mpr ⟨(mem_inter.mp hx).1, mem_union_left _ (mem_inter.mp hx).2⟩
        by_cases hi : ((A i) ∩ T).card ≤ k
        · obtain ⟨x, hx, hb⟩ := hhit i
          simp only [B, if_pos hi, mem_sdiff] at hb
          have hstrict : A i ∩ T ⊂ A i ∩ (T ∪ X) :=
            ssubset_iff_of_subset hsub |>.mpr
              ⟨x, mem_inter.mpr ⟨hb.1, mem_union_right _ hx⟩,
                fun hm ↦ hb.2 (mem_inter.mp hm).2⟩
          exact (hprev i).trans_lt (card_lt_card hstrict)
        · exact (Nat.lt_of_not_ge hi).trans_le (card_le_card hsub)
  exact go t le_rfl

end Erdos184.Reservoir
