import FormalConjecturesUtil

/-!
# Unnormalized Lubell counts and gluing disjoint sets

A subset of size `k` of an `n`-element ground set occurs as the initial segment of
`k! * (n-k)!` linear orders. We use these integer weights throughout.
-/

namespace Erdos548

/-- The unnormalized Lubell count of a family on the subsets of `X`. -/
noncomputable def lubCount {V : Type*} (X : Finset V) (A : Finset V → Prop) : ℕ := by
  classical
  exact ∑ S ∈ X.powerset, if A S then S.card.factorial * (X.card - S.card).factorial else 0

variable {V : Type*}

/-- Complementation in `X` preserves the Lubell count. -/
theorem lubCount_compl [DecidableEq V] (X : Finset V) (F : Finset V → Prop) :
    lubCount X (fun S => F (X \ S)) = lubCount X F := by
  classical
  have hmem (S : Finset V) (_ : S ∈ X.powerset) : X \ S ∈ X.powerset :=
    Finset.mem_powerset.mpr Finset.sdiff_subset
  have hinv (S : Finset V) (hS : S ∈ X.powerset) : X \ (X \ S) = S := by
    rw [Finset.sdiff_sdiff_self_left, Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]
  unfold lubCount
  apply Finset.sum_nbij' (X \ ·) (X \ ·) hmem hmem hinv hinv
  intro S hS
  have hs := Finset.mem_powerset.mp hS
  have hle := Finset.card_le_card hs
  have hsub : X.card - (X.card - S.card) = S.card := by omega
  simp only [Finset.card_sdiff_of_subset hs, hsub, Nat.mul_comm]

open scoped Classical in
/-- Summing the sections avoiding each `x` counts every subset except `X`
with exactly its original weight. -/
theorem lubCount_sum_erase [DecidableEq V] (X : Finset V) (F : Finset V → Prop) :
    (∑ x ∈ X, lubCount (X.erase x) F) + (if F X then X.card.factorial else 0) =
      lubCount X F := by
  let w (n : ℕ) (S : Finset V) := if F S then S.card.factorial * (n - S.card).factorial else 0
  have hrow (x : V) (hx : x ∈ X) : lubCount (X.erase x) F =
      ∑ S ∈ X.powerset, if x ∉ S then w (X.card - 1) S else 0 := by
    have hpow : (X.erase x).powerset = X.powerset.filter (fun S => x ∉ S) := by
      ext S
      simp [Finset.subset_erase]
    change (∑ S ∈ (X.erase x).powerset, w (X.erase x).card S) = _
    rw [hpow, Finset.card_erase_of_mem hx, Finset.sum_filter]
  have hcol (S : Finset V) (hS : S ∈ X.powerset) :
      (∑ x ∈ X, if x ∉ S then w (X.card - 1) S else 0) +
        (if S = X then w X.card X else 0) = w X.card S := by
    have hs := Finset.mem_powerset.mp hS
    rw [← Finset.sum_filter, Finset.filter_notMem_eq_sdiff, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hs]
    by_cases he : S = X
    · subst S; simp
    · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, he⟩)
      have hsub : X.card - 1 - S.card = X.card - S.card - 1 := by omega
      by_cases hf : F S
      · simp only [if_neg he, w, if_pos hf, add_zero, Nat.cast_id, hsub]
        rw [Nat.mul_left_comm, Nat.mul_factorial_pred (by omega : X.card - S.card ≠ 0)]
      · simp [he, w, hf]
  calc
    _ = (∑ S ∈ X.powerset, ∑ x ∈ X, if x ∉ S then w (X.card - 1) S else 0) +
          ∑ S ∈ X.powerset, (if S = X then w X.card X else 0) := by
        congr 1
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl hrow
        · simp [w]
    _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hcol

open scoped Classical in
/-- Summing the sections requiring each `x` counts every nonempty subset
with exactly its original weight. -/
theorem lubCount_sum_insert [DecidableEq V] (X : Finset V) (F : Finset V → Prop) :
    (∑ x ∈ X, lubCount (X.erase x) (fun S => F (insert x S))) +
        (if F ∅ then X.card.factorial else 0) = lubCount X F := by
  let G (S : Finset V) := F (X \ S)
  have hrow (x : V) (hx : x ∈ X) :
      lubCount (X.erase x) (fun S => F (insert x S)) = lubCount (X.erase x) G := by
    rw [← lubCount_compl (X.erase x) G]
    unfold lubCount
    apply Finset.sum_congr rfl
    intro S hS
    have hs := (Finset.mem_powerset.mp hS).trans (Finset.erase_subset x X)
    simp only [G, Finset.erase_sdiff_comm, Finset.sdiff_erase hx, Finset.sdiff_sdiff_self_left,
      Finset.inter_eq_right.mpr hs]
  rw [Finset.sum_congr rfl hrow]
  simpa only [G, Finset.sdiff_self, lubCount_compl] using lubCount_sum_erase X G

/-- The three families have no pairwise disjoint representatives in `X`. -/
def LubCrossDependent (X : Finset V) (A B D : Finset V → Prop) : Prop :=
  ∀ P ⊆ X, ∀ Q ⊆ X, ∀ R ⊆ X, Disjoint P Q → Disjoint P R → Disjoint Q R →
    A P → B Q → D R → False

private theorem LubCrossDependent.rotate {X : Finset V} {A B D : Finset V → Prop}
    (h : LubCrossDependent X A B D) : LubCrossDependent X B D A := by
  intro Q hQ R hR P hP hQR hQP hRP hB hD hA
  exact h P hP Q hQ R hR hQP.symm hRP.symm hQR hA hB hD

/-- The sum of the Lubell counts of three cross-dependent families is at most
twice the count of the full powerset. -/
theorem lubCount_three_le (X : Finset V) (A B D : Finset V → Prop)
    (h : LubCrossDependent X A B D) :
    lubCount X A + lubCount X B + lubCount X D ≤ 2 * (X.card + 1).factorial := by
  classical
  induction X using Finset.eraseInduction generalizing A B D with
  | H X ih =>
    -- Use the plus section on a family missing the empty set. The other
    -- two families use minus sections and each loses at most `X.card!`.
    have step (E F G : Finset V → Prop) (hc : LubCrossDependent X E F G) (he : ¬E ∅) :
        lubCount X E + lubCount X F + lubCount X G ≤ 2 * (X.card + 1).factorial := by
      have row (x : V) (hx : x ∈ X) :
          lubCount (X.erase x) (fun S => E (insert x S)) + lubCount (X.erase x) F +
            lubCount (X.erase x) G ≤ 2 * X.card.factorial := by
        rw [← Finset.card_erase_add_one hx]
        apply ih x hx
        intro P hP Q hQ R hR hPQ hPR hQR hE hF hG
        obtain ⟨hPX, _⟩ := Finset.subset_erase.mp hP
        obtain ⟨hQX, hxQ⟩ := Finset.subset_erase.mp hQ
        obtain ⟨hRX, hxR⟩ := Finset.subset_erase.mp hR
        exact hc (insert x P) (Finset.insert_subset_iff.mpr ⟨hx, hPX⟩) Q hQX R hRX
          (Finset.disjoint_insert_left.mpr ⟨hxQ, hPQ⟩)
          (Finset.disjoint_insert_left.mpr ⟨hxR, hPR⟩) hQR hE hF hG
      have hsum := Finset.sum_le_sum row
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
      have hplus := lubCount_sum_insert X E
      simp only [if_neg he, add_zero] at hplus
      have minus (J : Finset V → Prop) :
          lubCount X J ≤ (∑ x ∈ X, lubCount (X.erase x) J) + X.card.factorial := by
        rw [← lubCount_sum_erase X J]
        split <;> omega
      calc
        _ ≤ ((∑ x ∈ X, lubCount (X.erase x) (fun S => E (insert x S))) +
            (∑ x ∈ X, lubCount (X.erase x) F) + (∑ x ∈ X, lubCount (X.erase x) G)) +
              2 * X.card.factorial := by
            have hF := minus F
            have hG := minus G
            omega
        _ ≤ X.card * (2 * X.card.factorial) + 2 * X.card.factorial :=
            Nat.add_le_add_right hsum _
        _ = _ := by rw [Nat.factorial_succ]; ring
    by_cases ha : A ∅
    · by_cases hb : B ∅
      · have hd : ¬D ∅ := h ∅ (by simp) ∅ (by simp) ∅ (by simp)
            (by simp) (by simp) (by simp) ha hb
        have hh := step D A B h.rotate.rotate hd
        omega
      · have hh := step B D A h.rotate hb
        omega
    · exact step A B D h ha

/-- The full powerset counts each ordering once at each of the `X.card + 1` levels. -/
theorem lubCount_true (X : Finset V) : lubCount X (fun _ => True) = (X.card + 1).factorial := by
  classical
  induction X using Finset.eraseInduction with
  | H X ih =>
    have hrow (x : V) (hx : x ∈ X) : lubCount (X.erase x) (fun _ => True) = X.card.factorial := by
      rw [ih x hx, Finset.card_erase_add_one hx]
    calc
      _ = (∑ x ∈ X, lubCount (X.erase x) (fun _ => True)) + X.card.factorial := by
          simpa only [if_true] using (lubCount_sum_erase X (fun _ => True)).symm
      _ = X.card * X.card.factorial + X.card.factorial := by rw [Finset.sum_congr rfl hrow]; simp
      _ = _ := by rw [Nat.factorial_succ, Nat.add_mul, Nat.one_mul]

/-- A family and its logical negation partition the full weight. -/
theorem lubCount_not_add (X : Finset V) (F : Finset V → Prop) :
    lubCount X (fun S => ¬F S) + lubCount X F = (X.card + 1).factorial := by
  classical
  rw [← lubCount_true X]
  unfold lubCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : F S <;> simp [hS]

/-- If disjoint members of `A` and `B` glue to a member of the increasing
family `C`, their total count exceeds the full weight by at most `lubCount X C`. -/
theorem lub_good_glue [DecidableEq V] (X : Finset V) (A B C : Finset V → Prop)
    (h : ∀ P Q : Finset V, Disjoint P Q → A P → B Q → C (P ∪ Q)) (hm : Monotone C) :
    lubCount X A + lubCount X B ≤ (X.card + 1).factorial + lubCount X C := by
  let D (S : Finset V) := ¬C (X \ S)
  have hc : LubCrossDependent X A B D := by
    intro P hP Q hQ R _ hPQ hPR hQR ha hb hd
    have sub (S : Finset V) (hSX : S ⊆ X) (hSR : Disjoint S R) : S ⊆ X \ R :=
      fun _ hs => Finset.mem_sdiff.mpr ⟨hSX hs, Finset.disjoint_left.mp hSR hs⟩
    exact hd (hm (Finset.union_subset (sub P hP hPR) (sub Q hQ hQR)) (h P Q hPQ ha hb))
  have total : lubCount X D + lubCount X C = (X.card + 1).factorial := by
    rw [show lubCount X D = lubCount X (fun S => ¬C S) from lubCount_compl X (fun S => ¬C S)]
    exact lubCount_not_add X C
  have bound := lubCount_three_le X A B D hc
  omega

end Erdos548
