import FormalConjecturesUtil

/-! A modular fixed-cardinality code can be lifted to a sum-distinct set. -/

open scoped BigOperators

namespace ModularWeakLift

universe u

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- Distinct subsets of the same size have distinct sums modulo `q`. -/
def WeakMod (q : ℕ) (d : I → ℕ) : Prop :=
  ∀ s t : Finset I, s.card = t.card → (s.sum d) % q = (t.sum d) % q → s = t

lemma binary_sum_injective (t : ℕ) :
    Function.Injective (fun s : Finset (Fin t) => ∑ j ∈ s, (2 : ℕ) ^ (j : ℕ)) := by
  intro s z h
  apply Finset.image_injective Fin.val_injective
  apply Finset.geomSum_injective (by decide : 2 ≤ (2 : ℕ))
  simpa only [Finset.sum_image Fin.val_injective.injOn] using h

lemma binary_sum_lt (t : ℕ) (s : Finset (Fin t)) :
    (∑ j ∈ s, (2 : ℕ) ^ (j : ℕ)) < 2 ^ t := by
  have h := Nat.geomSum_lt (by decide : 2 ≤ (2 : ℕ))
    (s := s.image Fin.val) (n := t) (by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
      exact j.isLt)
  simpa only [Finset.sum_image Fin.val_injective.injOn] using h

/-- The shift is a multiple of the modulus. -/
def shift (q t n : ℕ) : ℕ := q * (2 ^ t + n)

def liftedWeight (q t : ℕ) (d : I → ℕ) : I ⊕ Fin t → ℕ :=
  Sum.elim (fun i => shift q t (Fintype.card I) + d i) (fun j => q * 2 ^ (j : ℕ))

lemma shift_pos {q t n : ℕ} (hq : 0 < q) : 0 < shift q t n := by
  unfold shift
  exact Nat.mul_pos hq (by positivity)

lemma residue_sum_le (q : ℕ) (d : I → ℕ) (hd : ∀ i, d i < q) (s : Finset I) :
    s.sum d ≤ q * Fintype.card I := by
  calc
    s.sum d ≤ ∑ _i ∈ s, q := Finset.sum_le_sum fun i _ => (hd i).le
    _ = q * s.card := by simp [mul_comm]
    _ ≤ q * Fintype.card I := Nat.mul_le_mul_left q s.card_le_univ

lemma residual_lt {q t : ℕ} (hq : 0 < q) (d : I → ℕ) (hd : ∀ i, d i < q)
    (s : Finset I) (b : Finset (Fin t)) :
    s.sum d + q * (∑ j ∈ b, 2 ^ (j : ℕ)) < shift q t (Fintype.card I) := by
  have h₁ := residue_sum_le q d hd s
  have h₂ := Nat.mul_lt_mul_of_pos_left (binary_sum_lt t b) hq
  unfold shift
  nlinarith

lemma lifted_sum (q t : ℕ) (d : I → ℕ) (s : Finset (I ⊕ Fin t)) :
    s.sum (liftedWeight q t d) =
      shift q t (Fintype.card I) * s.toLeft.card +
        (s.toLeft.sum d + q * (∑ j ∈ s.toRight, 2 ^ (j : ℕ))) := by
  nth_rw 1 [← s.toLeft_disjSum_toRight]
  change (s.toLeft.disjSum s.toRight).sum (Sum.elim _ _) = _
  rw [Finset.sum_sumElim]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm, add_assoc]

lemma lifted_sum_injective {q t : ℕ} (hq : 0 < q) (d : I → ℕ)
    (hd : ∀ i, d i < q) (hw : WeakMod q d) :
    Function.Injective (fun s : Finset (I ⊕ Fin t) => s.sum (liftedWeight q t d)) := by
  intro s z h
  have hsum : s.sum (liftedWeight q t d) = z.sum (liftedWeight q t d) := h
  rw [lifted_sum, lifted_sum] at hsum
  have hH : 0 < shift q t (Fintype.card I) := shift_pos hq
  have hslt := residual_lt hq d hd s.toLeft s.toRight
  have hzlt := residual_lt hq d hd z.toLeft z.toRight
  have hc : s.toLeft.card = z.toLeft.card := by
    have hdv := congrArg (fun a => a / shift q t (Fintype.card I)) hsum
    simpa only [Nat.mul_add_div hH, Nat.div_eq_of_lt hslt, Nat.div_eq_of_lt hzlt,
      add_zero] using hdv
  have hres : s.toLeft.sum d + q * (∑ j ∈ s.toRight, 2 ^ (j : ℕ)) =
      z.toLeft.sum d + q * (∑ j ∈ z.toRight, 2 ^ (j : ℕ)) := by
    rw [hc] at hsum
    exact Nat.add_left_cancel hsum
  have hl : s.toLeft = z.toLeft := by
    apply hw _ _ hc
    have hm := congrArg (fun a => a % q) hres
    simpa only [Nat.add_mul_mod_self_left] using hm
  have hr : s.toRight = z.toRight := by
    apply binary_sum_injective t
    apply Nat.mul_left_cancel hq
    rw [hl] at hres
    exact Nat.add_left_cancel hres
  calc
    s = s.toLeft.disjSum s.toRight := s.toLeft_disjSum_toRight.symm
    _ = z.toLeft.disjSum z.toRight := by rw [hl, hr]
    _ = z := z.toLeft_disjSum_toRight

lemma liftedWeight_pos {q t : ℕ} (hq : 0 < q) (d : I → ℕ) (j : I ⊕ Fin t) :
    0 < liftedWeight q t d j := by
  cases j with
  | inl i =>
    dsimp [liftedWeight]
    exact lt_of_lt_of_le (shift_pos hq) (Nat.le_add_right _ _)
  | inr j =>
    dsimp [liftedWeight]
    positivity

lemma liftedWeight_le {q t : ℕ} (hq : 0 < q) (d : I → ℕ)
    (hd : ∀ i, d i < q) (j : I ⊕ Fin t) :
    liftedWeight q t d j ≤ q * (2 ^ t + Fintype.card I + 1) := by
  cases j with
  | inl i =>
    dsimp [liftedWeight, shift]
    nlinarith [hd i]
  | inr j =>
    dsimp [liftedWeight]
    have hp : (2 : ℕ) ^ (j : ℕ) ≤ 2 ^ t :=
      Nat.pow_le_pow_right (by decide) j.isLt.le
    calc
      q * 2 ^ (j : ℕ) ≤ q * 2 ^ t := Nat.mul_le_mul_left q hp
      _ ≤ q * (2 ^ t + Fintype.card I + 1) :=
        Nat.mul_le_mul_left q (by omega)

lemma index_sum_injective_to_finset {J : Type*} [Fintype J] [DecidableEq J]
    (w : J → ℕ) (hw : Function.Injective (fun s : Finset J => s.sum w))
    (N : ℕ) (hpos : ∀ j, 0 < w j) (hbound : ∀ j, w j ≤ N) :
    ∃ A : Finset ℕ, A.card = Fintype.card J ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨s, _⟩ : A.powerset) => s.sum id).Injective := by
  have hwi : Function.Injective w := by
    intro i j hij
    have he : ({i} : Finset J) = {j} := hw (by simpa using hij)
    simpa using he
  refine ⟨Finset.univ.image w, ?_, ?_, ?_⟩
  · simpa using Finset.card_image_of_injective Finset.univ hwi
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨hpos j, hbound j⟩
  · intro s z hsz
    have hs : (s : Finset ℕ) ⊆ Finset.univ.image w := Finset.mem_powerset.mp s.property
    have hz : (z : Finset ℕ) ⊆ Finset.univ.image w := Finset.mem_powerset.mp z.property
    rcases Finset.subset_image_iff.mp hs with ⟨s', _, hs'⟩
    rcases Finset.subset_image_iff.mp hz with ⟨z', _, hz'⟩
    have he : s' = z' := by
      apply hw
      have hm : (s'.image w).sum id = (z'.image w).sum id := by
        simpa only [hs', hz'] using hsz
      simpa only [Finset.sum_image hwi.injOn, id_eq] using hm
    apply Subtype.ext
    exact hs'.symm.trans ((congrArg (Finset.image w) he).trans hz')

/-- Quantitative modular-code lift with a freely chosen binary block. -/
theorem lift {q : ℕ} (hq : 0 < q) (d : I → ℕ) (hd : ∀ i, d i < q)
    (hw : WeakMod q d) (t : ℕ) :
    ∃ A : Finset ℕ, A.card = Fintype.card I + t ∧
      A ⊆ Finset.Icc 1 (q * (2 ^ t + Fintype.card I + 1)) ∧
      (fun (⟨s, _⟩ : A.powerset) => s.sum id).Injective := by
  obtain ⟨A, hcard, hsub, hinj⟩ := index_sum_injective_to_finset
    (liftedWeight q t d) (lifted_sum_injective hq d hd hw)
    (q * (2 ^ t + Fintype.card I + 1))
    (liftedWeight_pos hq d) (liftedWeight_le hq d hd)
  exact ⟨A, by simpa using hcard, hsub, hinj⟩

lemma WeakMod.mod {q : ℕ} {d : I → ℕ} (hw : WeakMod q d) :
    WeakMod q (fun i => d i % q) := by
  intro s z hc hm
  apply hw s z hc
  rw [s.sum_nat_mod q d, z.sum_nat_mod q d]
  exact hm

/-- Every modular weak code gives a genuine sum-distinct set with twice as many entries.
The largest entry is at most `2*q*2^n`, where `n` is the code length. -/
theorem lift_quantitative {q : ℕ} (hq : 0 < q) (d : I → ℕ) (hw : WeakMod q d) :
    ∃ (N : ℕ) (A : Finset ℕ), 0 < N ∧ A.card = 2 * Fintype.card I ∧
      N ≤ 2 * q * 2 ^ Fintype.card I ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (⟨s, _⟩ : A.powerset) => s.sum id).Injective := by
  let n := Fintype.card I
  obtain ⟨A, hcard, hsub, hinj⟩ := lift hq (fun i => d i % q)
    (fun i => Nat.mod_lt _ hq) hw.mod n
  refine ⟨q * (2 ^ n + n + 1), A, ?_, ?_, ?_, hsub, hinj⟩
  · positivity
  · simpa [n, two_mul] using hcard
  · have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    nlinarith

end ModularWeakLift
