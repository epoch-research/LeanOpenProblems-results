import Submission.BoseCounting

/-!
# Distinct mixed sums for repetition-aware B₃ sets

We count all values `a+b-c` with `c ∈ A` and the multiset `{a,b}`
chosen from `A` without `c`. Repeated positive summands are allowed.
-/

open Finset

namespace Erdos241MixedSums

lemma mixed_sums_bound {N : ℕ} {A : Finset ℕ} (hsub : A ⊆ Icc 1 N)
    (hB : BoseCounting.IsBr A 3) : A.card * Nat.choose A.card 2 ≤ 3*N - 2 := by
  classical
  let C : Finset (Σ _ : ℕ, Sym2 ℕ) := A.sigma fun c ↦ (A.erase c).sym2
  let F : (Σ _ : ℕ, Sym2 ℕ) → ℤ := fun p ↦ (p.2.toMultiset.sum : ℤ) - p.1
  have hcC : C.card = A.card * Nat.choose A.card 2 := by
    dsimp [C]
    rw [Finset.card_sigma]
    calc
      (∑ c ∈ A, (A.erase c).sym2.card) = ∑ _c ∈ A, Nat.choose A.card 2 := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [Finset.card_sym2, Finset.card_erase_of_mem hc]
        have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨c, hc⟩
        rw [Nat.sub_add_cancel hpos]
      _ = A.card * Nat.choose A.card 2 := by simp
  have maps : Set.MapsTo F (↑C) (↑(Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1))) := by
    rintro ⟨c, p⟩ hp
    have hp' := Finset.mem_sigma.mp hp
    have hc : c ∈ A := hp'.1
    have hpc : p ∈ (A.erase c).sym2 := hp'.2
    have hpA : ∀ a ∈ p.toMultiset, a ∈ A := by
      intro a ha
      exact (Finset.mem_erase.mp ((Finset.mem_sym2_iff.mp hpc) a (Sym2.mem_toMultiset.mp ha))).2
    have cl : 1 ≤ c := (mem_Icc.mp (hsub hc)).1
    have cu : c ≤ N := (mem_Icc.mp (hsub hc)).2
    have pl : 2 ≤ p.toMultiset.sum := by
      have h := Multiset.card_nsmul_le_sum (s := p.toMultiset) (a := 1) (by
        intro x hx; exact (mem_Icc.mp (hsub (hpA x hx))).1)
      simpa [Sym2.card_toMultiset] using h
    have pu : p.toMultiset.sum ≤ 2*N := by
      have h := Multiset.sum_le_card_nsmul p.toMultiset N (by
        intro x hx; exact (mem_Icc.mp (hsub (hpA x hx))).2)
      simpa [Sym2.card_toMultiset, nsmul_eq_mul] using h
    change F ⟨c, p⟩ ∈ Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1)
    rw [mem_Icc]
    dsimp [F]
    omega
  have hinj : Set.InjOn F (↑C) := by
    rintro ⟨c, p⟩ hp ⟨d, q⟩ hq hsum
    have hp' := Finset.mem_sigma.mp hp
    have hq' := Finset.mem_sigma.mp hq
    have hc : c ∈ A := hp'.1
    have hd : d ∈ A := hq'.1
    have hpA : ∀ a ∈ p.toMultiset, a ∈ A := by
      intro a ha
      exact (Finset.mem_erase.mp ((Finset.mem_sym2_iff.mp hp'.2) a (Sym2.mem_toMultiset.mp ha))).2
    have hqA : ∀ a ∈ q.toMultiset, a ∈ A := by
      intro a ha
      exact (Finset.mem_erase.mp ((Finset.mem_sym2_iff.mp hq'.2) a (Sym2.mem_toMultiset.mp ha))).2
    have hnot : c ∉ p.toMultiset := by
      intro hcP
      have hne := (Finset.mem_erase.mp ((Finset.mem_sym2_iff.mp hp'.2) c
        (Sym2.mem_toMultiset.mp hcP))).1
      exact hne rfl
    have hsum' : (d ::ₘ p.toMultiset).sum = (c ::ₘ q.toMultiset).sum := by
      simp only [Multiset.sum_cons]
      dsimp [F] at hsum
      omega
    have heq : d ::ₘ p.toMultiset = c ::ₘ q.toMultiset := by
      apply hB
      · simp [Sym2.card_toMultiset]
      · simp [Sym2.card_toMultiset]
      · intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · exact hd
        · exact hpA a ha
      · intro a ha
        rcases Multiset.mem_cons.mp ha with rfl | ha
        · exact hc
        · exact hqA a ha
      · exact hsum'
    have cmem : c ∈ d ::ₘ p.toMultiset := by rw [heq]; simp
    have hcd : c = d := by simpa [Multiset.mem_cons, hnot] using cmem
    subst d
    have heqms : p.toMultiset = q.toMultiset := (Multiset.cons_inj_right c).mp heq
    have hpq : p = q := by
      apply Sym2.ext
      intro a
      rw [← Sym2.mem_toMultiset, ← Sym2.mem_toMultiset, heqms]
    subst q
    rfl
  have hrange : (Icc (2 - (N : ℤ)) (2 * (N : ℤ) - 1)).card = 3*N - 2 := by
    rw [Int.card_Icc]
    have he : 2 * (N : ℤ) - 1 + 1 - (2 - (N : ℤ)) = ((3*N : ℕ) : ℤ) - (2 : ℤ) := by
      push_cast
      ring
    rw [he]
    simpa using (Int.toNat_sub (3*N) 2)
  have hcard := Finset.card_le_card_of_injOn F maps hinj
  rw [hcC, hrange] at hcard
  exact hcard

lemma f_mixed_sums_bound (N : ℕ) :
    Erdos241.f N 3 * (Erdos241.f N 3).choose 2 ≤ 3*N - 2 := by
  obtain ⟨A, hA, hB, hcard⟩ := BoseCounting.f_attained N 3
  have h := mixed_sums_bound hA hB
  simpa [hcard] using h

#print axioms mixed_sums_bound
#print axioms f_mixed_sums_bound

lemma f_cubic_bound (N : ℕ) :
    ((Erdos241.f N 3 : ℝ) ^ 3) ≤ 6*(N : ℝ) + (Erdos241.f N 3 : ℝ)^2 := by
  have h := (f_mixed_sums_bound N).trans (Nat.sub_le (3*N) 2)
  have hr : (Erdos241.f N 3 : ℝ) * ((Erdos241.f N 3).choose 2 : ℝ) ≤ 3*(N : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_choose_two ℝ] at hr
  nlinarith

#print axioms f_cubic_bound

end Erdos241MixedSums
