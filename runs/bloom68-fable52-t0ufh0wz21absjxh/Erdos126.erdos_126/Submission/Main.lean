import Submission.Count

/-!
# Erdős 126: the main bound `A.card ≤ 8 * ω(∏ (a+b))^3 + 5`.
-/

namespace Erdos126Aux

/-- dominant odd prime of `N` (with `3 ≤ N`, `¬ 4 ∣ N`). -/
lemma dominant (N : ℕ) (S : Finset ℕ) (hN3 : 3 ≤ N) (h4 : ¬ 4 ∣ N)
    (hS : ∀ p, p.Prime → p ∣ N → p ∈ S) :
    ∃ p ∈ S, p.Prime ∧ p ≠ 2 ∧ N ≤ (p ^ N.factorization p) ^ S.card := by
  classical
  have hN0 : N ≠ 0 := by omega
  have hodd : ∃ p, p.Prime ∧ p ∣ N ∧ p ≠ 2 := by
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd N with ⟨k, hk⟩ | ⟨p, hp, hpN, hodd⟩
    · exfalso
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k ≤ 1 := by omega
        have : N ≤ 2 ^ 1 := by rw [hk]; exact Nat.pow_le_pow_right (by norm_num) hk1
        omega
      apply h4
      rw [hk]
      exact pow_dvd_pow 2 hk2
    · refine ⟨p, hp, hpN, fun h => ?_⟩
      rw [h] at hodd
      exact absurd hodd (by decide)
  obtain ⟨p0, hp0, hp0N, hp02⟩ := hodd
  have hPne : (N.primeFactors.filter (fun r => r ≠ 2)).Nonempty :=
    ⟨p0, Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp0, hp0N, hN0⟩, hp02⟩⟩
  obtain ⟨p, hpP, hmax⟩ := Finset.exists_max_image (N.primeFactors.filter (fun r => r ≠ 2))
    (fun r => r ^ N.factorization r) hPne
  have hpP' := Finset.mem_filter.1 hpP
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpP'.1
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hpP'.1
  refine ⟨p, hS p hpp hpN, hpp, hpP'.2, ?_⟩
  have hQ2 : 2 ≤ p ^ N.factorization p := by
    calc 2 ≤ p := hpp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ N.factorization p :=
        Nat.pow_le_pow_right hpp.pos (hpp.factorization_pos_of_dvd hN0 hpN)
  have hprod : N = ∏ r ∈ N.primeFactors, r ^ N.factorization r := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0]
    rw [Nat.prod_factorization_eq_prod_primeFactors]
  have hle : ∀ r ∈ N.primeFactors, r ^ N.factorization r ≤ p ^ N.factorization p := by
    intro r hr
    by_cases hr2 : r = 2
    · subst hr2
      have h1 : N.factorization 2 ≤ 1 := by
        by_contra hlt
        apply h4
        have h2 : 2 ≤ N.factorization 2 := by omega
        exact (Nat.prime_two.pow_dvd_iff_le_factorization hN0).2 h2
      calc 2 ^ N.factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h1
        _ = 2 := by norm_num
        _ ≤ p ^ N.factorization p := hQ2
    · exact hmax r (Finset.mem_filter.2 ⟨hr, hr2⟩)
  calc N = ∏ r ∈ N.primeFactors, r ^ N.factorization r := hprod
    _ ≤ (p ^ N.factorization p) ^ N.primeFactors.card := Finset.prod_le_pow_card _ _ _ hle
    _ ≤ (p ^ N.factorization p) ^ S.card :=
      Nat.pow_le_pow_right (by omega) (Finset.card_le_card (fun r hr =>
        hS r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)))

/-- size bound for one class. -/
lemma class_card_le (B S : Finset ℕ) (hSprime : ∀ p ∈ S, p.Prime) (hpos : ∀ b ∈ B, 0 < b)
    (hS : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∀ p, p.Prime → p ∣ Nf a b → p ∈ S)
    (H : ℕ) (hH : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Nf a b ≤ H)
    (a : ℕ) (ha : a ∈ B) (p : ℕ) (hpS : p ∈ S) (hp2 : p ≠ 2)
    (C : Finset ℕ) (hCB : C ⊆ B.erase a)
    (hC : ∀ b ∈ C, H ≤ (p ^ (Nf a b).factorization p) ^ (2 * S.card)) :
    C.card ≤ 2 * S.card ^ 2 := by
  classical
  have hp := hSprime p hpS
  have hs1 : 1 ≤ S.card := Finset.card_pos.2 ⟨p, hpS⟩
  by_cases hm : C.card ≤ 1
  · nlinarith
  push Not at hm
  have hCne : C.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨b0, hb0, hmin⟩ := Finset.exists_min_image C (fun b => (Nf a b).factorization p) hCne
  have hCB' : ∀ c ∈ C, c ∈ B ∧ c ≠ a := fun c hc => by
    have := Finset.mem_erase.1 (hCB hc)
    exact ⟨this.2, this.1⟩
  have hCpos : ∀ c ∈ C, 0 < c := fun c hc => hpos c (hCB' c hc).1
  have hH3 : 3 ≤ H :=
    (Nf_ge_three a b0 (hpos a ha) (hCpos b0 hb0) (hCB' b0 hb0).2.symm).trans
      (hH a ha b0 (hCB' b0 hb0).1 (hCB' b0 hb0).2.symm)
  obtain ⟨E, hE⟩ : ∃ E, E = (Nf a b0).factorization p := ⟨_, rfl⟩
  have hHE : H ≤ (p ^ E) ^ (2 * S.card) := by rw [hE]; exact hC b0 hb0
  have hE1 : 1 ≤ E := by
    by_contra h0
    have hE0 : E = 0 := by omega
    rw [hE0, pow_zero, one_pow] at hHE
    omega
  have hdvd : ∀ b ∈ C, p ^ E ∣ Nf a b := by
    intro b hb
    have hN0 : Nf a b ≠ 0 := by
      have := Nf_ge_three a b (hpos a ha) (hCpos b hb) (hCB' b hb).2.symm
      omega
    rw [hE]
    exact (hp.pow_dvd_iff_le_factorization hN0).2 (hmin b hb)
  have hkey : ∀ b ∈ C, key p E b = kneg p E (key p E a) := fun b hb =>
    key_eq_kneg hp hE1 (hpos a ha) (hCpos b hb) (hdvd b hb)
  have hD : ∀ x ∈ C.offDiag, p ^ E ∣ Df x.1 x.2 := by
    intro x hx
    rw [Finset.mem_offDiag] at hx
    exact dvd_Df_of_key_eq hp (hCpos _ hx.1) (hCpos _ hx.2.1)
      ((hkey _ hx.1).trans (hkey _ hx.2.1).symm)
  have hcl := class_lemma C hCpos p E hp hp2 hE1 S H (by omega) hD
    (fun x hx r hr hrN => by
      rw [Finset.mem_offDiag] at hx
      exact hS x.1 (hCB' _ hx.1).1 x.2 (hCB' _ hx.2.1).1 hx.2.2 r hr hrN)
    (fun x hx => by
      rw [Finset.mem_offDiag] at hx
      exact hH x.1 (hCB' _ hx.1).1 x.2 (hCB' _ hx.2.1).1 hx.2.2)
  have hcard : (S.erase p).card = S.card - 1 := Finset.card_erase_of_mem hpS
  rw [hcard] at hcl
  have h2 : H ^ (S.card - 1) ≤ ((p ^ E) ^ (2 * S.card)) ^ (S.card - 1) :=
    Nat.pow_le_pow_left hHE _
  have h3 : (p ^ E) ^ (C.card - 1) < (p ^ E) ^ (2 * S.card * (S.card - 1)) := by
    rw [pow_mul]; exact lt_of_lt_of_le hcl h2
  have hpE : 1 < p ^ E := Nat.one_lt_pow (by omega) hp.one_lt
  have h4 : C.card - 1 < 2 * S.card * (S.card - 1) := (Nat.pow_lt_pow_iff_right hpE).1 h3
  have h5 : 2 * S.card * (S.card - 1) ≤ 2 * S.card ^ 2 := by
    have : S.card - 1 ≤ S.card := Nat.sub_le _ _
    calc 2 * S.card * (S.card - 1) ≤ 2 * S.card * S.card := Nat.mul_le_mul_left _ this
      _ = 2 * S.card ^ 2 := by ring
  omega

/-- bound for a set on which `4 ∤ Nf`. -/
lemma card_B_le (B S : Finset ℕ) (hSprime : ∀ p ∈ S, p.Prime) (hpos : ∀ b ∈ B, 0 < b)
    (hS : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∀ p, p.Prime → p ∣ Nf a b → p ∈ S)
    (h4 : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ 4 ∣ Nf a b) :
    B.card ≤ 4 * S.card ^ 3 + 2 := by
  classical
  by_cases hB : B.card ≤ 2
  · omega
  push Not at hB
  have hne : B.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < B.card by omega)
    exact ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩
  obtain ⟨⟨a0, b0⟩, hx0, hmax⟩ := Finset.exists_max_image B.offDiag (fun x => Nf x.1 x.2) hne
  rw [Finset.mem_offDiag] at hx0
  obtain ⟨ha0, hb0, hab0⟩ := hx0
  simp only at ha0 hb0 hab0 hmax
  obtain ⟨H, hHdef⟩ : ∃ H, H = Nf a0 b0 := ⟨_, rfl⟩
  have hH : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Nf a b ≤ H := fun a ha b hb hab => by
    rw [hHdef]; exact hmax (a, b) (Finset.mem_offDiag.2 ⟨ha, hb, hab⟩)
  have hfar : ∀ a ∈ B, ((B.erase a).filter (fun b => H ≤ (Nf a b) ^ 2)).card ≤ 2 * S.card ^ 3 := by
    intro a ha
    have hsub : (B.erase a).filter (fun b => H ≤ (Nf a b) ^ 2) ⊆
        (S.filter (fun p => p ≠ 2)).biUnion (fun p => (B.erase a).filter
          (fun b => H ≤ (p ^ (Nf a b).factorization p) ^ (2 * S.card))) := by
      intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨hbe, hbH⟩ := hb
      have hbB := Finset.mem_erase.1 hbe
      obtain ⟨p, hpS, hpp, hp2, hle⟩ := dominant (Nf a b) S
        (Nf_ge_three a b (hpos a ha) (hpos b hbB.2) hbB.1.symm)
        (h4 a ha b hbB.2 hbB.1.symm) (hS a ha b hbB.2 hbB.1.symm)
      rw [Finset.mem_biUnion]
      refine ⟨p, Finset.mem_filter.2 ⟨hpS, hp2⟩, Finset.mem_filter.2 ⟨hbe, ?_⟩⟩
      calc H ≤ (Nf a b) ^ 2 := hbH
        _ ≤ ((p ^ (Nf a b).factorization p) ^ S.card) ^ 2 := Nat.pow_le_pow_left hle 2
        _ = (p ^ (Nf a b).factorization p) ^ (2 * S.card) := by rw [← pow_mul, mul_comm]
    calc ((B.erase a).filter (fun b => H ≤ (Nf a b) ^ 2)).card
        ≤ ((S.filter (fun p => p ≠ 2)).biUnion (fun p => (B.erase a).filter
          (fun b => H ≤ (p ^ (Nf a b).factorization p) ^ (2 * S.card)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ S.filter (fun p => p ≠ 2), ((B.erase a).filter
          (fun b => H ≤ (p ^ (Nf a b).factorization p) ^ (2 * S.card))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S.filter (fun p => p ≠ 2), 2 * S.card ^ 2 :=
          Finset.sum_le_sum (fun p hp =>
            class_card_le B S hSprime hpos hS H hH a ha p (Finset.mem_filter.1 hp).1
              (Finset.mem_filter.1 hp).2 _ (Finset.filter_subset _ _)
              (fun b hb => (Finset.mem_filter.1 hb).2))
      _ = (S.filter (fun p => p ≠ 2)).card * (2 * S.card ^ 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S.card * (2 * S.card ^ 2) := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ = 2 * S.card ^ 3 := by ring
  have hcover : B ⊆ ({a0, b0} ∪ (B.erase a0).filter (fun b => H ≤ (Nf a0 b) ^ 2)) ∪
      (B.erase b0).filter (fun b => H ≤ (Nf b0 b) ^ 2) := by
    intro c hc
    by_cases hca : c = a0
    · simp [hca]
    by_cases hcb : c = b0
    · simp [hcb]
    have htri := Nf_triangle a0 b0 c (hpos _ ha0) (hpos _ hb0) (hpos _ hc)
    rw [← hHdef, Nf_comm c b0] at htri
    by_cases h1 : H ≤ (Nf a0 c) ^ 2
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hca, hc⟩, h1⟩
    · have h2 : H ≤ (Nf b0 c) ^ 2 := by
        by_contra h2
        push Not at h1 h2
        have := two_mul_le_add_sq (Nf a0 c) (Nf b0 c)
        nlinarith
      apply Finset.mem_union_right
      exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hcb, hc⟩, h2⟩
  calc B.card ≤ (({a0, b0} ∪ (B.erase a0).filter (fun b => H ≤ (Nf a0 b) ^ 2)) ∪
      (B.erase b0).filter (fun b => H ≤ (Nf b0 b) ^ 2)).card := Finset.card_le_card hcover
    _ ≤ (({a0, b0} : Finset ℕ) ∪ (B.erase a0).filter (fun b => H ≤ (Nf a0 b) ^ 2)).card +
        ((B.erase b0).filter (fun b => H ≤ (Nf b0 b) ^ 2)).card := Finset.card_union_le _ _
    _ ≤ (({a0, b0} : Finset ℕ).card + ((B.erase a0).filter (fun b => H ≤ (Nf a0 b) ^ 2)).card) +
        ((B.erase b0).filter (fun b => H ≤ (Nf b0 b) ^ 2)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (2 + 2 * S.card ^ 3) + 2 * S.card ^ 3 :=
        Nat.add_le_add (Nat.add_le_add Finset.card_le_two (hfar a0 ha0)) (hfar b0 hb0)
    _ = 4 * S.card ^ 3 + 2 := by ring

/-- The main bound. -/
theorem main_bound (A : Finset ℕ) :
    A.card ≤ 8 * (∏ x ∈ A.offDiag, (x.1 + x.2)).primeFactors.card ^ 3 + 5 := by
  classical
  obtain ⟨P, hPdef⟩ : ∃ P, P = ∏ x ∈ A.offDiag, (x.1 + x.2) := ⟨_, rfl⟩
  rw [← hPdef]
  have hP0 : P ≠ 0 := by
    rw [hPdef]
    refine Finset.prod_ne_zero_iff.2 (fun x hx => ?_)
    rw [Finset.mem_offDiag] at hx
    omega
  have hSprime : ∀ p ∈ P.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hA' : A.card ≤ (A.filter (fun a => 0 < a)).card + 1 := by
    have hsub : A ⊆ insert 0 (A.filter (fun a => 0 < a)) := by
      intro a ha
      rcases Nat.eq_zero_or_pos a with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨ha, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hsplit : A.filter (fun a => 0 < a) ⊆
      (A.filter (fun a => 0 < a)).filter (fun a => (a / 2 ^ a.factorization 2) % 4 = 1) ∪
      (A.filter (fun a => 0 < a)).filter (fun a => (a / 2 ^ a.factorization 2) % 4 = 3) := by
    intro a ha
    have hapos : 0 < a := (Finset.mem_filter.1 ha).2
    have hodd : ¬ 2 ∣ a / 2 ^ a.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hapos.ne'
    have : (a / 2 ^ a.factorization 2) % 4 = 1 ∨ (a / 2 ^ a.factorization 2) % 4 = 3 := by omega
    rcases this with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, h⟩)
  have hSA : ∀ a ∈ A.filter (fun a => 0 < a), ∀ b ∈ A.filter (fun a => 0 < a), a ≠ b →
      ∀ p, p.Prime → p ∣ Nf a b → p ∈ P.primeFactors := by
    intro a ha b hb hab p hp hpN
    have ha' := Finset.mem_filter.1 ha
    have hb' := Finset.mem_filter.1 hb
    rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, hP0⟩
    have h1 : Nf a b ∣ a + b := Nf_dvd_add a b
    have hmem : (a, b) ∈ A.offDiag := Finset.mem_offDiag.2 ⟨ha'.1, hb'.1, hab⟩
    have h2 : a + b ∣ P := by
      rw [hPdef]
      exact Finset.dvd_prod_of_mem (fun x : ℕ × ℕ => x.1 + x.2) hmem
    exact hpN.trans (h1.trans h2)
  have hB : ∀ i, (i = 1 ∨ i = 3) →
      ((A.filter (fun a => 0 < a)).filter
        (fun a => (a / 2 ^ a.factorization 2) % 4 = i)).card ≤ 4 * P.primeFactors.card ^ 3 + 2 := by
    intro i hi
    apply card_B_le _ P.primeFactors hSprime
    · intro b hb
      exact (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2
    · intro a ha b hb hab
      exact hSA a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab
    · intro a ha b hb hab h4
      have ha' := Finset.mem_filter.1 ha
      have hb' := Finset.mem_filter.1 hb
      have hapos := (Finset.mem_filter.1 ha'.1).2
      have hbpos := (Finset.mem_filter.1 hb'.1).2
      have h4' : 2 ^ 2 ∣ Nf a b := by norm_num; exact h4
      obtain ⟨_, hdvd⟩ := key_of_dvd_Nf (q := 2) (j := 2) Nat.prime_two (by norm_num)
        hapos hbpos h4'
      have h1 := ha'.2
      have h2 := hb'.2
      have hdvd' : 4 ∣ a / 2 ^ a.factorization 2 + b / 2 ^ b.factorization 2 := by
        have e : (2:ℕ) ^ 2 = 4 := by norm_num
        rw [e] at hdvd
        exact hdvd
      omega
  calc A.card ≤ (A.filter (fun a => 0 < a)).card + 1 := hA'
    _ ≤ ((A.filter (fun a => 0 < a)).filter (fun a => (a / 2 ^ a.factorization 2) % 4 = 1) ∪
      (A.filter (fun a => 0 < a)).filter (fun a => (a / 2 ^ a.factorization 2) % 4 = 3)).card
        + 1 := Nat.add_le_add_right (Finset.card_le_card hsplit) _
    _ ≤ (((A.filter (fun a => 0 < a)).filter
          (fun a => (a / 2 ^ a.factorization 2) % 4 = 1)).card +
        ((A.filter (fun a => 0 < a)).filter
          (fun a => (a / 2 ^ a.factorization 2) % 4 = 3)).card) + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ ((4 * P.primeFactors.card ^ 3 + 2) + (4 * P.primeFactors.card ^ 3 + 2)) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add (hB 1 (Or.inl rfl)) (hB 3 (Or.inr rfl))) _
    _ = 8 * P.primeFactors.card ^ 3 + 5 := by ring

end Erdos126Aux
