import FormalConjecturesUtil

/-!
# Signed ultrametric similarity energy

For a finite set `U`, a nonnegative symmetric similarity `h`, bounded above by `Δ`
and satisfying the reverse ultrametric inequality on distinct triples, the signed
ordered-pair energy is at most `U.card * Δ`. The signs are Boolean: pairs with
unequal signs contribute `h i j`, and pairs with equal signs contribute `-h i j`.
No condition is imposed on the diagonal of `h`.

The proof removes a pair of opposite signs having maximal similarity. By the
ultrametric inequality, its combined interaction with every remaining point is
nonpositive. Its internal contribution is at most `2 * Δ`, so induction applies.
If there is no opposite-sign pair, every contribution is nonpositive.
-/

open scoped BigOperators

namespace Erdos126

variable {X : Type*} [DecidableEq X]

/-- The signed kernel with its irrelevant diagonal replaced by zero. -/
private def signedOffDiag (h : X → X → ℝ) (ε : X → Bool) (i j : X) : ℝ :=
  if i = j then 0 else if ε i ≠ ε j then h i j else -h i j

private lemma signedOffDiag_symm (h : X → X → ℝ) (ε : X → Bool) {i j : X}
    (hij : h i j = h j i) : signedOffDiag h ε i j = signedOffDiag h ε j i := by
  simp only [signedOffDiag, eq_comm, ne_comm, hij]

private lemma bool_eq_or_eq {a b : Bool} (hab : a ≠ b) (c : Bool) :
    c = a ∨ c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Separate two vertices from a symmetric double sum with zero diagonal. -/
private lemma sum_sum_insert_two (V : Finset X) (f : X → X → ℝ) {a b : X}
    (hab : a ≠ b) (ha : a ∉ V) (hb : b ∉ V)
    (haa : f a a = 0) (hbb : f b b = 0) (hba : f b a = f a b)
    (hfa : ∀ i ∈ V, f i a = f a i) (hfb : ∀ i ∈ V, f i b = f b i) :
    (∑ i ∈ insert a (insert b V), ∑ j ∈ insert a (insert b V), f i j) =
      (∑ i ∈ V, ∑ j ∈ V, f i j) + 2 * f a b +
        2 * ∑ i ∈ V, (f a i + f b i) := by
  have ha' : a ∉ insert b V := by simp [hab, ha]
  have hfa' : (∑ i ∈ V, f i a) = ∑ i ∈ V, f a i := Finset.sum_congr rfl hfa
  have hfb' : (∑ i ∈ V, f i b) = ∑ i ∈ V, f b i := Finset.sum_congr rfl hfb
  simp only [Finset.sum_insert ha', Finset.sum_insert hb, Finset.sum_add_distrib,
    haa, hbb, hba, hfa', hfb']
  ring

private lemma signedOffDiag_energy_le (U : Finset X) (h : X → X → ℝ)
    (ε : X → Bool) (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hsymm : ∀ i ∈ U, ∀ j ∈ U, h i j = h j i)
    (hnonneg : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 0 ≤ h i j)
    (hbound : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → h i j ≤ Δ)
    (hultra : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U,
      i ≠ j → i ≠ k → j ≠ k → min (h i k) (h k j) ≤ h i j) :
    (∑ i ∈ U, ∑ j ∈ U, signedOffDiag h ε i j) ≤ (U.card : ℝ) * Δ := by
  classical
  revert hsymm hnonneg hbound hultra
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hsymm hnonneg hbound hultra
    let P := (U ×ˢ U).filter (fun p : X × X => ε p.1 ≠ ε p.2)
    by_cases hP : P.Nonempty
    · obtain ⟨⟨a, b⟩, hp, hmax⟩ :=
        P.exists_max_image (fun p => h p.1 p.2) hP
      obtain ⟨⟨ha, hb⟩, habε⟩ : (a ∈ U ∧ b ∈ U) ∧ ε a ≠ ε b := by
        simpa only [P, Finset.mem_filter, Finset.mem_product] using hp
      have hab : a ≠ b := fun heq => habε (congrArg ε heq)
      have hmax' : ∀ i ∈ U, ∀ j ∈ U, ε i ≠ ε j → h i j ≤ h a b := by
        intro i hi j hj hij
        exact hmax (i, j) (by simp [P, hi, hj, hij])
      let V := (U.erase a).erase b
      have hVsub : V ⊆ U :=
        (Finset.erase_subset b (U.erase a)).trans (Finset.erase_subset a U)
      have hVlt : V ⊂ U := Finset.ssubset_of_subset_of_ssubset
        (Finset.erase_subset b (U.erase a)) (Finset.erase_ssubset ha)
      have haV : a ∉ V := by simp [V]
      have hbV : b ∉ V := by simp [V]
      have haV' : a ∉ insert b V := by simp [hab, haV]
      have hU : insert a (insert b V) = U := by
        dsimp [V]
        rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
          Finset.insert_erase ha]
      have hcard : U.card = V.card + 2 := by
        rw [← hU, Finset.card_insert_of_notMem haV', Finset.card_insert_of_notMem hbV]
      have hih := ih V hVlt
        (fun i hi j hj => hsymm i (hVsub hi) j (hVsub hj))
        (fun i hi j hj hij => hnonneg i (hVsub hi) j (hVsub hj) hij)
        (fun i hi j hj hij => hbound i (hVsub hi) j (hVsub hj) hij)
        (fun i hi j hj k hk hij hik hjk =>
          hultra i (hVsub hi) j (hVsub hj) k (hVsub hk) hij hik hjk)
      -- Maximality and ultrametricity make the two interactions cancel in our favor.
      have hcross : (∑ k ∈ V, (signedOffDiag h ε a k + signedOffDiag h ε b k)) ≤ 0 := by
        apply Finset.sum_nonpos
        intro k hk
        have hkU := hVsub hk
        have hak : a ≠ k := by rintro rfl; exact haV hk
        have hbk : b ≠ k := by rintro rfl; exact hbV hk
        rcases bool_eq_or_eq habε (ε k) with hka | hkb
        · have hepsbk : ε b ≠ ε k := by simpa only [hka] using habε.symm
          have hbkmax := hmax' b hb k hkU hepsbk
          have hx := hultra a ha k hkU b hb hak hab hbk.symm
          rw [min_eq_right hbkmax] at hx
          simp only [signedOffDiag, if_neg hak, if_neg hbk, hka,
            ne_self_iff_false, if_false, if_pos habε.symm]
          linarith
        · have hepsak : ε a ≠ ε k := by simpa only [hkb] using habε
          have hakmax := hmax' a ha k hkU hepsak
          have hx := hultra b hb k hkU a ha hbk hab.symm hak.symm
          rw [hsymm b hb a ha, min_eq_right hakmax] at hx
          simp only [signedOffDiag, if_neg hak, if_neg hbk, hkb,
            ne_self_iff_false, if_false, if_pos habε]
          linarith
      have hdecomp := sum_sum_insert_two V (signedOffDiag h ε) hab haV hbV
        (by simp [signedOffDiag]) (by simp [signedOffDiag])
        (signedOffDiag_symm h ε (hsymm b hb a ha))
        (fun i hi => signedOffDiag_symm h ε (hsymm i (hVsub hi) a ha))
        (fun i hi => signedOffDiag_symm h ε (hsymm i (hVsub hi) b hb))
      rw [hU] at hdecomp
      have hwab : signedOffDiag h ε a b = h a b := by simp [signedOffDiag, hab, habε]
      rw [hwab] at hdecomp
      calc
        (∑ i ∈ U, ∑ j ∈ U, signedOffDiag h ε i j) =
            (∑ i ∈ V, ∑ j ∈ V, signedOffDiag h ε i j) + 2 * h a b +
              2 * ∑ k ∈ V, (signedOffDiag h ε a k + signedOffDiag h ε b k) := hdecomp
        _ ≤ (V.card : ℝ) * Δ + 2 * Δ := by
          have habbound := hbound a ha b hb hab
          linarith
        _ = (U.card : ℝ) * Δ := by rw [hcard]; push_cast; ring
    · have hsign : ∀ i ∈ U, ∀ j ∈ U, ε i = ε j := by
        intro i hi j hj
        by_contra hij
        exact hP ⟨(i, j), by simp [P, hi, hj, hij]⟩
      calc
        (∑ i ∈ U, ∑ j ∈ U, signedOffDiag h ε i j) ≤ 0 := by
          apply Finset.sum_nonpos
          intro i hi
          apply Finset.sum_nonpos
          intro j hj
          by_cases hij : i = j
          · simp [signedOffDiag, hij]
          · simpa [signedOffDiag, hij, hsign i hi j hj] using
              neg_nonpos.mpr (hnonneg i hi j hj hij)
        _ ≤ (U.card : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ

/-- A two-sign ultrametric similarity has signed ordered-pair energy at most
`U.card * Δ`. All assumptions are localized to `U`; the diagonal of `h` is unrestricted.
Only pairwise distinct triples are used in the reverse ultrametric inequality. -/
theorem ultrametric_energy_le (U : Finset X) (h : X → X → ℝ) (ε : X → Bool)
    (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hsymm : ∀ i ∈ U, ∀ j ∈ U, h i j = h j i)
    (hnonneg : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → 0 ≤ h i j)
    (hbound : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → h i j ≤ Δ)
    (hultra : ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U,
      i ≠ j → i ≠ k → j ≠ k → min (h i k) (h k j) ≤ h i j) :
    (∑ i ∈ U, ∑ j ∈ U.erase i, (if ε i ≠ ε j then h i j else -h i j)) ≤
      (U.card : ℝ) * Δ := by
  calc
    (∑ i ∈ U, ∑ j ∈ U.erase i, (if ε i ≠ ε j then h i j else -h i j)) =
        ∑ i ∈ U, ∑ j ∈ U, signedOffDiag h ε i j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_erase U (f := signedOffDiag h ε i) (a := i) (by simp [signedOffDiag])]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [signedOffDiag, if_neg (Finset.mem_erase.mp hj).1.symm]
    _ ≤ (U.card : ℝ) * Δ :=
      signedOffDiag_energy_le U h ε Δ hΔ hsymm hnonneg hbound hultra

/-- The finite-type version of `ultrametric_energy_le`. -/
theorem ultrametric_energy_le_univ [Fintype X] (h : X → X → ℝ) (ε : X → Bool)
    (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (hsymm : ∀ i j, h i j = h j i)
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ h i j)
    (hbound : ∀ i j, i ≠ j → h i j ≤ Δ)
    (hultra : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → min (h i k) (h k j) ≤ h i j) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, (if ε i ≠ ε j then h i j else -h i j)) ≤
      (Fintype.card X : ℝ) * Δ := by
  simpa only [Finset.card_univ] using
    ultrametric_energy_le Finset.univ h ε Δ hΔ
      (fun i _ j _ => hsymm i j)
      (fun i _ j _ => hnonneg i j)
      (fun i _ j _ => hbound i j)
      (fun i _ j _ k _ => hultra i j k)

end Erdos126
