import FormalConjecturesUtil

/-!
# A height comparison from finitely many anchors

For relatively prime `x,q`, common divisors of `x+q*i` and `x+q*j` divide
`i-j`. Thus among more than `|S|` distinct translates of this form supported on
`S`, at least one has no prime power larger than the diameter of the indices.
-/

namespace Erdos126

private theorem anchor_small_common {x q i j d : ℕ} (hxq : Nat.Coprime x q)
    (hij : i < j) (hi : d ∣ x + q*i) (hj : d ∣ x + q*j) : d ≤ j := by
  have hcop : Nat.Coprime d q :=
    Nat.Coprime.of_dvd_left hi ((Nat.coprime_add_mul_left_left x q i).2 hxq)
  have hd : d ∣ q * (j - i) := by
    rw [Nat.mul_sub_left_distrib]
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hj hi
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hij) (hcop.dvd_of_dvd_mul_left hd)).trans (Nat.sub_le ..)

/-- A small-diameter anchor set `T` controls the projective height of every
member of the full set, relative to the gcd of `T`. -/
theorem anchor_le (A S T : Finset ℕ) (H_T : ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (hsub : T ⊆ A) (hr : S.card < T.card) (hT : ∀ a ∈ T, a / T.gcd id ≤ H_T)
    (hsm : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S)
    (b : ℕ) (hb : b ∈ A) : max b (T.gcd id) / b.gcd (T.gcd id) ≤ H_T^(S.card+1) := by
  classical
  let g := T.gcd id
  have gd {a : ℕ} (ha : a ∈ T) : g ∣ a := Finset.gcd_dvd ha
  have htpos {a : ℕ} (ha : a ∈ T) : 0 < a := hpos _ (hsub ha)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hg : 0 < g := Nat.pos_of_dvd_of_pos (gd ha₀) (htpos ha₀)
  let idx := fun a : ℕ => a / g
  have idxpos {a : ℕ} (ha : a ∈ T) : 0 < idx a :=
    Nat.div_pos (Nat.le_of_dvd (htpos ha) (gd ha)) hg
  have hHp : 0 < H_T := (idxpos ha₀).trans_le (hT a₀ ha₀)
  change max b g / b.gcd g ≤ _
  by_cases hbT : b ∈ T
  · rw [max_eq_left (Nat.le_of_dvd (htpos hbT) (gd hbT)), Nat.gcd_eq_right (gd hbT)]
    exact (hT b hbT).trans <| (pow_one H_T).symm.le.trans (Nat.pow_le_pow_right hHp (by omega))
  · let d := b.gcd g
    let x := b / d
    let q := g / d
    have db : d ∣ b := Nat.gcd_dvd_left ..
    have dg : d ∣ g := Nat.gcd_dvd_right ..
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ (hpos b hb)
    have hc : Nat.Coprime x q := Nat.coprime_div_gcd_div_gcd hd
    have hx : 0 < x := Nat.div_pos (Nat.le_of_dvd (hpos b hb) db) hd
    let z := fun a : ℕ => x + q * idx a
    have zpos (a : ℕ) : 0 < z a := by dsimp [z]; omega
    have zsm {a : ℕ} (ha : a ∈ T) : (z a).primeFactors ⊆ S := by
      have hdj : z a ∣ b+a := by
        refine ⟨d, ?_⟩
        dsimp [z,x,q,idx]
        rw [add_mul, Nat.div_mul_cancel db, mul_right_comm (g/d), Nat.div_mul_cancel dg,
          Nat.mul_div_cancel' (gd ha)]
      exact (Nat.primeFactors_mono hdj (by have := hpos b hb; omega)).trans
        (hsm b hb _ (hsub ha) (fun hh => hbT (hh ▸ ha)))
    have good : ∃ a ∈ T, ∀ p ∈ (z a).primeFactors, p ^ (z a).factorization p ≤ H_T := by
      by_contra! hex
      choose! f hf hfgt using hex
      have hmap : Set.MapsTo f (T : Set ℕ) (S : Set ℕ) := fun a ha => zsm ha (hf a ha)
      obtain ⟨a, ha, c, hcT, hac, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hr hmap
      let p := f a
      have h₁ : H_T < p ^ (z a).factorization p := hfgt a ha
      have h₂ : H_T < p ^ (z c).factorization p := by simpa only [p,hfeq] using hfgt c hcT
      let k := p ^ min ((z a).factorization p) ((z c).factorization p)
      have hk : H_T < k := by
        dsimp [k]
        rcases le_total ((z a).factorization p) ((z c).factorization p) with he | he
        · simpa [min_eq_left he] using h₁
        · simpa [min_eq_right he] using h₂
      have hka : k ∣ z a := (pow_dvd_pow p (min_le_left ..)).trans (Nat.ordProj_dvd (z a) p)
      have hkc : k ∣ z c := (pow_dvd_pow p (min_le_right ..)).trans (Nat.ordProj_dvd (z c) p)
      have hine : idx a ≠ idx c := fun hh => hac <| (Nat.div_mul_cancel (gd ha)).symm.trans <|
        (congrArg (· * g) hh).trans (Nat.div_mul_cancel (gd hcT))
      rcases lt_or_gt_of_ne hine with hi | hi
      · exact hk.not_ge <| (anchor_small_common hc hi hka hkc).trans (hT c hcT)
      · exact hk.not_ge <| (anchor_small_common hc hi hkc hka).trans (hT a ha)
    obtain ⟨a, ha, hg₀⟩ := good
    have hzB : z a ≤ H_T ^ S.card := calc
      z a = ∏ p ∈ (z a).primeFactors, p ^ (z a).factorization p := Nat.prod_primeFactors_pow_factorization (zpos a).ne'
      _ ≤ ∏ _ ∈ (z a).primeFactors, H_T := Finset.prod_le_prod' hg₀
      _ = H_T ^ (z a).primeFactors.card := by simp
      _ ≤ H_T ^ S.card := Nat.pow_le_pow_right hHp (Finset.card_le_card (zsm ha))
    have hxz : x ≤ z a := Nat.le_add_right ..
    have hqz : q ≤ z a :=
      (Nat.le_mul_of_pos_right q (idxpos ha)).trans (Nat.le_add_left ..)
    have hmax : max b g / d ≤ z a := by
      rcases le_total b g with h | h
      · rw [max_eq_right h]; exact hqz
      · rw [max_eq_left h]; exact hxz
    exact hmax.trans (hzB.trans (Nat.pow_le_pow_right hHp (by omega)))

end Erdos126
