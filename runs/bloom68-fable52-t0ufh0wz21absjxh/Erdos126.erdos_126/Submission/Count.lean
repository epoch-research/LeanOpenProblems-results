import Submission.Basic

/-!
# Erdős 126: counting lemmas and the class lemma.
-/

namespace Erdos126Aux

/-- Cauchy–Schwarz style counting: pairs with "opposite" keys are at most pairs with equal keys. -/
lemma count_neg_le {α K : Type*} [DecidableEq K] (C : Finset α) (κ : α → K) (neg : K → K)
    (hneg : ∀ k, neg (neg k) = k) :
    ((C ×ˢ C).filter (fun x => κ x.2 = neg (κ x.1))).card ≤
      ((C ×ˢ C).filter (fun x => κ x.2 = κ x.1)).card := by
  classical
  let n : K → ℕ := fun k => (C.filter (fun b => κ b = k)).card
  have h1 : ((C ×ˢ C).filter (fun x => κ x.2 = neg (κ x.1))).card = ∑ a ∈ C, n (neg (κ a)) := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ = (C.filter (fun b => κ b = neg (κ a))).card
    rw [Finset.card_filter]
  have h2 : ((C ×ˢ C).filter (fun x => κ x.2 = κ x.1)).card = ∑ a ∈ C, n (κ a) := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ = (C.filter (fun b => κ b = κ a)).card
    rw [Finset.card_filter]
  let T : Finset K := C.image κ ∪ (C.image κ).image neg
  have hT1 : ∀ a ∈ C, κ a ∈ T := fun a ha =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem κ ha)
  have hTneg : ∀ k ∈ T, neg k ∈ T := by
    intro k hk
    rcases Finset.mem_union.1 hk with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem neg h)
    · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 h
      rw [hneg]; exact Finset.mem_union_left _ hk'
  have h3 : ∑ a ∈ C, n (neg (κ a)) = ∑ k ∈ T, n k * n (neg k) := by
    rw [← Finset.sum_fiberwise_of_maps_to hT1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∀ a ∈ C.filter (fun a => κ a = k), n (neg (κ a)) = n (neg k) := by
      intro a ha; rw [(Finset.mem_filter.1 ha).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have h4 : ∑ a ∈ C, n (κ a) = ∑ k ∈ T, n k * n k := by
    rw [← Finset.sum_fiberwise_of_maps_to hT1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ∀ a ∈ C.filter (fun a => κ a = k), n (κ a) = n k := by
      intro a ha; rw [(Finset.mem_filter.1 ha).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  have h5 : ∑ k ∈ T, n (neg k) * n (neg k) = ∑ k ∈ T, n k * n k := by
    refine Finset.sum_nbij' neg neg hTneg hTneg (fun k _ => hneg k) (fun k _ => hneg k) ?_
    intro k _; rfl
  rw [h1, h2, h3, h4]
  have h6 : ∀ k ∈ T, 2 * (n k * n (neg k)) ≤ n k * n k + n (neg k) * n (neg k) := by
    intro k _
    have := two_mul_le_add_sq (n k) (n (neg k))
    nlinarith
  have h7 := Finset.sum_le_sum h6
  rw [← Finset.mul_sum, Finset.sum_add_distrib, h5] at h7
  omega

/-- per-level count. -/
lemma level_count (q j : ℕ) (hq : q.Prime) (hj : 1 ≤ j) (C : Finset ℕ) (hC : ∀ c ∈ C, 0 < c) :
    (C.offDiag.filter (fun x => q ^ j ∣ Nf x.1 x.2)).card ≤
      (C.offDiag.filter (fun x => q ^ j ∣ Df x.1 x.2)).card + C.card := by
  classical
  have h1 : (C.offDiag.filter (fun x => q ^ j ∣ Nf x.1 x.2)).card ≤
      ((C ×ˢ C).filter (fun x => key q j x.2 = kneg q j (key q j x.1))).card := by
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter, Finset.mem_offDiag] at hx
    rw [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hx.1.1, hx.1.2.1⟩, key_eq_kneg hq hj (hC _ hx.1.1) (hC _ hx.1.2.1) hx.2⟩
  have h2 := count_neg_le C (key q j) (kneg q j) (kneg_kneg q j)
  have h3 : ((C ×ˢ C).filter (fun x => key q j x.2 = key q j x.1)).card ≤
      (C.offDiag.filter (fun x => q ^ j ∣ Df x.1 x.2)).card + C.card := by
    calc ((C ×ˢ C).filter (fun x => key q j x.2 = key q j x.1)).card
        ≤ ((C.offDiag.filter (fun x => q ^ j ∣ Df x.1 x.2)) ∪ C.diag).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_filter, Finset.mem_product] at hx
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_diag]
          by_cases hxe : x.1 = x.2
          · right; exact ⟨hx.1.1, hxe⟩
          · left
            exact ⟨⟨hx.1.1, hx.1.2, hxe⟩,
              dvd_Df_of_key_eq hq (hC _ hx.1.1) (hC _ hx.1.2) hx.2.symm⟩
      _ ≤ (C.offDiag.filter (fun x => q ^ j ∣ Df x.1 x.2)).card + C.card := by
          refine (Finset.card_union_le _ _).trans ?_
          rw [Finset.diag_card]
  exact h1.trans (h2.trans h3)

/-- summing over levels. -/
lemma level_sum (q : ℕ) (hq : q.Prime) (C : Finset ℕ) (hC : ∀ c ∈ C, 0 < c) (J : ℕ)
    (hJ : ∀ x ∈ C.offDiag, (Nf x.1 x.2).factorization q ≤ J) :
    ∑ x ∈ C.offDiag, (Nf x.1 x.2).factorization q ≤
      ∑ x ∈ C.offDiag, (Df x.1 x.2).factorization q + C.card * J := by
  classical
  have hcard : ∀ v : ℕ, (Finset.Icc 1 v).card = v := by
    intro v; rw [Nat.card_Icc]; omega
  have hN : ∀ x ∈ C.offDiag, (Nf x.1 x.2).factorization q =
      ((Finset.Icc 1 J).filter (fun j => q ^ j ∣ Nf x.1 x.2)).card := by
    intro x hx
    have hx' := Finset.mem_offDiag.1 hx
    have h0 : Nf x.1 x.2 ≠ 0 := by
      have := Nf_ge_three x.1 x.2 (hC _ hx'.1) (hC _ hx'.2.1) hx'.2.2
      omega
    have : (Finset.Icc 1 J).filter (fun j => q ^ j ∣ Nf x.1 x.2) =
        Finset.Icc 1 ((Nf x.1 x.2).factorization q) := by
      ext j
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, hq.pow_dvd_iff_le_factorization h0]
      have := hJ x hx
      omega
    rw [this, hcard]
  have hD : ∀ x ∈ C.offDiag, ((Finset.Icc 1 J).filter (fun j => q ^ j ∣ Df x.1 x.2)).card ≤
      (Df x.1 x.2).factorization q := by
    intro x hx
    have hx' := Finset.mem_offDiag.1 hx
    have h0 : Df x.1 x.2 ≠ 0 := (Df_pos x.1 x.2 (hC _ hx'.1) (hC _ hx'.2.1) hx'.2.2).ne'
    have : (Finset.Icc 1 J).filter (fun j => q ^ j ∣ Df x.1 x.2) ⊆
        Finset.Icc 1 ((Df x.1 x.2).factorization q) := by
      intro j
      rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc, hq.pow_dvd_iff_le_factorization h0]
      omega
    calc _ ≤ (Finset.Icc 1 ((Df x.1 x.2).factorization q)).card := Finset.card_le_card this
      _ = _ := hcard _
  calc ∑ x ∈ C.offDiag, (Nf x.1 x.2).factorization q
      = ∑ x ∈ C.offDiag, ∑ j ∈ Finset.Icc 1 J, (if q ^ j ∣ Nf x.1 x.2 then 1 else 0) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [hN x hx, Finset.card_filter]
    _ = ∑ j ∈ Finset.Icc 1 J, ∑ x ∈ C.offDiag, (if q ^ j ∣ Nf x.1 x.2 then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 J, (C.offDiag.filter (fun x => q ^ j ∣ Nf x.1 x.2)).card := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_filter]
    _ ≤ ∑ j ∈ Finset.Icc 1 J,
          ((C.offDiag.filter (fun x => q ^ j ∣ Df x.1 x.2)).card + C.card) :=
        Finset.sum_le_sum fun j hj => level_count q j hq (Finset.mem_Icc.1 hj).1 C hC
    _ = ∑ j ∈ Finset.Icc 1 J, (C.offDiag.filter (fun x => q ^ j ∣ Df x.1 x.2)).card
          + C.card * J := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcard, smul_eq_mul, mul_comm]
    _ = ∑ x ∈ C.offDiag, ((Finset.Icc 1 J).filter (fun j => q ^ j ∣ Df x.1 x.2)).card
          + C.card * J := by
        congr 1
        calc ∑ j ∈ Finset.Icc 1 J, (C.offDiag.filter (fun x => q ^ j ∣ Df x.1 x.2)).card
            = ∑ j ∈ Finset.Icc 1 J, ∑ x ∈ C.offDiag, (if q ^ j ∣ Df x.1 x.2 then 1 else 0) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.card_filter]
          _ = ∑ x ∈ C.offDiag, ∑ j ∈ Finset.Icc 1 J, (if q ^ j ∣ Df x.1 x.2 then 1 else 0) :=
              Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.card_filter]
    _ ≤ ∑ x ∈ C.offDiag, (Df x.1 x.2).factorization q + C.card * J := by
        apply Nat.add_le_add_right
        exact Finset.sum_le_sum hD

/-- The class lemma. -/
lemma class_lemma (C : Finset ℕ) (hC : ∀ c ∈ C, 0 < c) (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) (S' : Finset ℕ) (H : ℕ) (hm : 2 ≤ C.card)
    (hD : ∀ x ∈ C.offDiag, p ^ e ∣ Df x.1 x.2)
    (hS : ∀ x ∈ C.offDiag, ∀ r, r.Prime → r ∣ Nf x.1 x.2 → r ∈ S')
    (hH : ∀ x ∈ C.offDiag, Nf x.1 x.2 ≤ H) :
    (p ^ e) ^ (C.card - 1) < H ^ (S'.erase p).card := by
  classical
  have hNpos : ∀ x ∈ C.offDiag, 0 < Nf x.1 x.2 := by
    intro x hx
    have hx' := Finset.mem_offDiag.1 hx
    have := Nf_ge_three x.1 x.2 (hC _ hx'.1) (hC _ hx'.2.1) hx'.2.2
    omega
  have hDpos : ∀ x ∈ C.offDiag, 0 < Df x.1 x.2 := by
    intro x hx
    have hx' := Finset.mem_offDiag.1 hx
    exact Df_pos x.1 x.2 (hC _ hx'.1) (hC _ hx'.2.1) hx'.2.2
  have hDN : ∀ x ∈ C.offDiag, Df x.1 x.2 < Nf x.1 x.2 := by
    intro x hx
    have hx' := Finset.mem_offDiag.1 hx
    exact Df_lt_Nf x.1 x.2 (hC _ hx'.1) (hC _ hx'.2.1)
  have hne : C.offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < C.card by omega)
    exact ⟨(a, b), Finset.mem_offDiag.2 ⟨ha, hb, hab⟩⟩
  obtain ⟨x1, hx1⟩ := hne
  have hH0 : H ≠ 0 := by
    have := hNpos x1 hx1
    have := hH x1 hx1
    omega
  set X := ∏ x ∈ C.offDiag, Nf x.1 x.2 with hX
  set Y := ∏ x ∈ C.offDiag, Df x.1 x.2 with hY
  set T := S'.erase p with hT
  set W := ∏ r ∈ T, r ^ Nat.log r H with hW
  set m := C.card with hmdef
  have hXpos : 0 < X := Finset.prod_pos hNpos
  have hYpos : 0 < Y := Finset.prod_pos hDpos
  have hYX : Y < X := Finset.prod_lt_prod_of_nonempty hDpos hDN ⟨x1, hx1⟩
  have hpX : ¬ p ∣ X := by
    intro h
    obtain ⟨x, hx, hpx⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h
    have hx' := Finset.mem_offDiag.1 hx
    exact not_dvd_Nf_of_dvd_Df p x.1 x.2 hp hp2 (hC _ hx'.1) (hC _ hx'.2.1)
      (dvd_trans (dvd_pow_self p (by omega)) (hD x hx)) hpx
  have hWpos : 0 < W := by
    apply Finset.prod_pos
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      simp
    · exact pow_pos (Nat.pos_of_ne_zero hr0) _
  have hWle : W ≤ H ^ T.card :=
    Finset.prod_le_pow_card _ _ _ (fun r _ => Nat.pow_log_le_self r hH0)
  have hPY : (p ^ e) ^ (m * (m - 1)) ∣ Y := by
    have hcard : C.offDiag.card = m * (m - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    have : (p ^ e) ^ (m * (m - 1)) = ∏ _x ∈ C.offDiag, p ^ e := by
      rw [Finset.prod_const, hcard]
    rw [this]
    exact Finset.prod_dvd_prod_of_dvd _ _ hD
  have hXdvd : X ∣ Y * W ^ m := by
    rw [← Nat.factorization_prime_le_iff_dvd hXpos.ne' (by positivity)]
    intro r hr
    by_cases hrX : r ∣ X
    · obtain ⟨x0, hx0, hrx0⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 hrX
      have hrS : r ∈ S' := hS x0 hx0 r hr hrx0
      have hrp : r ≠ p := by rintro rfl; exact hpX hrX
      have hrT : r ∈ T := Finset.mem_erase.2 ⟨hrp, hrS⟩
      have hJ : ∀ x ∈ C.offDiag, (Nf x.1 x.2).factorization r ≤ Nat.log r H := by
        intro x hx
        apply Nat.le_log_of_pow_le hr.one_lt
        exact (Nat.le_of_dvd (hNpos x hx) (Nat.ordProj_dvd _ _)).trans (hH x hx)
      have hls := level_sum r hr C hC (Nat.log r H) hJ
      have hXf : X.factorization r = ∑ x ∈ C.offDiag, (Nf x.1 x.2).factorization r := by
        rw [hX, Nat.factorization_prod (fun x hx => (hNpos x hx).ne'), Finsupp.finsetSum_apply]
      have hYf : Y.factorization r = ∑ x ∈ C.offDiag, (Df x.1 x.2).factorization r := by
        rw [hY, Nat.factorization_prod (fun x hx => (hDpos x hx).ne'), Finsupp.finsetSum_apply]
      have hWf : Nat.log r H ≤ W.factorization r := by
        rw [← hr.pow_dvd_iff_le_factorization hWpos.ne']
        exact Finset.dvd_prod_of_mem (fun r => r ^ Nat.log r H) hrT
      rw [Nat.factorization_mul hYpos.ne' (by positivity), Nat.factorization_pow,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hXf, hYf]
      calc _ ≤ _ := hls
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hWf) _
    · rw [Nat.factorization_eq_zero_of_not_dvd hrX]; exact Nat.zero_le _
  have hcop : Nat.Coprime X ((p ^ e) ^ (m * (m - 1))) := by
    apply Nat.Coprime.pow_right; apply Nat.Coprime.pow_right
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpX))
  have hdvd : X * (p ^ e) ^ (m * (m - 1)) ∣ Y * W ^ m :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hXdvd (hPY.mul_right _)
  have hle : X * (p ^ e) ^ (m * (m - 1)) ≤ Y * W ^ m := Nat.le_of_dvd (by positivity) hdvd
  have hlt : X * (p ^ e) ^ (m * (m - 1)) < X * W ^ m :=
    lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right hYX (by positivity))
  have hlt2 : (p ^ e) ^ (m * (m - 1)) < W ^ m := Nat.lt_of_mul_lt_mul_left hlt
  have hlt3 : ((p ^ e) ^ (m - 1)) ^ m < W ^ m := by
    rw [← pow_mul, mul_comm (m - 1) m]; exact hlt2
  have hlt4 : (p ^ e) ^ (m - 1) < W := lt_of_pow_lt_pow_left₀ m (Nat.zero_le _) hlt3
  exact lt_of_lt_of_le hlt4 hWle

end Erdos126Aux
