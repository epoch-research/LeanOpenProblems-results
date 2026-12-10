import FormalConjecturesUtil

/-! Energy and covering estimates for congruence buckets. -/

namespace Erdos126.Collect5

/-- Signed local energy, in logarithmic units. -/
noncomputable def W (p b c : ℕ) : ℝ :=
  (((Nat.dist b c).factorization p : ℝ) - ((b+c).factorization p : ℝ)) * Real.log p

/-- How deeply `b` belongs to the opposite congruence class at `a`. -/
noncomputable def V (p a b : ℕ) : ℝ :=
  (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ) * Real.log p

/-- Pair of elements of the same bucket has large positive local energy. -/
theorem bucket_pair {p a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : b ≠ c) {T : ℝ} (hT : 0 < T) (hb' : T ≤ V p a b) (hc' : T ≤ V p a c) :
    T ≤ W p b c := by
  let k := min ((a+b).factorization p) ((a+c).factorization p)
  have hkb : k ≤ (a+b).factorization p := min_le_left _ _
  have hkc : k ≤ (a+c).factorization p := min_le_right _ _
  have hTk : T ≤ ((k - (2*a).factorization p : ℕ) : ℝ) * Real.log p := by
    rcases le_total ((a+b).factorization p) ((a+c).factorization p) with h | h
    · simpa [k, min_eq_left h, V] using hb'
    · simpa [k, min_eq_right h, V] using hc'
  have hk : (2*a).factorization p < k := by
    by_contra! hn
    rw [Nat.sub_eq_zero_of_le hn] at hTk
    simp only [Nat.cast_zero, zero_mul] at hTk
    linarith
  have h₁ : p^k ∣ a+b := (hp.pow_dvd_iff_le_factorization (by positivity)).2 hkb
  have h₂ : p^k ∣ a+c := (hp.pow_dvd_iff_le_factorization (by positivity)).2 hkc
  have hd : k ≤ (Nat.dist b c).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').1
    rcases le_total b c with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₂ h₁
    · rw [Nat.dist_eq_sub_of_le_right h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₁ h₂
  have hs : (b+c).factorization p = (2*a).factorization p := by
    have ha' : 2*a ≠ 0 := by positivity
    have hbc' : b+c ≠ 0 := by positivity
    have hsum : p^k ∣ 2*a+(b+c) := by
      simpa only [show 2*a+(b+c) = (a+b)+(a+c) by ring] using dvd_add h₁ h₂
    have hiff (j : ℕ) (hj : j ≤ k) : j ≤ (b+c).factorization p ↔ j ≤ (2*a).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization hbc', ← hp.pow_dvd_iff_le_factorization ha']
      have hd' := (pow_dvd_pow p hj).trans hsum
      exact ⟨fun h => (Nat.dvd_add_iff_left h).mpr hd', fun h => (Nat.dvd_add_iff_right h).mpr hd'⟩
    have hlo := (hiff _ hk.le).2 le_rfl
    have hhi := (hiff ((2*a).factorization p + 1) hk).not.mpr (Nat.not_succ_le_self _)
    omega
  refine hTk.trans ?_
  rw [W, hs, Nat.cast_sub hk.le]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  gcongr

/-- A nonempty bucket at threshold `T` must pay for every pair against the
sum of the diagonal error bounds `L` at the other primes. -/
theorem card_bucket {B S : Finset ℕ} {p : ℕ} {T L : ℝ} (hp : p ∈ S) (hT : 0 < T)
    (hL : 0 ≤ L)
    (ht : ∀ z ∈ B.offDiag, T ≤ W p z.1 z.2)
    (hn : ∀ z ∈ B.offDiag, ∑ q ∈ S, W q z.1 z.2 ≤ 0)
    (he : ∀ q ∈ S, -(B.card : ℝ) * L ≤ ∑ z ∈ B.offDiag, W q z.1 z.2) :
    (B.card : ℝ) * T ≤ T + S.card * L := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  have hB' : (0 : ℝ) < B.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  let E : ℕ → ℝ := fun q => ∑ z ∈ B.offDiag, W q z.1 z.2
  have hn' : ∑ q ∈ S, E q ≤ 0 := by
    change ∑ q ∈ S, ∑ z ∈ B.offDiag, W q z.1 z.2 ≤ _
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos hn
  have he' := Finset.sum_le_sum (s := S.erase p) (fun q hq => he q (Finset.mem_of_mem_erase hq))
  change ∑ _ ∈ S.erase p, (-(B.card : ℝ) * L) ≤ ∑ q ∈ S.erase p, E q at he'
  rw [Finset.sum_const, nsmul_eq_mul] at he'
  have hc : ((S.erase p).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card (Finset.erase_subset p S)
  have he'' : -(B.card : ℝ) * L * S.card ≤ ∑ q ∈ S.erase p, E q := by
    refine le_trans ?_ he'
    rw [mul_comm ((S.erase p).card : ℝ) _]
    exact mul_le_mul_of_nonpos_left hc (mul_nonpos_of_nonpos_of_nonneg (by simp) hL)
  rw [← S.sum_erase_add E hp] at hn'
  have ht' := Finset.sum_le_sum (s := B.offDiag) ht
  change ∑ _ ∈ B.offDiag, T ≤ E p at ht'
  rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul] at ht'
  by_contra! h
  nlinarith [mul_pos hB' (sub_pos.mpr h)]

/-- A collection of at most two anchor rows, each giving for every vertex a
large opposite depth somewhere. The resulting global cubic bound. -/
theorem cover {A S P : Finset ℕ} {D : ℝ} (hD : 0 < D)
    (hpos : ∀ b ∈ A, 0 < b) (hpp : ∀ p ∈ S, p.Prime)
    (hAP : P ⊆ A) (hP : P.card ≤ 2)
    (hopp : ∀ b ∈ A, ∃ a ∈ P, ∃ p ∈ S, D ≤ 8 * (S.card : ℝ) * V p a b)
    (hn : ∀ b ∈ A, ∀ c ∈ A, b ≠ c → ∑ q ∈ S, W q b c ≤ 0)
    (he : ∀ B ⊆ A, ∀ q ∈ S, -(B.card : ℝ) * (3*D) ≤ ∑ z ∈ B.offDiag, W q z.1 z.2) :
    A.card ≤ 50 * (S.card+1)^3 := by
  classical
  let s : ℝ := (S.card : ℝ) + 1
  have hs : 0 < s := by dsimp [s]; positivity
  have hds : (0:ℝ) < 8*s := by positivity
  let T := D/(8*s)
  have hT : 0 < T := div_pos hD hds
  let C := fun (ap : ℕ × ℕ) => A.filter (fun b => T ≤ V ap.2 ap.1 b)
  have hbound (a : ℕ) (ha : a ∈ P) (p : ℕ) (hp : p ∈ S) :
      (C (a,p)).card ≤ 1+24*(S.card+1)^2 := by
    let B := C (a,p)
    have hBA : B ⊆ A := Finset.filter_subset _ _
    have hthin : ∀ z ∈ B.offDiag, T ≤ W p z.1 z.2 := by
      intro z hz
      obtain ⟨hb,hc,hne⟩ := Finset.mem_offDiag.mp hz
      exact bucket_pair (hpp p hp) (hpos _ (hAP ha)) (hpos _ (hBA hb)) hne hT
        (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2
    have hn' : ∀ z ∈ B.offDiag, ∑ q ∈ S, W q z.1 z.2 ≤ 0 := by
      intro z hz
      obtain ⟨hb,hc,hne⟩ := Finset.mem_offDiag.mp hz
      exact hn _ (hBA hb) _ (hBA hc) hne
    have hu := card_bucket hp hT (show 0 ≤ 3*D by positivity) hthin hn' (he B hBA)
    have heq : T*(8*s) = D := div_mul_cancel₀ _ (ne_of_gt hds)
    have hv : (B.card : ℝ) ≤ 1 + 24*((S.card : ℝ)+1)^2 := by
      apply le_of_mul_le_mul_right (a := T) _ hT
      calc (B.card : ℝ)*T ≤ T+S.card*(3*D) := hu
        _ ≤ (1+24*((S.card : ℝ)+1)^2)*T := by
            rw [← heq]
            dsimp [s]
            nlinarith [mul_nonneg (le_of_lt hT) (show 0 ≤ (S.card : ℝ) by positivity)]
    exact_mod_cast hv
  have hcov : A ⊆ (P ×ˢ S).biUnion C := by
    intro b hb
    obtain ⟨a,ha,p,hp,h⟩ := hopp b hb
    have hV : 0 ≤ V p a b := by
      have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (hpp p hp).one_le
      exact mul_nonneg (by positivity) (Real.log_nonneg hp1)
    apply Finset.mem_biUnion.mpr
    refine ⟨(a,p), Finset.mem_product.mpr ⟨ha,hp⟩, Finset.mem_filter.mpr ⟨hb,?_⟩⟩
    dsimp only
    apply (div_le_iff₀ hds).2
    dsimp [s]
    nlinarith
  calc A.card ≤ ((P ×ˢ S).biUnion C).card := Finset.card_le_card hcov
    _ ≤ ∑ ap ∈ P ×ˢ S, (C ap).card := Finset.card_biUnion_le
    _ ≤ ∑ _ap ∈ P ×ˢ S, (1+24*(S.card+1)^2) := by
      exact Finset.sum_le_sum (fun ap hap => hbound _ (Finset.mem_product.mp hap).1 _ (Finset.mem_product.mp hap).2)
    _ = (P.card * S.card) * (1+24*(S.card+1)^2) := by simp
    _ ≤ (2*S.card)*(1+24*(S.card+1)^2) := by gcongr
    _ ≤ 50*(S.card+1)^3 := by nlinarith

end Erdos126.Collect5
