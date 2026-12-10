import Submission.Heights8
import Submission.Kill8

/-! # A polynomial bound on a set with restricted prime factors of pair sums -/

namespace Erdos126

/-- Points in a deep residue class opposite `a` agree with each other to the given depth,
and their sum has exactly the ordinary valuation of `2*a`. -/
private lemma common_depth {p k a b c : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hne : b ≠ c) (hk : (2*a).factorization p < k)
    (h₁ : p^k ∣ a+b) (h₂ : p^k ∣ a+c) :
    k ≤ (Nat.dist b c).factorization p ∧ (b+c).factorization p = (2*a).factorization p := by
  constructor
  · apply (hp.pow_dvd_iff_le_factorization (Nat.dist_pos_of_ne hne).ne').mp
    rcases le_total b c with h|h
    · rw [Nat.dist_eq_sub_of_le h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₂ h₁
    · rw [Nat.dist_eq_sub_of_le_right h]
      simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₁ h₂
  · have hsum : p^k ∣ 2*a + (b+c) := by
      simpa only [show 2*a + (b+c) = (a+b)+(a+c) by ring] using dvd_add h₁ h₂
    have hiff (j : ℕ) (hj : j ≤ k) : j ≤ (b+c).factorization p ↔ j ≤ (2*a).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization (by positivity : b+c ≠ 0),
        ← hp.pow_dvd_iff_le_factorization (by positivity : 2*a ≠ 0)]
      have hd := (pow_dvd_pow p hj).trans hsum
      exact ⟨fun h => (Nat.dvd_add_iff_left h).mpr hd, fun h => (Nat.dvd_add_iff_right h).mpr hd⟩
    have hlo := (hiff _ hk.le).2 le_rfl
    have hhi := (hiff ((2*a).factorization p + 1) hk).not.mpr (Nat.not_succ_le_self _)
    omega

private noncomputable abbrev E (z : ℕ × ℕ) (p : ℕ) : ℝ :=
  (((Nat.dist z.1 z.2).factorization p : ℝ) - (z.1+z.2).factorization p) * Real.log p

private lemma common_excess {p a b c : ℕ} {T : ℝ}
    (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hne : b ≠ c) (hT : 0 < T)
    (h₁ : T ≤ excess8 p a b) (h₂ : T ≤ excess8 p a c) : T ≤ E (b,c) p := by
  unfold excess8 at h₁ h₂
  let k := min ((a+b).factorization p) ((a+c).factorization p)
  have hk' : T ≤ (k - (2*a).factorization p : ℕ) * Real.log p := by
    dsimp only [k]
    rcases le_total ((a+b).factorization p) ((a+c).factorization p) with h|h
    · simpa only [min_eq_left h] using h₁
    · simpa only [min_eq_right h] using h₂
  have hk : (2*a).factorization p < k := by
    by_contra! h
    simp only [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul] at hk'
    linarith
  obtain ⟨hd, hs⟩ := common_depth (c := c) hp ha hb hne hk
    ((hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_left _ _))
    ((hp.pow_dvd_iff_le_factorization (by omega)).2 (min_le_right _ _))
  refine hk'.trans ?_
  dsimp only [E]
  rw [hs, Nat.cast_sub hk.le]
  gcongr

/-- A shared prime whose energy is at least `T` on every pair can be balanced only by
the negative energy available at the other primes. -/
private lemma bucket8 {B S : Finset ℕ} {p : ℕ} {L T : ℝ} (hp : p ∈ S) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hedge : ∀ z ∈ B.offDiag, ∑ q ∈ S, E z q ≤ 0)
    (hpedge : ∀ z ∈ B.offDiag, T ≤ E z p)
    (hen : ∀ q ∈ S, -(B.card : ℝ) * L ≤ ∑ z ∈ B.offDiag, E z q) :
    (B.card : ℝ) * T ≤ T + S.card * L := by
  classical
  have hall : ∑ q ∈ S, ∑ z ∈ B.offDiag, E z q ≤ 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_nonpos hedge
  have hrem := Finset.sum_le_sum (s := S.erase p) (f := fun _ ↦ -(B.card : ℝ) * L)
    (g := fun q ↦ ∑ z ∈ B.offDiag, E z q) (fun q hq ↦ hen q (Finset.mem_erase.mp hq).2)
  have hkey := Finset.sum_le_sum hpedge
  simp only [Finset.sum_const, nsmul_eq_mul] at hrem hkey
  rw [← Finset.add_sum_erase S (fun q ↦ ∑ z ∈ B.offDiag, E z q) hp] at hall
  have hbr : (S.erase p).card ≤ S.card := Finset.card_erase_le
  have hneg : -(B.card : ℝ) * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hL
  have hrem' := mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hbr : ((S.erase p).card:ℝ) ≤ S.card) hneg
  by_cases hz : B.card = 0
  · rw [hz]; simp only [Nat.cast_zero, zero_mul]; exact add_nonneg hT (mul_nonneg (Nat.cast_nonneg _) hL)
  rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul] at hkey
  have hpos : 0 < (B.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  nlinarith only [hall, hrem, hkey, hrem']

/-- Cubic clique bound. -/
theorem poly8 (A S : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hpr : ∀ p ∈ S, p.Prime)
    (hsmooth : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) : A.card ≤ 10*(S.card+1)^3 := by
  classical
  by_cases hn : 2 ≤ A.card
  swap
  · have h : 0 < (S.card+1)^3 := by positivity
    omega
  obtain ⟨x,hx,y,hy,hD,hlim,hpivot⟩ := hsum8_pivots hpos hn
  let D := hsum8 x y
  let P : Finset ℕ := {x,y}
  have hPA : P ⊆ A := by dsimp only [P]; grind
  have hS : 0 < S.card := by
    obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hn
    have h1 := hpos _ hu; have h2 := hpos _ hv
    exact Finset.card_pos.mpr ((Nat.nonempty_primeFactors.mpr (show 1 < u+v by omega)).mono (hsmooth _ hu _ hv huv))
  have hsR : 0 < (S.card : ℝ) := by exact_mod_cast hS
  let T := D / (4 * S.card)
  have hT : 0 < T := div_pos hD (by positivity)
  have hTval : T * (4*S.card) = D := div_mul_cancel₀ D (by positivity)
  let B (i : ℕ × ℕ) := A.filter (fun b => T ≤ excess8 i.2 i.1 b)
  let I := P ×ˢ S
  have hcover : A ⊆ I.biUnion B := by
    intro b hb
    obtain ⟨a,ha,hne,hfar⟩ := hpivot b hb
    obtain ⟨p,hp,hh⟩ := exists_p_excess8 (hpos _ (hPA ha)) (hpos _ hb) hne (hsmooth _ (hPA ha) _ hb hne)
    apply Finset.mem_biUnion.mpr
    refine ⟨(a,p), Finset.mem_product.mpr ⟨ha,hp⟩, Finset.mem_filter.mpr ⟨hb,?_⟩⟩
    dsimp only [T,D]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hcell (i : ℕ×ℕ) (hi : i ∈ I) : (B i).card ≤ 1 + 4*S.card^2 := by
    rcases i with ⟨a,p⟩
    obtain ⟨ha,hp⟩ := Finset.mem_product.mp hi
    set C := B (a,p)
    have hCA : C ⊆ A := Finset.filter_subset ..
    have hCpos (b : ℕ) (hb : b ∈ C) := hpos b (hCA hb)
    have heq := bucket8 (B := C) hp (show 0 ≤ D from hD.le) hT.le ?_ ?_ ?_
    · have hcard' : (C.card : ℝ) ≤ 1+4*(S.card:ℝ)^2 := by
        apply (mul_le_mul_iff_of_pos_right hT).mp
        calc (C.card : ℝ) * T ≤ T + S.card * D := heq
             _ = _ := by rw [← hTval]; ring
      exact_mod_cast hcard'
    · rintro ⟨b,c⟩ hbc
      obtain ⟨hb,hc,hne⟩ := Finset.mem_offDiag.mp hbc
      exact valdiff_le (hCpos _ hb) (hCpos _ hc) hne (hsmooth _ (hCA hb) _ (hCA hc) hne)
    · rintro ⟨b,c⟩ hbc
      obtain ⟨hb,hc,hne⟩ := Finset.mem_offDiag.mp hbc
      exact common_excess (hpr _ hp) (hpos _ (hPA ha)) (hCpos _ hb) hne hT
        ((Finset.mem_filter.mp hb).2) ((Finset.mem_filter.mp hc).2)
    · intro q hq
      exact energy_excess8 (hpr _ hq) C hD.le hCpos (fun b hb c hc hne =>
        (excess8_le_hsum q b c (hCpos _ hb)).trans (hlim _ (hCA hb) _ (hCA hc) hne))
  have hpc : P.card ≤ 2 := by simpa [P] using Finset.card_insert_le x ({y} : Finset ℕ)
  calc A.card ≤ (I.biUnion B).card := Finset.card_le_card hcover
    _ ≤ ∑ i ∈ I, (B i).card := Finset.card_biUnion_le
    _ ≤ I.card*(1+4*S.card^2) := by simpa using Finset.sum_le_sum hcell
    _ ≤ (2*S.card)*(1+4*S.card^2) := by dsimp only [I]; rw [Finset.card_product]; gcongr
    _ ≤ _ := by nlinarith

end Erdos126
