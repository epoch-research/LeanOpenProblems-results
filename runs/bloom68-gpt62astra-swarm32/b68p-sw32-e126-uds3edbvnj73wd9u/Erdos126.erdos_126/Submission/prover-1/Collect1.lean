import Submission.Row1

/-! # Summing the signed energy inside the residue classes of two anchors -/

namespace Erdos126

/-- A lower bound on signed energy at the other primes controls any cluster whose
pairwise signed weights at one distinguished prime all exceed a threshold. -/
private theorem cell1 {B S : Finset ℕ} {p : ℕ} {L T : ℝ} (hp : p ∈ S) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hedge : ∀ z ∈ B.offDiag, ∑ q ∈ S, step1 z q ≤ 0)
    (hpedge : ∀ z ∈ B.offDiag, T ≤ step1 z p)
    (henergy : ∀ q ∈ S, q ≠ p → -(B.card : ℝ) * L ≤ ∑ z ∈ B.offDiag, step1 z q) :
    (B.card : ℝ) * T ≤ T + S.card * L := by
  have hall : ∑ q ∈ S, ∑ z ∈ B.offDiag, step1 z q ≤ 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_nonpos hedge
  have hrem := Finset.sum_le_sum (s := S.erase p) (f := fun _ => -(B.card : ℝ) * L)
    (g := fun q => ∑ z ∈ B.offDiag, step1 z q)
    (fun q hq => henergy q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1)
  have hkey := Finset.sum_le_sum hpedge
  simp only [Finset.sum_const, nsmul_eq_mul] at hrem hkey
  rw [← Finset.add_sum_erase S (fun q => ∑ z ∈ B.offDiag, step1 z q) hp] at hall
  have hbr : (S.erase p).card ≤ S.card := Finset.card_le_card (Finset.erase_subset p S)
  have hneg : -(B.card : ℝ) * L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hL
  have hrem' := mul_le_mul_of_nonpos_right (Nat.cast_le.mpr hbr : ((S.erase p).card:ℝ) ≤ S.card) hneg
  by_cases hz : B.card = 0
  · rw [hz]; simp only [Nat.cast_zero, zero_mul]; exact add_nonneg hT (mul_nonneg (Nat.cast_nonneg _) hL)
  have hB : 1 ≤ B.card := Nat.one_le_iff_ne_zero.mpr hz
  have hcard := Nat.mul_le_mul_left B.card hB
  simp only [Nat.mul_one] at hcard
  rw [Finset.offDiag_card, Nat.cast_sub hcard, Nat.cast_mul] at hkey
  have hpos : 0 < (B.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  apply (mul_le_mul_iff_of_pos_left hpos).mp
  nlinarith only [hall, hrem, hkey, hrem']

/-- Reduction of the cubic bound to the single-prime energy estimate. -/
theorem cubic_of_energy1
    (hen : ∀ {B : Finset ℕ} {q : ℕ} {D : ℝ}, q.Prime → Real.log 2 ≤ D →
      (∀ x ∈ B, 0 < x) → (∀ x ∈ B, ∀ y ∈ B, height1 x y ≤ D) →
      -(B.card:ℝ) * (3*D) ≤ ∑ z ∈ B.offDiag, step1 z q)
    {A S : Finset ℕ} (hpos : ∀ x ∈ A, 0 < x) (hpr : ∀ p ∈ S, p.Prime)
    (hs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 26 * (S.card + 1)^3 := by
  classical
  by_cases hsz : 2 ≤ A.card
  swap
  · have h1 : 1 ≤ (S.card + 1)^3 := Nat.succ_le_of_lt (by positivity)
    omega
  obtain ⟨u,hu,v,hv,h2,hUB,hfar⟩ := height1_anchors hpos hsz
  let D := height1 u v
  let P : Finset ℕ := {u,v}
  let k : ℝ := S.card + 1
  let T := D/(4*k)
  have hD : 0 < D := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le h2
  have hk : 0 < k := by dsimp [k]; positivity
  have hk' : (S.card:ℝ) ≤ k := by dsimp [k]; linarith
  have hT : 0 < T := div_pos hD (by positivity)
  have heq : (4*k)*T = D := by dsimp [T]; field_simp
  let B : ℕ × ℕ → Finset ℕ := fun z => A.filter (fun b => T ≤ opp1 z.1 b z.2)
  have hP : P ⊆ A := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact hu
    · simpa [Finset.mem_singleton.mp h] using hv
  have hcov : A ⊆ (P ×ˢ S).biUnion B := by
    intro b hb
    obtain ⟨a,ha,hab,H⟩ := hfar b hb
    have hwe := opp1_sum (hpos _ (hP ha)) (hpos _ hb) hab (hs _ (hP ha) _ hb hab)
    have hbig : D ≤ 4 * ∑ p ∈ S, opp1 a b p := by linarith
    have hSn : S.Nonempty := by
      by_contra! h
      simp only [h,Finset.sum_empty,mul_zero] at hbig
      linarith
    obtain ⟨p,hp,hmax⟩ := S.exists_max_image (opp1 a b) hSn
    have hsum := Finset.sum_le_card_nsmul S _ _ hmax
    simp only [nsmul_eq_mul] at hsum
    have h0 : 0 ≤ opp1 a b p := by unfold opp1; positivity
    have ht : T ≤ opp1 a b p := by
      apply (div_le_iff₀ (by positivity : 0 < 4*k)).2
      nlinarith only [hbig, hsum, mul_le_mul_of_nonneg_right hk' h0]
    exact Finset.mem_biUnion.mpr ⟨(a,p), Finset.mem_product.mpr ⟨ha,hp⟩, Finset.mem_filter.mpr ⟨hb,ht⟩⟩
  let C := 1 + 12 * (S.card + 1)^2
  have hcell : ∀ i ∈ P ×ˢ S, (B i).card ≤ C := by
    intro ⟨a,p⟩ hi
    obtain ⟨ha,hp⟩ := Finset.mem_product.mp hi
    let X := B (a,p)
    have hX : X ⊆ A := Finset.filter_subset ..
    have hXp : ∀ b ∈ X, T ≤ opp1 a b p := fun b hb => (Finset.mem_filter.mp hb).2
    have H := cell1 (B := X) hp (L := 3*D) (by positivity) hT.le (fun z hz => ?_) (fun z hz => ?_) (fun q hq _ => ?_)
    · suffices Hc : (X.card : ℝ) ≤ 1 + 12 * ((S.card:ℝ)+1)^2 by exact_mod_cast Hc
      apply (mul_le_mul_iff_of_pos_right hT).mp
      change (X.card:ℝ)*T ≤ (1+12*k^2)*T
      calc
        _ ≤ T + S.card*(3*D) := H
        _ ≤ T + k*(3*D) := by gcongr
        _ = _ := by rw [← heq]; ring
    · obtain ⟨h₁,h₂,hne⟩ := Finset.mem_offDiag.mp hz
      exact step1_nonpos hne (hs _ (hX h₁) _ (hX h₂) hne)
    · obtain ⟨h₁,h₂,hne⟩ := Finset.mem_offDiag.mp hz
      exact opp1_trans (hpr p hp) (hpos a (hP ha)) (hpos _ (hX h₁)) hne hT (hXp _ h₁) (hXp _ h₂)
    · exact hen (hpr q hq) h2 (fun x hx => hpos x (hX hx)) (fun x hx y hy => hUB x (hX hx) y (hX hy))
  have hPcard : P.card ≤ 2 := by simpa [P] using Finset.card_insert_le u ({v}:Finset ℕ)
  calc
    A.card ≤ ((P ×ˢ S).biUnion B).card := Finset.card_le_card hcov
    _ ≤ ∑ i ∈ P ×ˢ S, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ P ×ˢ S, C := Finset.sum_le_sum hcell
    _ = P.card*S.card*C := by simp
    _ ≤ 2*(S.card+1)*C := by gcongr <;> omega
    _ ≤ _ := by dsimp [C]; nlinarith

end Erdos126
