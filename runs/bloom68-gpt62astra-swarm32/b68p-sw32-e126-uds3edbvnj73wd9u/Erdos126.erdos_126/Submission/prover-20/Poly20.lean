import Submission.Tri20
import Submission.Comb20
import Submission.Opp20
import Submission.Kill8

/-! Cubic bound on the size of a positive clique with pair sums supported on `S`. -/

namespace Erdos126

theorem poly20 (A S : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hpr : ∀ p ∈ S, p.Prime)
    (hsm : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    A.card ≤ 12 * (S.card+1)^3 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  obtain ⟨⟨u,v⟩, huv, hmax⟩ := (A ×ˢ A).exists_max_image (fun z => h20 z.1 z.2) (hA.product hA)
  obtain ⟨hu,hv⟩ := Finset.mem_product.mp huv
  let D := h20 u v
  have hD := h20_pos (hpos _ hu) (hpos _ hv)
  change 0 < D at hD
  have hfull (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A) : h20 x y ≤ D :=
    hmax (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
  let s : ℝ := S.card
  let T : ℝ := D / (4*(s+1))
  have hs : 0 ≤ s := Nat.cast_nonneg S.card
  have hT : 0 < T := by unfold T; positivity
  have hTid : T * (4 * (s+1)) = D := by dsimp [T]; field_simp
  let w (p a b : ℕ) : ℝ := (((a+b).factorization p - (2*a).factorization p : ℕ) : ℝ)*Real.log p
  let P : Finset ℕ := {u,v}
  have hPA : P ⊆ A := by intro x hx; simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl|rfl <;> assumption
  have hPcard : P.card ≤ 2 := by apply (Finset.card_insert_le ..).trans; simp
  let B (z : ℕ × ℕ) := A.filter (fun b => T ≤ w z.2 z.1 b)
  have hcover : A ⊆ P ∪ (P ×ˢ S).biUnion B := by
    intro b hb
    by_cases h : b ∈ P
    · exact Finset.mem_union_left _ h
    apply Finset.mem_union_right
    have hd : ∃ a ∈ P, D ≤ 2 * h20 a b := by
      have hh := h20_triangle (hpos _ hu) (hpos _ hb) (hpos _ hv)
      change D ≤ h20 u b + h20 v b at hh
      rcases le_total (h20 u b) (h20 v b) with ht|ht
      · exact ⟨v, by simp [P], by linarith⟩
      · exact ⟨u, by simp [P], by linarith⟩
    obtain ⟨a, ha, hh⟩ := hd
    have hab : a ≠ b := by rintro rfl; exact h ha
    obtain ⟨p,hp,hl⟩ := largeOpp20 (hpos _ (hPA ha)) (hpos _ hb) hab (hsm a (hPA ha) b hb hab)
    have hw : h20 a b ≤ 2 * s * w p a b := by simpa only [h20, q20, s, w, mul_assoc] using hl
    have h0 : 0 ≤ w p a b := mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    have hTw : T ≤ w p a b := by
      apply (div_le_iff₀ (by positivity : 0 < 4*(s+1))).mpr
      nlinarith only [hh, hw, h0]
    exact Finset.mem_biUnion.mpr ⟨(a,p), Finset.mem_product.mpr ⟨ha,hp⟩, Finset.mem_filter.mpr ⟨hb,hTw⟩⟩
  let K (z : ℕ × ℕ) (p : ℕ) : ℝ :=
    (((Nat.dist z.1 z.2).factorization p : ℝ) - (z.1+z.2).factorization p) * Real.log p
  have hcell (z : ℕ × ℕ) (hz : z ∈ P ×ˢ S) : (B z).card ≤ 1 + 4*S.card*(S.card+1) := by
    obtain ⟨ha,hp⟩ := Finset.mem_product.mp hz
    have hsub : B z ⊆ A := Finset.filter_subset ..
    have hedge (v : ℕ × ℕ) (hv : v ∈ (B z).offDiag) : ∑ q ∈ S, K v q ≤ 0 := by
      obtain ⟨hx,hy,hxy⟩ := Finset.mem_offDiag.mp hv
      exact (dist_sum_strict20 (hpos _ (hsub hx)) (hpos _ (hsub hy)) hxy (hsm _ (hsub hx) _ (hsub hy) hxy)).le
    have hbuck (v : ℕ × ℕ) (hv : v ∈ (B z).offDiag) : T ≤ K v z.2 := by
      obtain ⟨hx,hy,hxy⟩ := Finset.mem_offDiag.mp hv
      exact opp_trans31 (hpr _ hp) (hpos _ (hPA ha)) (hpos _ (hsub hx)) hxy hT
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have henn (q : ℕ) (hq : q ∈ S) (_ : q ≠ z.2) : -((B z).card:ℝ)*D ≤ ∑ v ∈ (B z).offDiag, K v q :=
      energy_excess8 (hpr _ hq) _ hD.le (fun x hx => hpos _ (hsub hx))
        (fun x hx y hy _ => (excess_le_log20 (hpos _ (hsub hx)) (hpos _ (hsub hy))).trans (hfull _ (hsub hx) _ (hsub hy)))
    have ha := aggregate_bucket6 K hp hD.le hT.le hedge hbuck henn
    change ((B z).card:ℝ)*T ≤ T + s*D at ha
    have hcard : ((B z).card:ℝ) ≤ 1 + 4*s*(s+1) := by
      apply (mul_le_mul_iff_of_pos_right hT).mp
      rw [← hTid] at ha
      linarith only [ha]
    dsimp [s] at hcard
    exact_mod_cast hcard
  have hn := (Finset.card_le_card hcover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hsums := (P ×ˢ S).sum_le_card_nsmul _ _ hcell
  simp only [Finset.card_product, smul_eq_mul] at hsums
  calc
    A.card ≤ P.card + P.card*S.card*(1+4*S.card*(S.card+1)) := hn.trans (Nat.add_le_add_left hsums _)
    _ ≤ 2 + 2*S.card*(1+4*S.card*(S.card+1)) := by gcongr
    _ ≤ 12*(S.card+1)^3 := by nlinarith only [Nat.zero_le (S.card^3), Nat.zero_le (S.card^2), Nat.zero_le S.card]

end Erdos126
