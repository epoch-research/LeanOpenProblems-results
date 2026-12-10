import Submission.Height

/-! A finite-set packing argument using congruence levels and a pair of maximal height. -/

namespace Erdos126

/-- If every pair has local weights summing to `uMass`, the endpoints of a diameter
supply two anchors covering the whole set by large local-weight fibers. -/
lemma diameter_card_bound (A P : Finset ℕ) (u : ℕ → ℕ → ℕ → ℝ)
    (hpos : ∀ a ∈ A, 0 < a) (hA : 2 ≤ A.card)
    (hu : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (∑ p ∈ P, u p a b) = uMass a b)
    (hfiber : ∀ H : ℝ, 0 < H → (∀ a ∈ A, ∀ b ∈ A, ht a b ≤ H) →
      ∀ z ∈ A, ∀ p ∈ P, ∀ B : Finset ℕ, B ⊆ A → B.Nonempty →
      (∀ b ∈ B, b ≠ z) → (∀ b ∈ B, H / (4 * (P.card : ℝ)) ≤ u p b z) →
      B.card ≤ 8 * P.card^2) : A.card ≤ 16 * P.card^3 := by
  classical
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp hA
  have hneA : A.Nonempty := ⟨a, ha⟩
  obtain ⟨⟨d,t⟩, hdt, hmax⟩ := Finset.exists_max_image (A ×ˢ A) (fun x => ht x.1 x.2)
    (hneA.product hneA)
  obtain ⟨hd,ht'⟩ := Finset.mem_product.mp hdt
  let H := ht d t
  have hmx : ∀ x ∈ A, ∀ y ∈ A, ht x y ≤ H := fun x hx y hy => hmax (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
  have hH : 0 < H := (ht_pos (hpos a ha) (hpos b hb) hab).trans_le (hmx a ha b hb)
  have hPn : P.Nonempty := by
    by_contra! hem
    have hx := hu a ha b hb hab
    rw [hem, Finset.sum_empty] at hx
    have h1 := ht_pos (hpos a ha) (hpos b hb) hab
    have h2 := half_ht_le_uMass (hpos a ha) (hpos b hb) hab
    linarith
  have hr : 0 < (P.card:ℝ) := by exact_mod_cast hPn.card_pos
  let Z : Finset ℕ := {d,t}
  have hZ : Z ⊆ A := Finset.insert_subset hd (Finset.singleton_subset_iff.mpr ht')
  let G (i : ℕ×ℕ) := A.filter (fun x => x ≠ i.1 ∧ H / (4 * (P.card:ℝ)) ≤ u i.2 x i.1)
  have hs : A ⊆ (Z ×ˢ P).biUnion G := by
    intro x hx
    have hdistant : ∃ z ∈ Z, H/2 ≤ ht x z := by
      have htri : H ≤ ht x d + ht x t := by
        simpa [H, ht_comm d x] using ht_triangle (hpos d hd) (hpos x hx) (hpos t ht')
      by_cases h : H / 2 ≤ ht x d
      · exact ⟨d, by simp [Z], h⟩
      · exact ⟨t, by simp [Z], by linarith⟩
    obtain ⟨z, hz, hh⟩ := hdistant
    have hxz : x ≠ z := by rintro rfl; rw [ht_self] at hh; linarith
    have hU := half_ht_le_uMass (hpos x hx) (hpos z (hZ hz)) hxz
    rw [← hu x hx z (hZ hz) hxz] at hU
    have hex := Finset.exists_le_of_sum_le hPn (f:=fun _ => H/(4*(P.card:ℝ)))
      (g:=fun p => u p x z) (by
        have hh' : H / 4 ≤ ∑ p ∈ P, u p x z := by linarith
        simpa [Finset.sum_const, nsmul_eq_mul, div_mul_eq_div_div, mul_div_cancel₀ _ hr.ne',
          mul_div_cancel_left₀ _ hr.ne'] using hh')
    obtain ⟨p, hp, hxp⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨(z,p), Finset.mem_product.mpr ⟨hz,hp⟩,
      Finset.mem_filter.mpr ⟨hx,hxz,hxp⟩⟩
  have hbnd : ∀ i ∈ Z ×ˢ P, (G i).card ≤ 8 * P.card^2 := by
    rintro ⟨z,p⟩ hip
    obtain ⟨hz,hp⟩ := Finset.mem_product.mp hip
    rcases (G (z,p)).eq_empty_or_nonempty with hem | hne
    · simp [hem]
    · exact hfiber H hH hmx z (hZ hz) p hp _ (Finset.filter_subset ..) hne
        (fun _ hx => (Finset.mem_filter.mp hx).2.1) (fun _ hx => (Finset.mem_filter.mp hx).2.2)
  calc A.card ≤ _ := Finset.card_le_card hs
       _ ≤ _ := Finset.card_biUnion_le_card_mul _ _ _ hbnd
       _ = Z.card * (P.card * (8 * P.card^2)) := by rw [Finset.card_product]; ring
       _ ≤ 2 * (P.card * (8 * P.card^2)) := Nat.mul_le_mul_right _ Finset.card_le_two
       _ = _ := by ring

private def blockSum (B : Finset ℕ) (M : ℕ → ℕ → ℝ) := ∑ a ∈ B, ∑ b ∈ B, M a b

private lemma blockSum_sum {ι : Type*} (B : Finset ℕ) (S : Finset ι) (M : ι → ℕ → ℕ → ℝ) :
    blockSum B (fun a b => ∑ i ∈ S, M i a b) = ∑ i ∈ S, blockSum B (M i) := by
  unfold blockSum
  calc _ = ∑ a ∈ B, ∑ i ∈ S, ∑ b ∈ B, M i a b := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
       _ = _ := Finset.sum_comm

private lemma blockSum_mul (B : Finset ℕ) (M : ℕ → ℕ → ℝ) (v : ℝ) :
    blockSum B (fun a b => M a b * v) = blockSum B M * v := by
  simp only [blockSum, Finset.sum_mul]

/-- A group of neighbors concentrated at a set of congruence levels contributes
quadratic mass at those levels, while all other levels have nonnegative mass. -/
lemma fiber_card_bound (B P : Finset ℕ) (D : ℕ → Finset ℕ) (K : ℕ → ℕ → ℕ → ℕ → ℝ)
    (w : ℕ → ℝ) {p : ℕ} (hp : p ∈ P) {T : Finset ℕ} (hT : T ⊆ D p)
    {H : ℝ} (hH : 0 < H) (hLayers : H/(4*(P.card : ℝ)) ≤ T.card * w p)
    (hCost : ∀ q ∈ P, ((D q).card : ℝ) * w q ≤ 2*H)
    (hnonneg : ∀ q ∈ P, 0 ≤ w q)
    (hdiag : ∀ q ∈ P, ∀ k ∈ D q, ∀ a ∈ B, K q k a a ≤ 1)
    (hoff : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      ∑ q ∈ P, (∑ k ∈ D q, K q k a b)*w q ≤ 0)
    (hpsd : ∀ q ∈ P, ∀ k ∈ D q, 0 ≤ ∑ a ∈ B, ∑ b ∈ B, K q k a b)
    (hsame : ∀ k ∈ T, ∀ a ∈ B, ∀ b ∈ B, K p k a b = 1) :
    B.card ≤ 8 * P.card ^ 2 := by
  classical
  rcases B.eq_empty_or_nonempty with hem | hB
  · simp [hem]
  have hrNat := Finset.card_pos.mpr (show P.Nonempty from ⟨p,hp⟩)
  have hr : 0 < (P.card : ℝ) := by exact_mod_cast hrNat
  have hm : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  let M (a b : ℕ) := ∑ q ∈ P, (∑ k ∈ D q, K q k a b) * w q
  have hdiag' {a} (ha : a ∈ B) : M a a ≤ P.card*(2*H) := by
    calc _ ≤ ∑ q ∈ P, (2*H) := by
            refine Finset.sum_le_sum fun q hq => le_trans ?_ (hCost q hq)
            apply mul_le_mul_of_nonneg_right _ (hnonneg q hq)
            simpa using Finset.sum_le_sum (hdiag q hq · · a ha)
         _ = _ := by simp
  have hU : blockSum B M ≤ B.card * (P.card * (2*H)) := by
    calc _ ≤ ∑ a ∈ B, ∑ b ∈ B, if a = b then P.card*(2*H) else 0 := by
           refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
           by_cases hab : a = b
           · subst b; simpa using hdiag' ha
           · simpa only [if_neg hab] using hoff a ha b hb hab
         _ = _ := by simp
  have hMass : blockSum B M = ∑ q ∈ P, (∑ k ∈ D q, blockSum B (K q k)) * w q := by
    unfold M
    rw [blockSum_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [blockSum_mul, blockSum_sum]
  have hLo : T.card * ((B.card : ℝ)^2) * w p ≤ blockSum B M := by
    rw [hMass]
    apply le_trans _ (Finset.single_le_sum (f:=fun q => (∑ k ∈ D q, blockSum B (K q k))*w q)
      (fun q hq => mul_nonneg (Finset.sum_nonneg (hpsd q hq)) (hnonneg q hq)) hp)
    apply mul_le_mul_of_nonneg_right _ (hnonneg p hp)
    calc _ = ∑ k ∈ T, (B.card : ℝ)^2 := by simp
         _ = ∑ k ∈ T, blockSum B (K p k) := by
             refine Finset.sum_congr rfl fun k hk => ?_
             have heq : blockSum B (K p k) = ∑ a ∈ B, ∑ b ∈ B, (1:ℝ) :=
               Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (hsame k hk a ha))
             simp [heq, sq]
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hT (fun k hk _ => hpsd p hp k hk)
  have h0 := mul_le_mul_of_nonneg_right hLayers (sq_nonneg (B.card:ℝ))
  have h1 : H/(4*(P.card:ℝ)) * (B.card : ℝ)^2 ≤ B.card * (P.card * (2*H)) :=
    h0.trans (by linarith only [hLo.trans hU])
  field_simp [hr.ne'] at h1
  have hFinal : (B.card:ℝ) ≤ 8 * P.card^2 := by
    by_contra! hh
    nlinarith [mul_pos (mul_pos hm hH) (sub_pos.mpr hh)]
  exact_mod_cast hFinal

end Erdos126
