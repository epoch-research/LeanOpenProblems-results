import Submission.E773.PieceGrowth
import Submission.E773.Horizontal

/-! Finite packing and arc lists for thin horizontal slices of additive-difference pieces. -/
namespace E773
noncomputable section
open scoped Pointwise

/-- The time--frequency residual as an additive observation. -/
def residual (q : ℤ) (α : T) : Plane →+ T where
  toFun z := q • z.2 - z.1 • α
  map_zero' := by simp
  map_add' := by intro x y; simp [add_zsmul]; abel

@[simp] theorem residual_apply (q : ℤ) (α : T) (z : Plane) :
    residual q α z = q • z.2 - z.1 • α := rfl

namespace Piece
variable {N K : ℕ} (X : Piece N K)

/-- Inclusive endpoints. -/
theorem packing (hN : 0 < N) {m n L : ℕ} {a : ℤ} {Y : Finset Plane}
    (hY : Y ⊆ X.layer m n) (hT : ∀ z ∈ Y, a ≤ z.1 ∧ z.1 ≤ a + L) :
    Y.card ≤ K^(m+n+3) * (L+1) := by
  have hsum : Y + X.pts ⊆ X.layer (m+1) n := by
    simpa only [X.layer_add, Nat.add_zero] using Finset.add_subset_add hY X.pts_subset_layer
  apply Nat.le_of_mul_le_mul_right (c := N) _ hN
  calc
    Y.card * N ≤ Y.card * (K * timeCard X.pts) := Nat.mul_le_mul_left _ X.times
    _ = K * (Y.card * timeCard X.pts) := by ring
    _ ≤ K * ((L+1) * (Y+X.pts).card) := Nat.mul_le_mul_left _ (timeCard_packing_mul _ _ L a hT)
    _ ≤ K * ((L+1) * (X.layer (m+1) n).card) := by gcongr
    _ ≤ K * ((L+1) * (K^((m+1)+n) * X.pts.card)) := by gcongr; exact X.layer_card_le hN _ _
    _ ≤ K * ((L+1) * (K^((m+1)+n) * (K*N))) := by gcongr; exact X.size
    _ = K^(m+n+3) * (L+1) * N := by rw [show m+1+n = m+n+1 by omega, pow_add, pow_add]; ring

private lemma exists_sep {Y : Finset Plane} (ρ : Plane → T) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C ⊆ Y, (∀ u ∈ C, ∀ v ∈ C, u ≠ v → δ < ‖ρ u - ρ v‖) ∧
      ∀ y ∈ Y, ∃ c ∈ C, ‖ρ y - ρ c‖ ≤ δ := by
  classical
  let good (C : Finset Plane) := ∀ u ∈ C, ∀ v ∈ C, u ≠ v → δ < ‖ρ u - ρ v‖
  let Cands := Y.powerset.filter good
  have hn : Cands.Nonempty := ⟨∅, by simp [Cands, good]⟩
  obtain ⟨C,hC,hmax⟩ := Cands.exists_max_image Finset.card hn
  have hG := (Finset.mem_filter.mp hC).2
  have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
  refine ⟨C,hsub,hG,?_⟩
  intro y hy
  by_contra! hbad
  have hnC : y ∉ C := by intro h; exact (not_lt_of_ge hδ) (by simpa using (hbad _ h))
  have hins : insert y C ∈ Cands := by
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hy hsub),?_⟩
    intro a ha b hb hnab
    rcases Finset.mem_insert.mp ha with hy|hac
    · subst a
      rcases Finset.mem_insert.mp hb with hyb|hbc
      · exact (hnab hyb.symm).elim
      · exact hbad b hbc
    · rcases Finset.mem_insert.mp hb with hyb|hbc
      · subst b; rw [norm_sub_rev]; exact hbad a hac
      · exact hG a hac b hbc hnab
  have h := hmax _ hins
  rw [Finset.card_insert_of_notMem hnC] at h
  omega

theorem listCoverRaw (hN : 0 < N) {m n r s LS LY : ℕ} {aS aY : ℤ}
    {S Y : Finset Plane} (hS : S ⊆ X.layer m n) (hY : Y ⊆ X.layer r s)
    (htS : ∀ z ∈ S, aS ≤ z.1 ∧ z.1 ≤ aS + LS)
    (htY : ∀ z ∈ Y, aY ≤ z.1 ∧ z.1 ≤ aY + LY)
    (ρ : Plane →+ T) (b : T) {E : ℝ} (hE : 0 ≤ E) (hr : ∀ z ∈ S, ‖ρ z - b‖ ≤ E) :
    ∃ C ⊆ Y, C.card * S.card ≤ K^((m+r)+(n+s)+3) * ((LS+LY)+1) ∧
      ∀ y ∈ Y, ∃ c ∈ C, ‖ρ y - ρ c‖ ≤ 2*E := by
  obtain ⟨C,hCY,hsep,hcover⟩ := exists_sep (Y := Y) (ρ : Plane → T) (2*E) (by positivity)
  refine ⟨C,hCY,?_,hcover⟩
  have hSC : S+C ⊆ X.layer (m+r) (n+s) := by
    simpa only [X.layer_add] using Finset.add_subset_add hS (hCY.trans hY)
  have htime : ∀ z ∈ S+C, aS+aY ≤ z.1 ∧ z.1 ≤ aS+aY+(LS+LY : ℕ) := by
    intro z hz
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hz
    have h₁ := htS _ hu; have h₂ := htY _ (hCY hv)
    change _ ≤ u.1+v.1 ∧ u.1+v.1 ≤ _
    omega
  have hcard : (C ×ˢ S).card ≤ (S+C).card := by
    refine Finset.card_le_card_of_injOn (fun p : Plane × Plane => p.2+p.1) ?_ ?_
    · intro p hp; obtain ⟨hc,hs⟩ := Finset.mem_product.mp hp; exact Finset.add_mem_add hs hc
    · rintro ⟨c₁,s₁⟩ h₁ ⟨c₂,s₂⟩ h₂ heq
      obtain ⟨hc₁,hs₁⟩ := Finset.mem_product.mp h₁
      obtain ⟨hc₂,hs₂⟩ := Finset.mem_product.mp h₂
      change s₁+c₁=s₂+c₂ at heq
      have heqr : ρ s₁ + ρ c₁ = ρ s₂ + ρ c₂ := by simpa using congrArg ρ heq
      have hcc : c₁=c₂ := by
        by_contra hne
        have hbig := hsep c₁ hc₁ c₂ hc₂ hne
        have he : ρ c₁ - ρ c₂ = (ρ s₂ - b) - (ρ s₁ - b) := by linear_combination (norm := abel) heqr
        have hsmall := norm_sub_le (ρ s₂ - b) (ρ s₁ - b)
        rw [he] at hbig; linarith [hr _ hs₁, hr _ hs₂]
      subst c₂; exact Prod.ext rfl (add_right_cancel heq)
  simpa only [Finset.card_product] using hcard.trans (X.packing hN hSC htime)

/-- Polynomial bound on any one time fiber of a bounded layer. -/
theorem packing_fiber (hN : 0 < N) {m n : ℕ} {a : ℤ} {Y : Finset Plane}
    (hY : Y ⊆ X.layer m n) (htY : ∀ z ∈ Y, z.1 = a) :
    Y.card ≤ K^(m+n+3) := by
  simpa using (X.packing hN (a := a) (L := 0) hY (by
    intro z hz
    simp [htY z hz]))

/-- A scale-independent finite list for any horizontal interval. Widths and
    density may have different polynomial losses. The arc centers are themselves
    residuals of points in the slice. -/
theorem listCover (hN : 0 < N) {m n r s B D F L : ℕ} (hL : 0 < L)
    {aS aY : ℤ} {S Y : Finset Plane} (hS : S ⊆ X.layer m n) (hY : Y ⊆ X.layer r s)
    (htS : ∀ z ∈ S, aS ≤ z.1 ∧ z.1 ≤ aS + (B*L : ℕ))
    (htY : ∀ z ∈ Y, aY ≤ z.1 ∧ z.1 ≤ aY + (D*L : ℕ))
    (hd : L ≤ F * timeCard S)
    (ρ : Plane →+ T) (b : T) {E : ℝ} (hE : 0 ≤ E) (hr : ∀ z ∈ S, ‖ρ z - b‖ ≤ E) :
    ∃ C ⊆ Y, C.card ≤ K^((m+r)+(n+s)+3) * F * (B+D+1) ∧
      ∀ y ∈ Y, ∃ c ∈ C, ‖ρ y - ρ c‖ ≤ 2*E := by
  obtain ⟨C,hCY,hcard,hcov⟩ := X.listCoverRaw hN hS hY htS htY ρ b hE hr
  refine ⟨C,hCY,?_,hcov⟩
  apply Nat.le_of_mul_le_mul_right (c := L) _ hL
  calc
    C.card * L ≤ C.card * (F * S.card) := by
      exact Nat.mul_le_mul_left _ (hd.trans (Nat.mul_le_mul_left _ (timeCard_le_card S)))
    _ = (C.card * S.card) * F := by ring
    _ ≤ K^((m+r)+(n+s)+3) * (B*L+D*L+1) * F := Nat.mul_le_mul_right _ hcard
    _ ≤ K^((m+r)+(n+s)+3) * (B*L+D*L+L) * F := by gcongr; omega
    _ = K^((m+r)+(n+s)+3) * F * (B+D+1) * L := by ring

/-- Apply the list rule using the standard centered `cloud` predicate. The
    target interval can be centered anywhere, with its width enlarged by `D`. -/
theorem listCover_cloud (hN : 0 < N) {m n r s P L B Q D : ℕ} (hL : 0 < L)
    {α b : T} (hc : cloud P L B Q α b (X.layer m n))
    {Y : Finset Plane} (hY : Y ⊆ X.layer r s) {a : ℤ}
    (htY : ∀ z ∈ Y, a ≤ z.1 ∧ z.1 ≤ a + (D*L : ℕ)) :
    ∃ C ⊆ Y, C.card ≤ K^((m+r)+(n+s)+3) * B * (2*B+D+1) ∧
      ∀ y ∈ Y, ∃ c ∈ C, ‖residual (Q:ℤ) α y - residual (Q:ℤ) α c‖ ≤ 2*((B:ℝ)/P) := by
  obtain ⟨S,hS,hd,hr⟩ := hc
  apply X.listCover hN hL hS hY (aS := -((B*L:ℕ):ℤ)) _ htY hd (residual (Q:ℤ) α) b
    (by positivity) (fun z hz => (hr z hz).2)
  intro z hz
  have ht := abs_le.mp (hr z hz).1
  rw [Nat.mul_assoc 2 B L]
  omega

end Piece
end
end E773
