import Submission.D713PackExtractBudget

/-! Under a hereditary budget `M`, deletion costs at most an arbitrarily
small multiple of `(1+M) n^{3/2}`. The order threshold is independent of `M`. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Extract
open Finset SimpleGraph Filter D713.Route
open scoped Classical
noncomputable section

private theorem fraction {η E R L : ℝ} (hp : 0 < η) (he : 0 ≤ E) (hr : 0 ≤ R) (hl : 0 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ δ*E ≤ η ∧ L*Real.sqrt (δ*R) ≤ η := by
  let t := η/(L+1)
  have ht : 0 < t := div_pos hp (by linarith)
  let δ := min (η/(E+1)) (t^2/(R+1))
  have hd : 0 < δ := lt_min (div_pos hp (by linarith)) (div_pos (sq_pos_of_pos ht) (by linarith))
  have h₁ := (le_div_iff₀ (show 0 < E+1 by linarith)).mp (min_le_left (η/(E+1)) (t^2/(R+1)))
  have h₂ := (le_div_iff₀ (show 0 < R+1 by linarith)).mp (min_le_right (η/(E+1)) (t^2/(R+1)))
  change δ*(E+1) ≤ η at h₁; change δ*(R+1) ≤ t^2 at h₂
  have h := Real.sqrt_le_sqrt (show δ*R ≤ t^2 by linarith only [hd,h₂])
  rw [Real.sqrt_sq ht.le] at h
  have ht' : t*(L+1) = η := div_mul_cancel₀ _ (by linarith)
  exact ⟨δ,hd,by linarith only [hd,h₁],by linarith only [ht,ht',mul_le_mul_of_nonneg_left h hl]⟩

private theorem real_prod {a b c d : ℕ} (h : a*b ≤ c*d) : (a:ℝ)*b ≤ (c:ℝ)*d := by exact_mod_cast h

private theorem real_cost {a b c d e : ℕ} (h : a ≤ b + c*d + e) : (a:ℝ) ≤ (b:ℝ) + (c:ℝ)*d + e := by exact_mod_cast h

private theorem active (k : ℕ) (i : Fin (2*k-1+1) ⊕ Fin (2*k-1+1)) : ∃ j, (bookCount k).Adj i j := by
  cases i with
  | inl i => exact ⟨.inr 0,book_flag.mpr (Or.inr (Or.inl rfl))⟩
  | inr i => exact ⟨.inl 0,(book_flag.mpr (Or.inl rfl)).symm⟩

theorem relative_cost (nd : NoDeck) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)), (Gadget.H len).Free G →
      ∀ M : ℝ, 0 ≤ M → Budget G M → ∃ K ≤ G, (bookCount kk).Free K ∧
        volume G ≤ volume K + η*(1+M)*scale n := by
  let J := bookCount kk
  let E : ℝ := J.edgeFinset.card
  let R : ℝ := Fintype.card Role
  let L := (2:ℝ)^(1+1/2:ℝ)
  have he : 0 ≤ E := Nat.cast_nonneg _; have hr : 0 ≤ R := Nat.cast_nonneg _
  have hl : 0 ≤ L := Real.rpow_nonneg (by norm_num) _
  obtain ⟨δ,hδ,hE,hL⟩ := fraction (half_pos hη) he hr hl
  filter_upwards [capped_small nd hδ,eventually_gt_atTop (0:ℕ)] with n small hn
  intro G free M hM bud
  obtain ⟨P,cap,S,inc,K,le,kfree,cost⟩ := capped_remainder J (active kk) G (capacity n)
  have hP := small G free P cap
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hrad := Real.sqrt_pos.mpr hn'
  have hinc : (S.card:ℝ)*capacity n ≤ P.card*R := real_prod inc
  have hsize : (S.card:ℝ) ≤ δ*R*n := by
    apply le_of_mul_le_mul_right (a := Real.sqrt n) _ hrad
    calc _ ≤ (S.card:ℝ)*capacity n := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
         _ ≤ _ := hinc
         _ ≤ _ := mul_le_mul_of_nonneg_right hP hr
         _ = _ := by unfold scale; ring
  have hsqrt := Real.sqrt_le_sqrt hsize
  rw [Real.sqrt_mul (mul_nonneg hδ.le hr)] at hsqrt
  have cutBound := cut_budget G (g := 1/2) (by norm_num) hM (subset_univ S) fun s t _ _ ↦ by
    rw [show (1+1/2:ℝ) = 3/2 by norm_num,pow_scale]; convert! bud s t using 1; congr!
  rw [← Real.sqrt_eq_rpow,card_univ,Fintype.card_fin] at cutBound
  have closs : (cut G univ S:ℝ) ≤ (η/2)*M*scale n := calc
    _ ≤ n*M*L*Real.sqrt S.card := cutBound
    _ ≤ n*M*L*(Real.sqrt (δ*R)*Real.sqrt n) := mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = (L*Real.sqrt (δ*R))*(M*scale n) := by dsimp only [scale]; ring
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hL (mul_nonneg hM (scale_pos hn).le)
  have eloss : E*P.card ≤ (η/2)*scale n := calc
    _ ≤ E*(δ*scale n) := mul_le_mul_of_nonneg_left hP he
    _ = (δ*E)*scale n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hE (scale_pos hn).le
  have cost' : (G.edgeFinset.card:ℝ) ≤ K.edgeFinset.card + E*P.card + cut G univ S := real_cost cost
  refine ⟨K,le,kfree,?_⟩
  rw [volume_eq,volume_eq]; linarith only [cost',eloss,closs]

end
end D713.Pack.Extract
