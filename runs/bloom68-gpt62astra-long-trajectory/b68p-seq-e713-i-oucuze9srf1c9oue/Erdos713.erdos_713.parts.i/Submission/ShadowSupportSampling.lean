import Submission.ShadowMomentSampling

/-! Sample actual witnesses, not merely endpoint pairs. Dependence between
witnesses of different records is immaterial by linearity of the count. -/
namespace Shadow713.Support
open Finset Function Moment
noncomputable section

open Classical in
/-- Each record has one injectively labelled certificate on `m` vertices.
Fixed colors on the certificate occur with probability `3⁻ᵐ`. -/
theorem sample {A V : Type*} [Fintype V] {m : ℕ} [NeZero m] (S : Finset A)
    (pattern : Fin m → Fin 3) (P : (V → Fin 3) → A → Prop)
    (cert : ∀ a ∈ S, ∃ v : Fin m → V, Injective v ∧
      ∀ c : V → Fin 3, (∀ i, c (v i) = pattern i) → P c a) :
    ∃ c, (S.card : ℝ) / 3^m ≤ (S.filter (P c)).card := by
  have pp (a : A) (ha : a ∈ S) : (1 : ℝ)/3^m ≤ prob (fun c ↦ P c a) := by
    obtain ⟨v,hv,hc⟩ := cert a ha
    let U := univ.image v
    let g := pattern ∘ invFun v
    have hg (i) : g (v i) = pattern i := congrArg pattern (leftInverse_invFun hv i)
    have he : (fun c : V → Fin 3 ↦ ∀ i, c (v i) = pattern i) = fun c ↦ ∀ x ∈ U, c x = g x := by
      ext c; constructor
      · intro h x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; rw [hg]; exact h i
      · intro h i; exact (h _ (mem_image_of_mem _ (mem_univ i))).trans (hg i)
    refine le_trans (le_of_eq ?_) (prob_mono hc)
    rw [he,prob_restrict U (fun x y ↦ y = g x)]
    simp only [prob_eq_value,prod_const]; rw [card_image_of_injective _ hv]; simp
  let Q (c : V → Fin 3) := (S.filter (P c)).card
  have hsum : ∑ c, (Q c : ℝ) = ∑ a ∈ S, ∑ c, bit (P c a) := by
    rw [sum_comm]; apply sum_congr rfl; intro c _; simp [Q,bit]
  have h₁ (a) (ha : a ∈ S) : (Fintype.card (V → Fin 3) : ℝ)/3^m ≤ ∑ c, bit (P c a) := by
    have hp := pp a ha; rw [prob,avg,le_div_iff₀ (by exact_mod_cast Fintype.card_pos)] at hp
    calc _ = (1/3^m)*(Fintype.card (V → Fin 3) : ℝ) := by ring
         _ ≤ _ := hp
  have htot : ∑ _c : V → Fin 3, (S.card : ℝ)/3^m ≤ ∑ c, (Q c : ℝ) := by
    rw [hsum]; refine le_trans ?_ (sum_le_sum h₁); simp only [sum_const,card_univ,nsmul_eq_mul]; exact le_of_eq (by ring)
  obtain ⟨c,_,hc⟩ := exists_le_of_sum_le univ_nonempty htot; exact ⟨c,hc⟩

end
end Shadow713.Support
