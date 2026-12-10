import FormalConjecturesUtil

/-! Counting lower deviations of the number of specified letters on a finite set. -/

open Finset

namespace Erdos138.Sparse

variable {β : Type*} [Fintype β] [DecidableEq β]

private lemma rare_moment {q : ℕ} (hq : 1 ≤ q) (v : Fin q) (T : Finset β) :
    (∑ σ : β → Fin q, ((2 : ℝ)⁻¹)^((T.filter fun b => σ b = v).card)) =
      (Fintype.card (β → Fin q) : ℝ) * (1 - 1/(2*(q:ℝ)))^T.card := by
  classical
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  let w : β → Fin q → ℝ := fun b i => if b ∈ T then (if i = v then 2⁻¹ else 1) else 1
  have hprod (σ : β → Fin q) : (∏ b, w b (σ b)) =
      ((2 : ℝ)⁻¹)^((T.filter fun b => σ b = v).card) := by
    dsimp [w]
    rw [Fintype.prod_ite_mem, ← Finset.prod_filter, Finset.prod_const]
  have hsum (b : β) : (∑ i, w b i) = (q:ℝ) * (if b ∈ T then 1 - 1/(2*(q:ℝ)) else 1) := by
    by_cases hb : b ∈ T
    · simp only [w, hb, if_true]
      have he (i : Fin q) : (if i = v then (2:ℝ)⁻¹ else 1) =
          1 - (if i = v then (2:ℝ)⁻¹ else 0) := by split_ifs <;> norm_num
      simp only [he, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      field_simp [hq0]
    · simp [w, hb]
  calc
    _ = ∑ σ : β → Fin q, ∏ b, w b (σ b) := by simp only [hprod]
    _ = ∏ b, ∑ i, w b i := (Fintype.prod_sum w).symm
    _ = _ := by
      simp only [hsum, Finset.prod_mul_distrib, Fintype.prod_ite_mem, Finset.prod_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-- Uniform finite count: except for an exponentially small proportion of functions, at least
`|T| / (4 q)` members of `T` are sent to the specified letter `v`. -/
theorem rare_deviation {q : ℕ} (hq : 1 ≤ q) (v : Fin q) (T : Finset β) :
    ((Finset.univ.filter (fun σ : β → Fin q =>
      ((T.filter fun b => σ b = v).card : ℝ) < (T.card:ℝ) / (4*(q:ℝ)))).card : ℝ) ≤
      (Fintype.card (β → Fin q) : ℝ) * Real.exp (-(T.card:ℝ) / (4*(q:ℝ))) := by
  classical
  let n (σ : β → Fin q) := (T.filter fun b => σ b = v).card
  let θ : ℝ := (T.card : ℝ) / (4*(q:ℝ))
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : 0 < (q:ℝ) := by linarith
  have hbase : Real.exp (-1) ≤ (2:ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  have hind (σ : β → Fin q) : (if (n σ:ℝ) < θ then (1:ℝ) else 0) ≤
      Real.exp θ * ((2:ℝ)⁻¹)^(n σ) := by
    split_ifs with h
    · calc
        1 ≤ Real.exp (θ + (n σ:ℝ) * (-1)) := Real.one_le_exp (by linarith)
        _ = Real.exp θ * Real.exp (-1) ^ (n σ) := by rw [Real.exp_add, Real.exp_nat_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.exp_pos _).le hbase _) (Real.exp_pos _).le
    · positivity
  have hθ : (0:ℝ) ≤ 1 - 1/(2*(q:ℝ)) := by
    apply sub_nonneg.mpr; apply (div_le_iff₀ (by positivity : 0<(2:ℝ)*q)).mpr; linarith
  have hpow : (1 - 1/(2*(q:ℝ)))^T.card ≤ Real.exp ((T.card:ℝ)*(-(1/(2*(q:ℝ))))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hθ (Real.one_sub_le_exp_neg _) _
  calc
    _ = ∑ σ : β → Fin q, (if (n σ:ℝ) < θ then (1:ℝ) else 0) := by
      rw [← Finset.sum_filter]; simp [n, θ]
    _ ≤ ∑ σ : β → Fin q, Real.exp θ * ((2:ℝ)⁻¹)^(n σ) :=
      Finset.sum_le_sum fun σ _ => hind σ
    _ = (Fintype.card (β → Fin q) : ℝ) * (Real.exp θ * (1 - 1/(2*(q:ℝ)))^T.card) := by
      rw [← Finset.mul_sum]; dsimp [n]; rw [rare_moment hq v T]; ring
    _ ≤ (Fintype.card (β → Fin q) : ℝ) * (Real.exp θ *
        Real.exp ((T.card:ℝ)*(-(1/(2*(q:ℝ)))))) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 2; dsimp [θ]; ring

/-- A family of local tests, imposed simultaneously. `A` contains at least half of all
choices of the rare bit and gives both bit values often on every member of `F`. -/
theorem sparse_localFamily {q L : ℕ} (hq : 2 ≤ q) (F : Finset (Finset β))
    (hF : ∀ S ∈ F, L ≤ S.card)
    (hsmall : 2 * (F.card:ℝ) * (2:ℝ)^(-(L:ℝ)/(4*(q:ℝ))) ≤ 1/2) :
    ∃ A : Finset (β → Fin q), Fintype.card (β → Fin q) ≤ 2*A.card ∧
      ∀ σ ∈ A, ∀ S ∈ F, ∀ b : Bool,
        S.card ≤ 16*q*(S.filter fun x => decide ((σ x).val = 0) = b).card := by
  classical
  let z (b : Bool) : Fin q := if b then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let G := F ×ˢ (Finset.univ : Finset Bool)
  let D (e : Finset β × Bool) := Finset.univ.filter (fun σ : β → Fin q =>
    ((e.1.filter fun x => σ x = z e.2).card:ℝ) < (e.1.card:ℝ) / (4*(q:ℝ)))
  let bad := G.biUnion D
  let N := Fintype.card (β → Fin q)
  let bound := (2:ℝ)^(-(L:ℝ)/(4*(q:ℝ)))
  have hqpos : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hbase : Real.exp (-(L:ℝ)/(4*(q:ℝ))) ≤ bound := by
    rw [show bound = Real.exp (Real.log 2 * (-(L:ℝ)/(4*(q:ℝ)))) by
      exact Real.rpow_def_of_pos (by norm_num) _, Real.exp_le_exp]
    have h := mul_le_mul_of_nonpos_right (show Real.log 2 ≤ 1 by
      linarith [Real.log_two_lt_d9]) (show -(L:ℝ)/(4*(q:ℝ)) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
    linarith
  have hD (e) (he : e ∈ G) : ((D e).card : ℝ) ≤ N * bound := by
    rcases e with ⟨S,b⟩
    have hSL := hF S (Finset.mem_product.mp he).1
    apply (rare_deviation (by omega : 1 ≤ q) (z b) S).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans (Real.exp_le_exp.mpr ?_) hbase
    gcongr
  have hbad : (bad.card : ℝ) ≤ N * (2*(F.card:ℝ)*bound) := by
    calc
      _ ≤ ((∑ e ∈ G, (D e).card : ℕ):ℝ) := by exact_mod_cast Finset.card_biUnion_le (s := G) (t := D)
      _ = ∑ e ∈ G, ((D e).card:ℝ) := Nat.cast_sum ..
      _ ≤ ∑ _e ∈ G, (N:ℝ) * bound := Finset.sum_le_sum hD
      _ = _ := by simp [G]; ring
  have hhalfR : (2:ℝ)*(bad.card:ℝ) ≤ (N:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (N:ℝ) by positivity)
    dsimp [bound] at hbad
    linarith
  have hhalfN : 2*bad.card ≤ N := by exact_mod_cast hhalfR
  refine ⟨badᶜ, ?_, ?_⟩
  · have hc := Finset.card_compl_add_card bad
    change N ≤ 2*badᶜ.card
    change badᶜ.card + bad.card = N at hc
    omega
  · intro σ hσ S hS b
    have hnot : σ ∉ D (S,b) := by
      intro h
      exact Finset.mem_compl.mp hσ (Finset.mem_biUnion.mpr ⟨(S,b),
        Finset.mem_product.mpr ⟨hS, Finset.mem_univ _⟩, h⟩)
    have hr : (S.card:ℝ) / (4*(q:ℝ)) ≤ ((S.filter fun x => σ x = z b).card:ℝ) := by
      simpa [D] using hnot
    have hl : S.card ≤ 4*q*(S.filter fun x => σ x = z b).card := by
      have he := (div_le_iff₀ (by positivity : 0<(4:ℝ)*q)).mp hr
      rw [mul_comm] at he
      exact_mod_cast he
    apply hl.trans
    gcongr
    · norm_num
    intro he; rw [he]; cases b <;> simp [z]

end Erdos138.Sparse
