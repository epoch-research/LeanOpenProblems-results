import Submission.Proof.CostMask2
import Submission.Proof.Left22

/-! # A common cheap mask palette for all true funded rows

The mask weights are the actual unequal-rate product law. Each row may choose its own
funded word. The selected palette is common to all rows and all its masks meet the
price gate. No density, independence of rows, or thinning of the edge set is used.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.NaturalPalette16
open Finset
open scoped Classical

section Sample
variable {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]

omit [DecidableEq σ] in
/-- Under any nonnegative normalized sampling law a single sample detects at least
`γ` of the current query pool, if every query has detection probability at least `γ`. -/
private theorem greedy_step (X : Finset ι) (S : Finset σ) (F : σ → Finset ι)
    (weight : σ → ℝ) (γ : ℝ) (hS : S.Nonempty) (hw : ∀ s ∈ S, 0 ≤ weight s)
    (hsum : ∑ s ∈ S, weight s = 1)
    (hdetect : ∀ i ∈ X, γ ≤ ∑ s ∈ S, if i ∈ F s then weight s else 0) :
    ∃ s ∈ S, ((X \ F s).card : ℝ) ≤ (1-γ)*X.card := by
  obtain ⟨s, hs, hmax⟩ := S.exists_max_image (fun s ↦ (X ∩ F s).card) hS
  have hsum' : (X.card:ℝ)*γ ≤ ∑ t ∈ S, ((X ∩ F t).card:ℝ)*weight t := by
    calc
      _ = ∑ _i ∈ X, γ := by simp
      _ ≤ ∑ i ∈ X, ∑ t ∈ S, if i ∈ F t then weight t else 0 := sum_le_sum hdetect
      _ = _ := by rw [sum_comm]; simp [sum_ite_mem]
  have hupper := calc
    ∑ t ∈ S, ((X ∩ F t).card:ℝ)*weight t ≤
        ∑ t ∈ S, ((X ∩ F s).card:ℝ)*weight t := by
      apply sum_le_sum
      intro t ht
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hmax t ht)) (hw t ht)
    _ = ((X ∩ F s).card:ℝ) := by rw [← mul_sum, hsum, mul_one]
  have hr : ((X \ F s).card:ℝ) + (X ∩ F s).card = X.card := by
    exact_mod_cast card_sdiff_add_card_inter X (F s)
  exact ⟨s, hs, by nlinarith [hsum'.trans hupper]⟩

/-- Greedily choosing `k` samples leaves at most `(1-γ)^k` of all queries undetected.
A sample may be chosen repeatedly, so the palette as a set may have fewer than `k` members. -/
private theorem palette_residual (X : Finset ι) (S : Finset σ) (F : σ → Finset ι)
    (weight : σ → ℝ) (γ : ℝ) (hγ : γ ≤ 1) (hS : S.Nonempty)
    (hw : ∀ s ∈ S, 0 ≤ weight s) (hsum : ∑ s ∈ S, weight s = 1)
    (hdetect : ∀ i ∈ X, γ ≤ ∑ s ∈ S, if i ∈ F s then weight s else 0) (k : ℕ) :
    ∃ P ⊆ S, P.card ≤ k ∧ ((X \ P.biUnion F).card:ℝ) ≤ (1-γ)^k*X.card := by
  induction k with
  | zero => exact ⟨∅, empty_subset S, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨P, hP, hcard, hrem⟩ := ih
    obtain ⟨s, hs, hstep⟩ := greedy_step (X \ P.biUnion F) S F weight γ hS hw hsum
      (fun _ hi ↦ hdetect _ (sdiff_subset hi))
    refine ⟨insert s P, insert_subset hs hP, (card_insert_le s P).trans (by omega), ?_⟩
    have heq : X \ (insert s P).biUnion F = (X \ P.biUnion F) \ F s := by
      ext i; simp; tauto
    rw [heq, pow_succ]
    exact hstep.trans (by nlinarith only [mul_le_mul_of_nonneg_left hrem (sub_nonneg.mpr hγ)])

/-- The whole query set is captured by one common palette. -/
private theorem palette_cover (X : Finset ι) (S : Finset σ) (F : σ → Finset ι)
    (weight : σ → ℝ) (γ : ℝ) (hγ : γ ≤ 1) (hS : S.Nonempty)
    (hw : ∀ s ∈ S, 0 ≤ weight s) (hsum : ∑ s ∈ S, weight s = 1)
    (hdetect : ∀ i ∈ X, γ ≤ ∑ s ∈ S, if i ∈ F s then weight s else 0) (k : ℕ)
    (hk : (1-γ)^k*X.card < 1) :
    ∃ P ⊆ S, P.card ≤ k ∧ X ⊆ P.biUnion F := by
  obtain ⟨P, hP, hcard, hrem⟩ := palette_residual X S F weight γ hγ hS hw hsum hdetect k
  have hlt : (X \ P.biUnion F).card < 1 := by exact_mod_cast hrem.trans_lt hk
  exact ⟨P, hP, hcard, sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.lt_one_iff.mp hlt))⟩

end Sample

private theorem mass_one (P : Finset ℕ) (h : ℕ → ℝ) :
    ∑ S ∈ P.powerset, CostMask.law P h S = 1 := by
  simpa [CostMask.avg] using CostMask.avg_const P h 1

private theorem nonneg (P : Finset ℕ) (h : ℕ → ℝ) (h0 : ∀ p ∈ P, 0 ≤ h p)
    (h1 : ∀ p ∈ P, h p ≤ 1) (S : Finset ℕ) (hs : S ∈ P.powerset) :
    0 ≤ CostMask.law P h S := by
  apply mul_nonneg
  · apply prod_nonneg; intro p hp; exact h0 p (mem_powerset.mp hs hp)
  · apply prod_nonneg; intro p hp; exact sub_nonneg.mpr (h1 p (mem_sdiff.mp hp).1)

/-- Direct finite covering theorem. `plain` is the alternative, unmasked test. -/
theorem select {α κ : Type*} (X : Finset α) (P : Finset ℕ) (h : ℕ → ℝ)
    (plain : α → Prop) (W : Finset κ) (cheap : Finset ℕ → Prop)
    (hit : α → κ → Finset ℕ → Prop) {γ : ℝ} (hγ : γ ≤ 1)
    (h0 : ∀ p ∈ P, 0 ≤ h p) (h1 : ∀ p ∈ P, h p ≤ 1)
    (hfund : ∀ x ∈ X, plain x ∨ ∃ r ∈ W, γ ≤ CostMask.pr P h
      (fun S ↦ S ⊆ P ∧ cheap S ∧ hit x r S))
    (k : ℕ) (hk : (1-γ)^k * X.card < 1) :
    ∃ masks : Finset (Finset ℕ), masks.card ≤ k ∧ (∀ S ∈ masks, S ⊆ P ∧ cheap S) ∧
      ∀ x ∈ X, plain x ∨ ∃ S ∈ masks, ∃ r ∈ W, hit x r S := by
  classical
  let Y := X.filter (fun x ↦ ¬ plain x)
  let F (S : Finset ℕ) := Y.filter (fun x ↦ S ⊆ P ∧ cheap S ∧ ∃ r ∈ W, hit x r S)
  have hc : ∀ x ∈ Y, γ ≤ ∑ S ∈ P.powerset, if x ∈ F S then CostMask.law P h S else 0 := by
    intro x hx
    obtain ⟨hxX, hn⟩ := mem_filter.mp hx
    obtain ⟨r, hr, hprob⟩ := (hfund x hxX).resolve_left hn
    apply hprob.trans
    unfold CostMask.pr CostMask.avg
    apply sum_le_sum
    intro S hs
    by_cases he : S ⊆ P ∧ cheap S ∧ hit x r S
    · have hm : x ∈ F S := mem_filter.mpr ⟨hx, he.1, he.2.1, r, hr, he.2.2⟩
      simp [he,hm]
    · simp only [if_neg he, mul_zero]
      split <;> first | exact nonneg P h h0 h1 S hs | rfl
  have hY : (1-γ)^k * Y.card < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le ..)) ?_) hk
    exact pow_nonneg (sub_nonneg.mpr hγ) k
  obtain ⟨M, hM, hMk, hcov⟩ := palette_cover Y P.powerset F (CostMask.law P h)
    γ hγ P.powerset_nonempty (nonneg P h h0 h1) (mass_one P h) hc k hY
  refine ⟨M.filter cheap, (card_filter_le ..).trans hMk, ?_, ?_⟩
  · intro S hs
    exact ⟨mem_powerset.mp (hM (mem_filter.mp hs).1), (mem_filter.mp hs).2⟩
  · intro x hx
    by_cases hy : plain x
    · exact Or.inl hy
    · obtain ⟨S, hSM, hSF⟩ := mem_biUnion.mp (hcov (mem_filter.mpr ⟨hx,hy⟩))
      obtain ⟨_, hcheap, r, hr, hhit⟩ := (mem_filter.mp hSF).2
      exact Or.inr ⟨S, mem_filter.mpr ⟨hSM,hcheap⟩, r, hr, hhit⟩

/-- Exponential greedy residual with an integer sampling price. The success exponent `D`
precedes the physical row, and the entropy exponent `J` is independent of `D`. -/
theorem residual {A w : ℕ} (hw : 1 ≤ w) (D J : ℕ)
    (hA : (A : ℝ) < Real.exp ((w:ℝ)^J)) :
    (1 - (w:ℝ)^(-(D:ℝ)))^(w^(D+J)) * A < 1 := by
  have hW : (1:ℝ) ≤ w := by exact_mod_cast hw
  have hpos : 0 < (w:ℝ)^D := pow_pos (by linarith) _
  have hγ : (w:ℝ)^(-(D:ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hW)
  have he : (1 - (w:ℝ)^(-(D:ℝ)))^(w^(D+J)) ≤ Real.exp (-((w:ℝ)^J)) := by
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hγ) (Real.one_sub_le_exp_neg _) _).trans_eq ?_
    rw [← Real.exp_nat_mul, Nat.cast_pow, pow_add, Real.rpow_neg (by positivity), Real.rpow_natCast]
    congr 1
    field_simp
  calc
    _ ≤ Real.exp (-((w:ℝ)^J)) * A := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg A)
    _ < Real.exp (-((w:ℝ)^J)) * Real.exp ((w:ℝ)^J) := mul_lt_mul_of_pos_left hA (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- A fixed polynomial-size family containing only legal cheap masks. -/
theorem all_rows {α κ : Type*} (X : Finset α) (P : Finset ℕ) (h : ℕ → ℝ)
    (plain : α → Prop) (W : Finset κ) (cheap : Finset ℕ → Prop)
    (hit : α → κ → Finset ℕ → Prop) (w D J : ℕ) (hw : 1 ≤ w)
    (hX : (X.card:ℝ) < Real.exp ((w:ℝ)^J))
    (h0 : ∀ p ∈ P, 0 ≤ h p) (h1 : ∀ p ∈ P, h p ≤ 1)
    (hfund : ∀ x ∈ X, plain x ∨ ∃ r ∈ W, (w:ℝ)^(-(D:ℝ)) ≤ CostMask.pr P h
      (fun S ↦ S ⊆ P ∧ cheap S ∧ hit x r S)) :
    ∃ masks : Finset (Finset ℕ), masks.card ≤ w^(D+J) ∧ (∀ S ∈ masks, S ⊆ P ∧ cheap S) ∧
      ∀ x ∈ X, plain x ∨ ∃ S ∈ masks, ∃ r ∈ W, hit x r S := by
  have hW : (1:ℝ) ≤ w := by exact_mod_cast hw
  exact select X P h plain W cheap hit (by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hW)) h0 h1 hfund _ (residual hw D J hX)

/-- True grid geometry `log R ≤ w²` pays the entropy of even the whole square with
sides `2R+1`, without dependence on the row, the palette, or the true density. -/
theorem mesh_mass {A R w : ℕ} (hw : 4 ≤ w) (hA : A ≤ (2*R+1)^2)
    (hb : Real.log R ≤ (w:ℝ)^2) : (A:ℝ) < Real.exp ((w:ℝ)^3) := by
  have hw' : (4:ℝ) ≤ w := by exact_mod_cast hw
  have hR : (R:ℝ) ≤ Real.exp ((w:ℝ)^2) := by
    rcases R.eq_zero_or_pos with h | h
    · rw [h]; exact_mod_cast (Real.exp_nonneg ((w:ℝ)^2))
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast h)).mp hb
  have h1 : (1:ℝ) ≤ Real.exp ((w:ℝ)^2) := Real.one_le_exp (sq_nonneg _)
  have h3 : (3:ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2:ℝ)]
  have hside : (2:ℝ)*R+1 ≤ Real.exp (2+(w:ℝ)^2) := by
    rw [Real.exp_add]
    exact (show (2:ℝ)*R+1 ≤ 3*Real.exp ((w:ℝ)^2) by linarith).trans
      (mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _))
  calc
    (A:ℝ) ≤ ((2:ℝ)*R+1)^2 := by exact_mod_cast hA
    _ ≤ (Real.exp (2+(w:ℝ)^2))^2 := pow_le_pow_left₀ (by positivity) hside _
    _ = Real.exp (2*(2+(w:ℝ)^2)) := by rw [← Real.exp_nat_mul]; norm_num
    _ < _ := Real.exp_lt_exp.mpr (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hw') (sq_nonneg (w:ℝ)),sq_nonneg ((w:ℝ)-2)])

/-- Cardinal bound without any arithmetic density input, for a finite set of true
pairs whose two integer coordinates lie below twice the radius. -/
theorem pairs_mass (X : Finset (ℕ × ℕ)) {R w : ℕ} (hw : 4 ≤ w)
    (hbox : ∀ x ∈ X, x.1 ≤ 2*R ∧ x.2 ≤ 2*R) (hb : Real.log R ≤ (w:ℝ)^2) :
    (X.card:ℝ) < Real.exp ((w:ℝ)^3) := by
  apply mesh_mass hw _ hb
  let I := Finset.range (2*R+1)
  have hs : X ⊆ I ×ˢ I := by
    intro x hx
    obtain ⟨ha,hb'⟩ := hbox x hx
    exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
  simpa [I, pow_two] using card_le_card hs

end Erdos970.NaturalPalette16
