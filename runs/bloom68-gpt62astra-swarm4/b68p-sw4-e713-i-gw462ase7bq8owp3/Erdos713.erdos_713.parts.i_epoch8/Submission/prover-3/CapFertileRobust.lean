import Submission.CapFertileLocal

/-! Robust rooted extension from many fertile middles, uniformly for arbitrary extra
forbidden labels. Only the hot-list bound at one positive threshold is needed. -/
namespace Cap713.Sample
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section
variable {n : ℕ}

def fertileMids (G : Graph n) (p q : Fin n) := (pool G p q).filter (Fertile G p q)

/-- Robust local extension for an arbitrary budget of additional forbidden labels. -/
def RobustAt (h : ℕ) (G : Graph n) (x y : Fin n) : Prop :=
  ∀ F : Finset (Fin n), F.card ≤ h → ∃ w : Local G x y, ∀ i, w.label i ∉ F

theorem robust_of_many_fertile (h : ℕ) (G : Graph n) (τ : ℝ) (hτ : 0 ≤ τ) (C : ℕ)
    (hC : ∀ z, (hot G τ z).card ≤ C)
    (hd : ∀ l, 0 < G.degree l → ((h+2):ℝ)*(1+τ*Real.sqrt n) < (G.degree l : ℝ)/2)
    (p q : Fin n) (hc : h+t+2 ≤ code G p q)
    (hf : (h+2)*C < (fertileMids G p q).card) : RobustAt h G p q := by
  classical
  intro F hF
  let B := insert p (insert q F)
  have hB : B.card ≤ (h+2) := by
    have h₁ := card_insert_le p (insert q F); have h₂ := card_insert_le q F
    dsimp only [B]; omega
  have hhot : (B.biUnion (hot G τ)).card ≤ (h+2)*C := calc
    _ ≤ ∑ _z ∈ B, C := card_biUnion_le.trans (sum_le_sum (fun z _ => hC z))
    _ = B.card*C := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hB
  obtain ⟨l,hl⟩ := sdiff_nonempty_of_card_lt_card (hhot.trans_lt hf)
  obtain ⟨hl,hlout⟩ := mem_sdiff.mp hl
  obtain ⟨hl,hfert⟩ := mem_filter.mp hl
  have hdpos : 0 < G.degree l := (G.degree_pos_iff_exists_adj _).mpr ⟨p,(mem_pool_iff.mp hl).1.symm⟩
  have hbound := fence_slice G B τ l hlout
  have hB' : size B ≤ ((h+2):ℝ) := by unfold size; exact_mod_cast hB
  have hfrac : (G.degree l : ℝ) ≤ 2*size (richAux G p q l) := by
    unfold size; exact_mod_cast (show G.degree l ≤ 2*(richAux G p q l).card from hfert)
  have hless : size (G.neighborFinset l ∩ fence G B) < size (richAux G p q l) := by
    have hh := hbound.trans (mul_le_mul_of_nonneg_right hB' (add_nonneg zero_le_one (mul_nonneg hτ (Real.sqrt_nonneg _))))
    linarith only [hh,hfrac, hd l hdpos]
  have hlt : (G.neighborFinset l ∩ fence G B).card < (richAux G p q l).card := by
    unfold size at hless; exact_mod_cast hless
  obtain ⟨r,hr⟩ := sdiff_nonempty_of_card_lt_card hlt
  obtain ⟨hr,hout⟩ := mem_sdiff.mp hr
  have hmiss : r ∉ fence G B := fun h => hout (mem_inter.mpr ⟨(mem_filter.mp hr).1,h⟩)
  have avoid (z : Fin n) (hz : z ∈ B) : ¬ G.Adj r z := fun h => hmiss (adj_in_fence _ hz h)
  have hBF : F ⊆ B := fun _ hz => mem_insert_of_mem (mem_insert_of_mem hz)
  have hbp : p ∈ B := mem_insert_self ..
  have hbq : q ∈ B := mem_insert_of_mem (mem_insert_self ..)
  have har := avoid p hbp
  have hfl : l ∉ F := fun h => hlout (mem_biUnion.mpr ⟨l,hBF h,hot_refl ..⟩)
  obtain ⟨w,_,_,hw⟩ := local_of_rich F hl hr
    (fun h => har (mem_pool_iff.mp h).1.symm) (Or.inr ⟨har,avoid q hbq⟩) hfl
    (fun h => hmiss (in_fence _ (hBF h))) (fun z hz h => avoid _ (hBF h) hz)
    ((show F.card+t+2 ≤ h+t+2 by omega).trans (hc.trans (pool_ge_code ..)))
  exact ⟨w,hw⟩

/-- The cap `L` here is independent of the host order and of the tail cutoff. -/
theorem eventually_nonrobust_few_at (h : ℕ) (a : ℝ) (ha : 0<a) (C : ℝ → ℕ) :
    ∃ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n),
      (∀ l, 0 < G.degree l → a*Real.sqrt n ≤ G.degree l) →
      (∀ r : ℝ, 0<r → ∀ z, (hot G r z).card ≤ C r) →
      ∀ p q, h+t+2 ≤ code G p q → ¬ RobustAt h G p q → (fertileMids G p q).card ≤ L := by
  let M := ((h+2):ℝ)
  have hM : 0<M := by dsimp [M]; positivity
  let τ := a/(4*M)
  have hτ : 0<τ := div_pos ha (by positivity)
  refine ⟨(h+2)*(C τ),?_⟩
  filter_upwards [sqrt_eventually (a/4) M (by positivity)] with n hn
  intro G hlo hC p q hc hr; apply le_of_not_gt; intro hm
  apply hr (robust_of_many_fertile h G τ hτ.le _ (hC τ hτ) _ p q hc hm)
  intro l hl
  have hid : M*τ = a/4 := by dsimp only [τ]; field_simp
  change M*(1+τ*_) < _; rw [mul_add,mul_one,← mul_assoc,hid]
  linarith only [hn,hlo l hl]

theorem eventually_nonrobust_few (a : ℝ) (ha : 0<a) (C : ℝ → ℕ) :
    ∃ L : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n),
      (∀ l, 0 < G.degree l → a*Real.sqrt n ≤ G.degree l) →
      (∀ r : ℝ, 0<r → ∀ z, (hot G r z).card ≤ C r) →
      ∀ p q, graftSize+t+2 ≤ code G p q → ¬ RobustPair G p q → (fertileMids G p q).card ≤ L :=
  eventually_nonrobust_few_at graftSize a ha C

end
end Cap713.Sample
