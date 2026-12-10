import Submission.ShadowSupportBasic
import Submission.ShadowMomentLists

/-! Edge density forces many distinct two-path pairs. Use the rich-turn
estimate at tolerance 1/2 in each large star; each light pair then accounts
for fewer than 64 centers. Small stars cost only a constant per vertex. -/
namespace Shadow713.Support
open Finset SimpleGraph Function Moment
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open Classical in
def lightRel (G : SimpleGraph V) := univ.filter fun e : V × V ↦
  Light G e.1 e.2 ∧ ∃ p, G.Adj e.1 p ∧ G.Adj e.2 p

theorem lightRel_symm {x y : V} (h : (x,y) ∈ lightRel G) : (y,x) ∈ lightRel G := by
  classical
  obtain ⟨h, p,hx,hy⟩ := (mem_filter.mp h).2
  exact mem_filter.mpr ⟨mem_univ _,(light_comm ..).mp h,p,hy,hx⟩

theorem lightRel_valid {x y : V} (h : (x,y) ∈ lightRel G) : x ≠ y ∧ ∃ p, G.Adj x p ∧ G.Adj y p := by
  classical
  exact ⟨(mem_filter.mp h).2.1.1,(mem_filter.mp h).2.2⟩

open Classical in
private def lightAt (G : SimpleGraph V) (p : V) := (lightRel G).filter fun e ↦ p ∈ common G e.1 e.2

private theorem sum_lightAt : ∑ p, (lightAt G p).card ≤ 64*(lightRel G).card := by
  classical
  calc
    _ = ∑ e ∈ lightRel G, (common G e.1 e.2).card := by
      simp only [lightAt,card_filter]; rw [sum_comm]; apply sum_congr rfl
      intro e _; simp
    _ ≤ ∑ _ ∈ lightRel G, 64 := sum_le_sum fun e he ↦ (mem_filter.mp he).2.1.2.le
    _ = _ := by simp [mul_comm]

private theorem star_ineq (hG : J.Free G) (p : V) :
    (deg G p : ℝ)^2 ≤ 2*(lightAt G p).card + (starCut (1/2))^2 := by
  classical
  let A := nb G p
  have hc : (Fintype.card A : ℝ) = deg G p := by exact_mod_cast Fintype.card_coe A
  by_cases hh : starCut (1/2) < (Fintype.card A : ℝ)
  · have hp : 0 < (Fintype.card A : ℝ) := lt_trans (by unfold starCut; positivity) hh
    let R (e : A × A) := Light G e.1.val e.2.val
    have hf (v : V) : (univ.filter fun x : A ↦ x.val = v).card ≤ 64 := by
      refine le_trans (card_le_card_of_injOn (t := {v}) Subtype.val (fun x hx ↦ mem_singleton.mpr (mem_filter.mp hx).2) Subtype.val_injective.injOn) ?_; simp
    have hs := star_sparse hG p (fun x : A ↦ x.val) (fun x ↦ (mem_nb.mp x.2).symm) hf (1/2) (by norm_num) hh
    change prob (fun e : A × A ↦ ¬R e) ≤ 1/2 at hs
    rw [prob_eq,Fintype.card_prod,Nat.cast_mul,← sq,div_le_iff₀ (sq_pos_of_pos hp),hc] at hs
    have hj : (univ.filter R).card ≤ (lightAt G p).card := by
      apply card_le_card_of_injOn (fun e : A × A ↦ (e.1.val,e.2.val))
      · intro e he; have hx := (mem_nb.mp e.1.2).symm; have hy := (mem_nb.mp e.2.2).symm
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2,p,hx,hy⟩,
          mem_filter.mpr ⟨mem_univ _,hx,hy⟩⟩
      · intro x _ y _ he; exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    have he := congrArg (Nat.cast (R := ℝ)) (card_filter_add_card_filter_not (s := univ) R)
    simp only [card_univ,Fintype.card_prod,Nat.cast_pow,Nat.cast_add,← sq,hc] at he
    have hhalf : (deg G p : ℝ)^2 ≤ (lightAt G p).card + 1/2*(deg G p : ℝ)^2 := by
      calc _ = _ := he.symm
           _ ≤ _ := add_le_add (by exact_mod_cast hj) (by
             convert hs using 1
             apply congrArg (fun s : Finset (A × A) ↦ (s.card : ℝ)); ext; simp)
    linarith only [hhalf,sq_nonneg (starCut (1/2))]
  · rw [hc] at hh
    linarith only [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ deg G p) (le_of_not_gt hh) 2, Nat.cast_nonneg (α := ℝ) (lightAt G p).card]

/-- Cauchy–Schwarz plus the rich-turn estimate, in terms of ordered edges. -/
theorem darts_sq (hG : J.Free G) : ((darts G).card : ℝ)^2 ≤
    Fintype.card V * (128*(lightRel G).card + Fintype.card V*(starCut (1/2))^2) := by
  rw [card_darts,Nat.cast_sum]
  calc
    _ ≤ (Fintype.card V : ℝ) * ∑ p, (deg G p : ℝ)^2 := by
      simpa using pow_sum_le_card_mul_sum_pow (s := univ) (f := fun p ↦ (deg G p : ℝ)) (fun _ _ ↦ by positivity) 1
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans (sum_le_sum (fun p _ ↦ star_ineq hG p)) ?_
      simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
      have hs : ∑ p, ((lightAt G p).card : ℝ) ≤ 64*(lightRel G).card := by exact_mod_cast sum_lightAt (G := G)
      linarith

/-- For large `k`, positive edge density gives a positive coefficient of
`k^5` distinct marked pairs, uniformly in the host. -/
theorem lightRel_lower (hG : J.Free G) {a k : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hcard : (Fintype.card V : ℝ) ≤ k^3) (hcut : starCut (1/2) ≤ a*k/2)
    (hmass : a*k^4 ≤ (darts G).card) : (a^2/256)*k^5 ≤ (lightRel G).card := by
  by_contra! hs
  have hC : 0 ≤ starCut (1/2) := by unfold starCut; positivity
  have hsmall := hs.le
  have hh : (a*k^4)^2 ≤ (3/4)*(a*k^4)^2 := calc
    _ ≤ ((darts G).card : ℝ)^2 := pow_le_pow_left₀ (by positivity) hmass _
    _ ≤ _ := darts_sq hG
    _ ≤ k^3*(128*((a^2/256)*k^5) + k^3*(a*k/2)^2) := by gcongr
    _ = _ := by ring
  linarith only [hh,sq_pos_of_pos (mul_pos ha (pow_pos hk 4))]

end
end Shadow713.Support
