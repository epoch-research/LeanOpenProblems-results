import Submission.E713.PortTrimHered

/-! # Same-label degree regularization

Discard high-degree stars, and perform the final low-degree peel by maximizing
`darts(S) - 2*lo*|S|`. Isolated labels are retained. -/

open Finset SimpleGraph
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
open TrimProof

/-- Induce on `S` but keep the full vertex type, making all outside labels isolated. -/
def trimSpanned (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

omit [Fintype V] in
theorem trimSpanned_le (G : SimpleGraph V) (S : Finset V) : trimSpanned G S ≤ G := fun _ _ e => e.1

theorem trimSpanned_degree (G : SimpleGraph V) (S : Finset V) (x : V) :
    (trimSpanned G S).degree x = if x ∈ S then row G x S else 0 := by
  rw [← card_neighborFinset_eq_degree]
  by_cases hx : x ∈ S
  · rw [if_pos hx, row]
    apply congrArg card
    ext y
    rw [mem_neighborFinset]
    simp [trimSpanned,hx,and_comm]
  · rw [if_neg hx, card_eq_zero]
    ext y
    rw [mem_neighborFinset]
    simp [trimSpanned,hx]

theorem trimSpanned_darts (G : SimpleGraph V) (S : Finset V) : Darts (trimSpanned G S) = rect G S S := by
  simp only [Darts, trimSpanned_degree, sum_ite_mem_eq, rect]

/-- Deleting all stars centered in `S` costs at most twice their total degrees. -/
theorem trimSpanned_loss (G : SimpleGraph V) (S : Finset V) :
    Darts G ≤ Darts (trimSpanned G (univ \ S)) + 2*(∑ x ∈ S, G.degree x) := by
  let T := univ \ S
  have h₁ := rect_sdiff_left G S univ univ (subset_univ _)
  have h₂ := rect_sdiff_right G S univ T (subset_univ _)
  have h₃ : rect G T S ≤ rect G S univ := (rect_swap G T S).le.trans
    (rect_mono G Subset.rfl (subset_univ _))
  change rect G T univ + rect G S univ = rect G univ univ at h₁
  change rect G T T + rect G T S = rect G T univ at h₂
  rw [trimSpanned_darts]
  have h : rect G univ univ ≤ rect G T T + 2*rect G S univ := by omega
  simpa only [T,rect,row_univ,Darts] using h

/-- Remove vertices of degree above `q² L √n`. The subgraph still has the original
labels; the bound controls the *dart* deficit. -/
theorem trim_high {L q : ℝ} (hL : 0 < L) (hq : 0 < q) (hh : HereditaryBound G L) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ x, (H.degree x : ℝ) ≤ q^2*L*Real.sqrt (Fintype.card V)) ∧
      (Darts G : ℝ)-Darts H ≤ (16/q)*L*Fintype.card V*Real.sqrt (Fintype.card V) := by
  let n : ℝ := Fintype.card V
  let d := Real.sqrt n
  let S := univ.filter (fun x => q^2*L*d < (G.degree x : ℝ))
  let H := trimSpanned G (univ \ S)
  have hsub : H ≤ G := trimSpanned_le ..
  refine ⟨H,hsub,?_,?_⟩
  · intro x
    by_cases hx : x ∈ S
    · simp only [H, trimSpanned_degree, mem_sdiff, mem_univ, true_and, hx, not_true_eq_false, ↓reduceIte, Nat.cast_zero]
      positivity
    · exact (Nat.cast_le.mpr (degree_le_of_le (v := x) hsub)).trans
        (le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ x,h⟩)))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have htot := trim_darts_le hh
  change (Darts G : ℝ) ≤ L*n*d at htot
  by_cases hd0 : d = 0
  · change (Darts G : ℝ)-Darts H ≤ (16/q)*L*n*d
    rw [hd0, mul_zero] at htot ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (Darts H)]
  have hd' : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  have hs : (S.card : ℝ)*q^2 ≤ n := by
    apply le_of_mul_le_mul_right (a := L*d) _ (mul_pos hL hd')
    calc
      (S.card : ℝ)*q^2*(L*d) = ∑ _x ∈ S, q^2*L*d := by simp; ring
      _ ≤ ∑ x ∈ S, (G.degree x : ℝ) := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
      _ ≤ (Darts G : ℝ) := by rw [Darts,Nat.cast_sum]; exact sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
      _ ≤ n*(L*d) := by linarith only [htot]
  have hs' := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hq.le] at hs'
  have hsd : Real.sqrt S.card ≤ d/q := (le_div_iff₀ hq).mpr hs'
  have hl : (Darts G : ℝ) ≤ Darts H+2*(∑ x ∈ S, (G.degree x : ℝ)) := by
    exact_mod_cast trimSpanned_loss G S
  calc
    (Darts G : ℝ)-Darts H ≤ 2*(∑ x ∈ S, (G.degree x : ℝ)) := by linarith
    _ ≤ 2*(8*L*n*Real.sqrt S.card) := by gcongr; exact trim_sum_degree_le S hL.le hh
    _ ≤ 2*(8*L*n*(d/q)) := by gcongr
    _ = (16/q)*L*n*d := by ring

/-- Same-label low-degree peeling, at cost at most `2 lo n` darts. -/
theorem trim_peel (G : SimpleGraph V) {lo : ℝ} (hlo : 0 ≤ lo) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ x, H.degree x = 0 ∨ lo ≤ (H.degree x : ℝ)) ∧
      (Darts G : ℝ)-Darts H ≤ 2*lo*Fintype.card V := by
  classical
  let val := fun S : Finset V => (Darts (trimSpanned G S) : ℝ)-2*lo*S.card
  obtain ⟨S,_,hS⟩ := exists_max_image univ val ⟨∅,mem_univ _⟩
  let H := trimSpanned G S
  refine ⟨H,trimSpanned_le ..,?_,?_⟩
  · intro x
    by_cases hx : x ∈ S
    · right
      have hl := trimSpanned_loss H {x}
      have he : trimSpanned H (univ \ {x}) = trimSpanned G (S.erase x) := by
        ext a b
        simp only [H, trimSpanned, mem_sdiff, mem_univ, true_and, mem_singleton, mem_erase]
        tauto
      rw [he, sum_singleton] at hl
      have hm := hS (S.erase x) (mem_univ _)
      have hcard : ((S.erase x).card : ℝ)+1 = S.card := by
        exact_mod_cast Finset.card_erase_add_one hx
      change (Darts (trimSpanned G (S.erase x)) : ℝ)-2*lo*(S.erase x).card ≤ (Darts H : ℝ)-2*lo*S.card at hm
      have hl' : (Darts H : ℝ) ≤ Darts (trimSpanned G (S.erase x))+2*(H.degree x : ℝ) := by exact_mod_cast hl
      linarith only [hl',hm,congrArg (2*lo*·) hcard]
    · left; simp [H,trimSpanned_degree,hx]
  · have hm := hS univ (mem_univ _)
    have hu : trimSpanned G univ = G := by ext; simp [trimSpanned]
    change (Darts (trimSpanned G univ) : ℝ)-2*lo*(univ : Finset V).card ≤ (Darts H : ℝ)-2*lo*S.card at hm
    rw [hu,card_univ] at hm
    linarith [mul_nonneg (by positivity : 0 ≤ 2*lo) (Nat.cast_nonneg (α := ℝ) S.card)]

/-- Quantitative regularization for arbitrary (possibly varying) hereditary constant `L`. -/
theorem trim_regular {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hh : HereditaryBound G L) :
    ∃ H : SimpleGraph V, H ≤ G ∧
      SemiRegular H ((δ/8)*L*Real.sqrt (Fintype.card V)) ((64/δ)^2*L*Real.sqrt (Fintype.card V)) ∧
      (Darts G : ℝ)-Darts H ≤ δ*L*Fintype.card V*Real.sqrt (Fintype.card V) := by
  let n : ℝ := Fintype.card V
  let d := Real.sqrt n
  obtain ⟨J,hJ,hdeg,hhigh⟩ := trim_high (q := 64/δ) hL (by positivity) hh
  obtain ⟨H,hH,hlow,hpeel⟩ := trim_peel J (lo := (δ/8)*L*d) (by dsimp [d,n]; positivity)
  refine ⟨H,hH.trans hJ,⟨hlow,fun x => (Nat.cast_le.mpr (degree_le_of_le hH)).trans (hdeg x)⟩,?_⟩
  have hq : 16/(64/δ) = δ/4 := by field_simp; ring
  rw [hq] at hhigh
  change (Darts G : ℝ)-Darts J ≤ δ/4*L*n*d at hhigh
  change (Darts J : ℝ)-Darts H ≤ 2*(δ/8*L*d)*n at hpeel
  change (Darts G : ℝ)-Darts H ≤ δ*L*n*d
  have hnon : 0 ≤ δ*L*n*d := by dsimp [n,d]; positivity
  linarith only [hhigh,hpeel,hnon]

end E713.Port
