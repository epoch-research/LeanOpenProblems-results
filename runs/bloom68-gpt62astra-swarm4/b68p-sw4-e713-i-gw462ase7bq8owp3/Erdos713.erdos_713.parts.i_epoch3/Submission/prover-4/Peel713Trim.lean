import Submission.Peel713Pairs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Degree trimming from a hereditary square budget
No maximum-degree assumption in `thin_of_hereditary`. The finite averaging
step also works when the two sides of a rectangle overlap. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

/-- Choose exactly `k` labels with at least the population average. -/
theorem dense_sample (f : V → ℝ) (T : Finset V) {k : ℕ} (hk : k ≤ T.card) :
    ∃ B ⊆ T, B.card = k ∧ (k : ℝ)*(∑ x ∈ T, f x) ≤ (T.card : ℝ)*(∑ x ∈ B,f x) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases eq_or_lt_of_le hk with h|h
    · exact ⟨T,Subset.rfl,h.symm,by rw [h]⟩
    obtain ⟨x,hx,hm⟩ := exists_min_image T f (card_pos.mp (by omega))
    have hc := card_erase_add_one hx
    obtain ⟨B,hB,he,havg⟩ := ih _ (erase_ssubset hx) (by omega)
    have hBT := hB.trans (erase_subset x T)
    have hmin : (k : ℝ)*f x ≤ ∑ y ∈ B,f y := by
      simpa only [sum_const,nsmul_eq_mul,he] using sum_le_sum (s := B) (fun y hy => hm y (hBT hy))
    have hc' : ((T.erase x).card : ℝ) + 1 = T.card := by exact_mod_cast hc
    refine ⟨B,hBT,he,?_⟩
    rw [← sum_erase_add _ _ hx,← hc',mul_add,add_mul,one_mul]; exact add_le_add havg hmin

def incidenceMass (G : SimpleGraph V) (S T : Finset V) : ℝ := ∑ x ∈ S, ((T.filter (G.Adj x)).card : ℝ)

theorem incidence_comm (G : SimpleGraph V) (S T : Finset V) : incidenceMass G S T = incidenceMass G T S := by
  unfold incidenceMass; simp_rw [card_filter,Nat.cast_sum]; rw [sum_comm]; simp_rw [G.adj_comm]

theorem incidence_mono (G : SimpleGraph V) {S T S' T' : Finset V} (hS : S ⊆ S') (hT : T ⊆ T') :
    incidenceMass G S T ≤ incidenceMass G S' T' := calc
  _ ≤ incidenceMass G S T' := sum_le_sum fun _ _ => by exact_mod_cast card_le_card (filter_subset_filter _ hT)
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)

variable [Fintype V]

theorem incidence_univ (G : SimpleGraph V) (S : Finset V) : incidenceMass G S univ = degreeMass G S := by
  unfold incidenceMass degreeMass; apply sum_congr rfl; intro x _; rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]

/-- Only the rectangle with the second side all of `V` is needed to trim. -/
def ThinRectangle (G : SimpleGraph V) (C : ℝ) := ∀ Z : Finset V,
  degreeMass G Z ≤ C*(Fintype.card V : ℝ)*Real.sqrt Z.card

/-- Hereditary *directed* in-set mass, so one may use twice the hereditary
undirected edge constant. Sampling is performed only after `Z` is fixed. -/
theorem thin_of_hereditary (G : SimpleGraph V) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ U, incidenceMass G U U ≤ C*(U.card : ℝ)*Real.sqrt U.card) : ThinRectangle G (4*C) := by
  intro Z; by_cases hz : Z = ∅
  · simp [hz,degreeMass]
  have hp : 0 < (Z.card : ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  obtain ⟨B,_,he,havg⟩ := dense_sample (fun x => ((Z.filter (G.Adj x)).card : ℝ)) univ (k := Z.card) (subset_univ Z |> card_le_card)
  change (Z.card : ℝ)*incidenceMass G univ Z ≤ ((univ : Finset V).card : ℝ)*incidenceMass G B Z at havg
  rw [incidence_comm G univ Z,incidence_univ,card_univ] at havg
  let U := B ∪ Z
  have hU : (U.card : ℝ) ≤ 2*Z.card := by exact_mod_cast (show U.card ≤ 2*Z.card by have := card_union_le B Z; dsimp [U]; omega)
  have hs : Real.sqrt U.card ≤ 2*Real.sqrt Z.card := by
    apply (Real.sqrt_le_left (by positivity)).mpr; rw [mul_pow,Real.sq_sqrt hp.le]; linarith
  have hi := (incidence_mono G (S' := U) subset_union_left subset_union_right).trans (hcap U)
  have hr : incidenceMass G B Z ≤ C*(2*Z.card)*(2*Real.sqrt Z.card) := hi.trans (by gcongr)
  apply le_of_mul_le_mul_left ?_ hp
  exact havg.trans ((mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Spanning high-degree trim, with its twice-edge loss paid by the rectangle
bound, not just by a Markov estimate on the size of the high-degree set. -/
theorem degree_trim (G : SimpleGraph V) {C D q : ℝ} (_hC : 0 ≤ C) (hD : 0 < D) (hq : 0 < q)
    (h : ThinRectangle G C) : ∃ H : SimpleGraph V, H ≤ G ∧
    (∀ x, (H.degree x : ℝ) ≤ D*q) ∧ D*q*(twice G - twice H) ≤ 2*(C*(Fintype.card V : ℝ))^2 := by
  let Y := univ.filter fun x => (G.degree x : ℝ) ≤ D*q
  let Z := univ \ Y
  let H := keep G Y
  refine ⟨H,keep_le ..,?_,?_⟩
  · intro x; by_cases hx : x ∈ Y
    · have d : H.degree x ≤ G.degree x := by
        apply card_le_card (s := H.neighborFinset x) (t := G.neighborFinset x)
        exact fun _ hh => (G.mem_neighborFinset x _).mpr (((H.mem_neighborFinset x _).mp hh).1)
      exact (show (H.degree x : ℝ) ≤ G.degree x by exact_mod_cast d).trans (mem_filter.mp hx).2
    · have hz : H.degree x = 0 := (H.degree_eq_zero x).mpr fun _ he => hx he.2.1
      rw [hz,Nat.cast_zero]; positivity
  · have low : (D*q)*(Z.card : ℝ) ≤ degreeMass G Z := by
      unfold degreeMass; rw [mul_comm]; calc
        _ = ∑ _x ∈ Z, D*q := by simp
        _ ≤ _ := by apply sum_le_sum; intro x hx; exact le_of_not_ge fun hh => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
    have high := h Z
    have hm : 0 ≤ degreeMass G Z := by unfold degreeMass; positivity
    have hsq := pow_le_pow_left₀ hm high 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have charge : (D*q)*degreeMass G Z ≤ (C*(Fintype.card V : ℝ))^2 := by
      rcases eq_or_lt_of_le hm with he|he
      · rw [← he,mul_zero]; positivity
      apply le_of_mul_le_mul_right ?_ he
      calc
        _ = D*q*(degreeMass G Z)^2 := by ring
        _ ≤ D*q*((C*(Fintype.card V : ℝ))^2*(Z.card : ℝ)) := by gcongr
        _ = (C*(Fintype.card V : ℝ))^2*(D*q*(Z.card : ℝ)) := by ring
        _ ≤ _ := by gcongr
    have loss : twice G - twice H ≤ 2*degreeMass G Z := by linarith only [twice_keep G Y]
    nlinarith only [mul_le_mul_of_nonneg_left loss (mul_pos hD hq).le,charge]

end
end Erdos713.Peel
