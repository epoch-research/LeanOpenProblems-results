import Submission.CycleCore

/-! # Applications of pentagon stability -/
open SimpleGraph Finset
namespace Erdos23
noncomputable section
open Pentagon
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- The sharp bound in the presence of a high-degree core. -/
theorem high_degree_core (n : ℕ) (hv : Fintype.card V = 5*n) (h : G.CliqueFree 3)
    (S : V → Prop) (hs : sz (fun x => ¬S x) ≤ (n:ℝ)/35000)
    (hd : ∀ x, S x → 2*(n:ℝ)-n/35000 ≤ d G x) : CanDelete G (n^2) := by
  by_contra hn
  have hb := bad_of_not_canDelete G n hv h hn
  have hN : (Fintype.card V : ℝ) = 5*n := by exact_mod_cast hv
  have hr : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  obtain ⟨c,hS,hc⟩ := high_cycle G n hb S (by linarith only [hr,hs])
    (fun x hx => by linarith only [hd x hx,hr])
  exact hn (of_core G n hv h (build_core G hr hN h S hs hd c hc hS))

lemma Bad.variance {n : ℕ} (hb : Bad G n) :
    ∑ x, (d G x - 2*n)^2 ≤ (3:ℝ)*n*(5*n^2 - edges G) := by
  have hq := sum_le_sum (s:=univ) fun x _ => (hb.neigh x).le
  have hv : (Fintype.card V : ℝ) = 5*n := by exact_mod_cast hb.card
  rw [sum_q,sum_const,card_univ,nsmul_eq_mul,hv] at hq
  have he (x : V) : (d G x - 2*n)^2 = d G x ^2 - (4*n)*d G x + 4*n^2 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_d,sum_const,card_univ,
    nsmul_eq_mul,hv]
  linarith only [hq]

/-- A density interval reaching strictly below `2/5`, using the variance bound
from neighborhood cuts and then the stability argument. -/
theorem dense_stability (n : ℕ) (hv : Fintype.card V = 5*n) (h : G.CliqueFree 3)
    (he : 3 * 35000^3 * (5*(n:ℝ)^2 - edges G) ≤ (n:ℝ)^2) : CanDelete G (n^2) := by
  by_contra hn
  have hb := bad_of_not_canDelete G n hv h hn
  have hr : 0 < (n:ℝ) := by
    by_contra! hh
    have hz := le_antisymm hh (Nat.cast_nonneg n)
    have h1 := hb.lower
    have h2 := hb.upper
    rw [hz] at h1 h2
    linarith
  let S (x : V) := 2*(n:ℝ) - n/35000 ≤ d G x
  have h1 (x : V) : ind (¬ S x) * ((n:ℝ)/35000)^2 ≤ (d G x - 2*n)^2 := by
    by_cases hx : S x
    · rw [no (not_not.mpr hx),zero_mul]; exact sq_nonneg _
    · rw [yes hx,one_mul]
      have ht : (n:ℝ)/35000 ≤ 2*n - d G x := by unfold S at hx; linarith only [hx]
      rw [← neg_sq (d G x - 2*n),neg_sub]
      exact pow_le_pow_left₀ (by positivity) ht _
  have h2 := sum_le_sum (s:=univ) fun x _ => h1 x
  rw [←sum_mul] at h2
  apply hn
  apply high_degree_core G n hv h S _ (fun _ hx => hx)
  unfold sz
  apply le_of_mul_le_mul_right _ (show 0 < ((n:ℝ)/35000)^2 by positivity)
  linarith only [h2,Bad.variance G hb,mul_le_mul_of_nonneg_left he hr.le]

/-- All graphs admitting a homomorphism to `C₅` meet the deletion budget,
with no density condition. -/
theorem of_pentagon_map (n : ℕ) (hv : Fintype.card V = 5*n)
    (f : V → Fin 5) (hf : ∀ x y, G.Adj x y → link (f x) (f y)) :
    CanDelete G (n^2) := by
  apply of_label G f (fun _ _ => 0) n hv (fun _ _ => le_rfl)
  · intro x y hn
    have hh : ¬G.Adj x y := fun he => hn (hf x y he)
    simp [a,hh]
  · simp only [sum_const_zero,mul_zero]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
      mul_nonneg (sub_nonneg.mpr (a_le G x y)) (zero_ind _)

end
end Erdos23
