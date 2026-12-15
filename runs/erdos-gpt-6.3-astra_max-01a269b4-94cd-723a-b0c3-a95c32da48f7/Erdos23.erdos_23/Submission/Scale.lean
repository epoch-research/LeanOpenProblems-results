import Submission.Minimum
import Submission.FiveBounds

/-! # Arbitrary orders and blow-ups -/
open SimpleGraph Finset
namespace Erdos23
noncomputable section
open Pentagon
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- No bipartization at the requested real-valued budget, allowing arbitrary orders. -/
def Failure : Prop := ∀ f : V → ℝ, (∀ x, -1 ≤ f x ∧ f x ≤ 1) →
  4 * (Fintype.card V : ℝ)^2 < 25 * loss G f

lemma loss_mono {H : SimpleGraph V} (hle : G ≤ H) (f : V → ℝ)
    (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1) : loss G f ≤ loss H f := by
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  apply mul_le_mul_of_nonneg_right
  · by_cases h : G.Adj x y
    · simp [a,h,le_iff_adj.mp hle _ _ h]
    · rw [show a G x y = 0 by simp [a,h]]; exact a_nonneg _ _ _
  · obtain ⟨h1,h2⟩ := hf x
    obtain ⟨h3,h4⟩ := hf y
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3),
      mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h4)]

lemma Failure.mono {H : SimpleGraph V} (hg : Failure G) (hle : G ≤ H) : Failure H := by
  intro f hf
  linarith only [hg f hf,loss_mono G hle f hf]

lemma Failure.nonempty (hg : Failure G) : Nonempty V := by
  cases isEmpty_or_nonempty V with
  | inr h => exact h
  | inl _ =>
    have he := hg (fun _ => 0) (by simp)
    simp [loss] at he

lemma signs_of_canDelete (k : ℕ) (hh : CanDelete G k) :
    ∃ f : V → ℝ, (∀ x, -1 ≤ f x ∧ f x ≤ 1) ∧ loss G f ≤ 4*k := by
  classical
  obtain ⟨H,hH,hb,hk⟩ := hh
  obtain ⟨c⟩ := hb
  let f (x : V) : ℝ := 1-2*ind (c x = 0)
  have hf (x : V) : f x = 1 ∨ f x = -1 := by
    by_cases h : c x = 0 <;> norm_num [f,h]
  have h1 (x y : V) (hxy : H.Adj x y) : 1 + f x*f y = 0 := by
    have h := c.valid hxy
    have aux : ∀ i j : Fin 2, i ≠ j → ((i=0 ∧ j≠0) ∨ (j=0 ∧ i≠0)) := by decide
    rcases aux _ _ h with h'|h' <;> norm_num [f,h'.1,h'.2]
  have h2 (x y : V) : a G x y*(1+f x*f y) ≤ 2*a G x y - 2*a H x y := by
    by_cases h : H.Adj x y
    · rw [h1 x y h]; simp [a,h,le_iff_adj.mp hH _ _ h]
    · have h3 := a_nonneg G x y
      rw [show a H x y=0 by simp [a,h]]
      rcases hf x with hx|hx <;> rcases hf y with hy|hy <;> rw [hx,hy] <;> linarith
  have he : edges G ≤ (k:ℝ) + edges H := by
    unfold edges
    rw [card_sdiff_of_subset (edgeFinset_mono hH)] at hk
    have hn : G.edgeFinset.card ≤ k + H.edgeFinset.card := Nat.sub_le_iff_le_add.mp hk
    exact_mod_cast hn
  refine ⟨f,fun x => ?_,?_⟩
  · rcases hf x with h|h <;> norm_num [h]
  · have h3 := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => h2 x y
    simp only [sum_sub_distrib,←mul_sum] at h3
    have eq := sum_d G
    have eq' := sum_d H
    unfold d at eq eq'
    unfold loss
    linarith only [h3,he,eq,eq']

lemma failure_iff (n : ℕ) (hv : Fintype.card V = 5*n) :
    Failure G ↔ ¬CanDelete G (n^2) := by
  constructor
  · intro hg hc
    obtain ⟨f,hf,h⟩ := signs_of_canDelete G _ hc
    have hh := hg f hf
    rw [hv] at hh
    push_cast at h hh
    linarith
  · intro hn f hf
    by_contra! hh
    apply hn
    refine canDelete_of_loss G _ f hf ?_
    rw [hv] at hh
    push_cast at hh ⊢
    linarith

omit [Fintype V] in
lemma tf_pull {W : Type} (h : G.CliqueFree 3) (g : W → V) : (G.comap g).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x,y,z,h1,h2,h3,_⟩ := is3Clique_iff.mp hs
  exact no_three G h (comap_adj.mp h1) (comap_adj.mp h2) (comap_adj.mp h3)

omit [Fintype V] in
lemma pull_a {W : Type} (g : W → V) (x y : W) :
    a (G.comap g) x y = a G (g x) (g y) := by
  by_cases h : G.Adj (g x) (g y) <;> simp [a,h]

def fivefold : SimpleGraph (V × Fin 5) := G.comap Prod.fst

lemma fivefold_card : Fintype.card (V × Fin 5) = 5 * Fintype.card V := by simp [mul_comm]

lemma fivefold_edges : edges (fivefold G) = 25*edges G := by
  have h1 := sum_d (fivefold G)
  have h2 := sum_d G
  unfold d at h1 h2
  simp only [fivefold,Fintype.sum_prod_type,pull_a,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,←mul_sum] at h1
  unfold fivefold
  push_cast at h1
  linarith only [h1,h2]

def avg (f : V × Fin 5 → ℝ) (x : V) : ℝ := (∑ i, f (x,i))/5

lemma fivefold_loss (f : V × Fin 5 → ℝ) : loss (fivefold G) f = 25 * loss G (avg f) := by
  have he (x y : V) : ∑ i, ∑ j, a G x y*(1+f (x,i)*f (y,j)) =
      25 * (a G x y*(1+avg f x*avg f y)) := by
    simp only [avg,←mul_sum,sum_add_distrib,←sum_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  unfold loss fivefold
  simp only [Fintype.sum_prod_type,pull_a]
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun y _ => he x y

lemma Failure.amplify (hg : Failure G) : Failure (Erdos23.fivefold G) := by
  intro f hf
  have havg (x : V) : -1 ≤ avg f x ∧ avg f x ≤ 1 := by
    have h1 := sum_le_sum (s:=univ) fun i _ => (hf (x,i)).1
    have h2 := sum_le_sum (s:=univ) fun i _ => (hf (x,i)).2
    norm_num at h1 h2
    unfold avg
    constructor <;> linarith
  rw [fivefold_loss,fivefold_card]
  push_cast
  linarith only [hg (avg f) havg]

lemma Failure.bounds (h : G.CliqueFree 3) (hg : Failure G) :
    77 * (Fintype.card V : ℝ)^2 < 800 * edges G ∧
    (Fintype.card V : ℝ)^2 < 3 * 35000^3 * (5*(Fintype.card V : ℝ)^2 - 25*edges G) ∧
    ∃ x, 8*d G x ≤ 3*(Fintype.card V : ℝ) := by
  have hn := (failure_iff (fivefold G) _ fivefold_card).mp (Failure.amplify G hg)
  have hh : (fivefold G).CliqueFree 3 := tf_pull G h _
  refine ⟨?_,?_,?_⟩
  · by_contra! he
    apply hn
    apply five_sparse _ hh _ fivefold_card
    rw [fivefold_edges]; linarith only [he]
  · by_contra! he
    apply hn
    exact dense_stability _ _ fivefold_card hh (by rw [fivefold_edges]; exact he)
  · by_contra! he
    apply hn
    apply minimum_degree _ _ fivefold_card hh
    intro x
    have h1 := he x.1
    simp only [d,fivefold,Fintype.sum_prod_type,pull_a,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,←mul_sum]
    unfold d at h1
    push_cast
    linarith only [h1]

end
end Erdos23
