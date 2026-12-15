import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cuts in a finite graph -/

open SimpleGraph Finset

namespace Erdos23
noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
/-- Indicator of adjacency, as a real number. -/
def a (x y : V) : ℝ := if G.Adj x y then 1 else 0

omit [Fintype V] in
lemma a_symm (x y : V) : a G x y = a G y x := by
  classical
  simp [a, adj_comm]

omit [Fintype V] in
@[simp] lemma a_diag (x : V) : a G x x = 0 := by simp [a]

omit [Fintype V] in
lemma triangle (h : G.CliqueFree 3) (x y z : V) : a G x y * a G x z * a G y z = 0 := by
  classical
  by_cases h₁ : G.Adj x y
  · by_cases h₂ : G.Adj x z
    · have h₃ : ¬ G.Adj y z := fun hyz => h {x,y,z} (is3Clique_triple_iff.mpr ⟨h₁,h₂,hyz⟩)
      simp [a, h₃]
    · simp [a, h₂]
  · simp [a, h₁]

/-- Real degree and edge count. -/
def d (x : V) : ℝ := ∑ y, a G x y

open scoped Classical in
def edges : ℝ := G.edgeFinset.card

lemma sum_d : ∑ x, d G x = 2 * edges G := by
  classical
  unfold d a edges
  rw [← Fintype.sum_prod_type' (fun x y => if G.Adj x y then (1 : ℝ) else 0)]
  simp only [sum_boole]
  exact_mod_cast G.two_mul_card_edgeFinset.symm

/-- Four times the expected number of monochromatic edges under independent
random signs of prescribed means. -/
def loss (f : V → ℝ) : ℝ := ∑ x, ∑ y, a G x y * (1 + f x * f y)

open scoped Classical in
def CanDelete (k : ℕ) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ k

lemma affine_update [DecidableEq V] (f : V → ℝ) (v : V) :
    (1 + f v) * loss G (Function.update f v 1) +
    (1 - f v) * loss G (Function.update f v (-1)) = 2 * loss G f := by
  classical
  unfold loss
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : x = v <;> by_cases hy : y = v <;> simp [hx, hy, Function.update] <;> ring

lemma improve [DecidableEq V] (f : V → ℝ) (v : V) (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1) :
    ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ loss G (Function.update f v t) ≤ loss G f := by
  classical
  by_cases hp : loss G (Function.update f v 1) ≤ loss G f
  · exact ⟨1, Or.inl rfl, hp⟩
  refine ⟨-1, Or.inr rfl, ?_⟩
  by_contra hn
  let u := loss G (Function.update f v 1)
  let w := loss G (Function.update f v (-1))
  have h₁ : loss G f < min u w := lt_min (lt_of_not_ge hp) (lt_of_not_ge hn)
  have h₂ := mul_le_mul_of_nonneg_left (min_le_left u w) (show 0 ≤ 1 + f v by linarith [(hf v).1])
  have h₃ := mul_le_mul_of_nonneg_left (min_le_right u w) (show 0 ≤ 1 - f v by linarith [(hf v).2])
  have h₄ : (1 + f v) * u + (1 - f v) * w = 2 * loss G f := affine_update G f v
  linarith only [h₁, h₂, h₃, h₄]

lemma roundOn (S : Finset V) (f : V → ℝ) (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1) :
    ∃ g, loss G g ≤ loss G f ∧ (∀ x, -1 ≤ g x ∧ g x ≤ 1) ∧
      ∀ x ∈ S, g x = 1 ∨ g x = -1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨f, le_rfl, hf, by simp⟩
  | @insert v S hv ih =>
    obtain ⟨g,hg,hg',hS⟩ := ih
    obtain ⟨t,ht,hw⟩ := improve G g v hg'
    refine ⟨Function.update g v t, hw.trans hg, ?_, ?_⟩
    · intro x
      by_cases hx : x = v
      · subst x; rcases ht with rfl | rfl <;> simp
      · simpa only [Function.update_of_ne hx] using hg' x
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simpa
      · have hne : x ≠ v := by rintro rfl; contradiction
        simpa only [Function.update_of_ne hne] using hS x hx

lemma canDelete_of_subgraph (k : ℕ) (H : SimpleGraph V) (hH : H ≤ G) (hb : H.IsBipartite)
    (he : edges G ≤ k + edges H) : CanDelete G k := by
  classical
  refine ⟨H, hH, hb, ?_⟩
  rw [card_sdiff_of_subset (edgeFinset_mono hH), Nat.sub_le_iff_le_add]
  unfold edges at he
  exact_mod_cast he

lemma edges_gap (H : SimpleGraph V) (k : ℕ) (he : k + edges H < edges G) :
    k + edges H + 1 ≤ edges G := by
  classical
  unfold edges at he ⊢
  have hn : k + H.edgeFinset.card < G.edgeFinset.card := by exact_mod_cast he
  have hh : k + H.edgeFinset.card + 1 ≤ G.edgeFinset.card := hn
  exact_mod_cast hh

lemma canDelete_of_loss_lt (k : ℕ) (f : V → ℝ) (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1)
    (hc : loss G f < 4 * ((k : ℝ) + 1)) : CanDelete G k := by
  classical
  obtain ⟨s,hs,_,ht⟩ := roundOn G univ f hf
  let S := {x | s x = 1}
  let H := G.between S Sᶜ
  have hH : H ≤ G := between_le
  have eq : loss G s + 2 * (∑ x, d H x) = 2 * (∑ x, d G x) := by
    unfold loss d
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rcases ht x (mem_univ _) with hx | hx <;>
      rcases ht y (mem_univ _) with hy | hy <;>
        norm_num [a, H, between_adj, S, hx, hy]
  rw [sum_d, sum_d] at eq
  apply canDelete_of_subgraph G k H hH (between_isBipartite disjoint_compl_right)
  by_contra! he
  have he' := edges_gap G H k he
  linarith

lemma canDelete_of_loss (k : ℕ) (f : V → ℝ) (hf : ∀ x, -1 ≤ f x ∧ f x ≤ 1)
    (hc : loss G f ≤ 4 * k) : CanDelete G k := by
  apply canDelete_of_loss_lt G k f hf
  linarith

theorem sparse (k : ℕ) (h : edges G ≤ 2 * k) : CanDelete G k := by
  classical
  apply canDelete_of_loss G k (fun _ => 0) (by simp)
  have h' := sum_d G
  unfold d at h'
  simp only [loss, zero_mul, add_zero, mul_one]
  linarith

/-- The number of edges incident to the neighborhood of a vertex (assuming no triangles). -/
def q (x : V) := ∑ y, a G x y * d G y

lemma sum_q : ∑ x, q G x = ∑ x, d G x ^ 2 := by
  classical
  unfold q
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul, sq]
  congr 1
  exact sum_congr rfl fun x _ => a_symm G x y

lemma neigh_loss (h : G.CliqueFree 3) (x : V) :
    loss G (fun y => 1 - 2 * a G x y) = 4 * (edges G - q G x) := by
  classical
  have h₁ : (∑ y, ∑ z, a G y z * a G x y) = q G x := by
    simp only [q, d, ← sum_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have h₂ : (∑ y, ∑ z, a G y z * a G x z) = q G x := by
    rw [sum_comm, ← h₁]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => by rw [a_symm G z y]
  have h₃ := sum_d G
  unfold d at h₃
  calc
    _ = ∑ y, ∑ z, (2 * a G y z - 2 * (a G y z * a G x y) - 2 * (a G y z * a G x z)) := by
      refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
      linarith only [triangle G h x y z]
    _ = _ := by
      simp only [sum_sub_distrib, ← mul_sum, h₁, h₂, h₃]
      ring

theorem of_large_q (h : G.CliqueFree 3) (k : ℕ) (x : V) (hx : edges G ≤ k + q G x) :
    CanDelete G k := by
  classical
  refine canDelete_of_loss G k (fun y => 1 - 2 * a G x y) ?_ ?_
  · intro y; by_cases ht : G.Adj x y <;> norm_num [a, ht]
  · rw [neigh_loss G h]; linarith

theorem of_large_sum_sq (h : G.CliqueFree 3) (k : ℕ)
    (hd : (Fintype.card V : ℝ) * (edges G - k) ≤ ∑ y, d G y ^ 2) : CanDelete G k := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have hm := sum_d G
    simp at hm
    apply sparse; rw [hm]; positivity
  | inr hV =>
    by_contra hdel
    have hx : ∀ x, q G x < edges G - k := by
      intro x
      by_contra! hx
      exact hdel (of_large_q G h k x (by linarith))
    have ht := sum_lt_sum_of_nonempty (s := (univ : Finset V)) univ_nonempty
      (fun x _ => hx x)
    rw [sum_q, sum_const, card_univ, nsmul_eq_mul] at ht
    exact hd.not_gt ht

theorem dense (h : G.CliqueFree 3) (n : ℕ) (hv : Fintype.card V = 5 * n)
    (he : 5 * (n : ℝ)^2 ≤ edges G) : CanDelete G (n^2) := by
  classical
  apply of_large_sum_sq G h
  have ha := sum_le_sum (s := (univ : Finset V))
    (f := fun y => (4 * n : ℝ) * d G y - 4 * n^2) (g := fun y => d G y ^ 2)
    (fun y _ => by nlinarith [sq_nonneg (d G y - 2 * n)])
  rw [sum_sub_distrib, ← mul_sum, sum_d, sum_const, card_univ, nsmul_eq_mul, hv] at ha
  rw [hv]
  push_cast at *
  nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]

/-- Conditions any counterexample on `5 * n` vertices must satisfy. -/
structure Bad (n : ℕ) : Prop where
  card : Fintype.card V = 5 * n
  tf : G.CliqueFree 3
  lower : 2 * (n : ℝ)^2 < edges G
  upper : edges G < 5 * (n : ℝ)^2
  neigh : ∀ x, q G x < edges G - (n : ℝ)^2
  all : ∀ f : V → ℝ, (∀ x, -1 ≤ f x ∧ f x ≤ 1) → 4 * (n : ℝ)^2 < loss G f

lemma bad_of_not_canDelete (n : ℕ) (hv : Fintype.card V = 5 * n) (h : G.CliqueFree 3)
    (hd : ¬ CanDelete G (n^2)) : Bad G n := by
  refine ⟨hv, h, ?_, ?_, ?_, ?_⟩
  · by_contra! he
    exact hd (sparse G _ (by simpa using he))
  · exact lt_of_not_ge fun he => hd (dense G h n hv he)
  · intro x
    by_contra! he
    exact hd (of_large_q G h _ x (by push_cast; linarith))
  · intro f hf
    by_contra! he
    exact hd (canDelete_of_loss G _ f hf (by simpa using he))

end
end Erdos23
