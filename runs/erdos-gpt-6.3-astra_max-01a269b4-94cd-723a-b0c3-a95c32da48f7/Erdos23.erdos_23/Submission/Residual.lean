import Submission.Scale

/-! # Residual cut inequalities

Consider a counterexample of minimum order, allowing all orders via the blow-up
lemma. On any nonempty set of vertices we can prescribe signs; on its complement
we know the sharp bound, and we may use either orientation of the resulting cut.
This gives a restriction depending only on the prescribed part.
-/
open SimpleGraph Finset
namespace Erdos23
noncomputable section
open Pentagon
variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- Four times the number of edges crossing a cut inside `S`, for genuine signs. -/
def partialCut (S : Finset V) (f : V → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, a G x y * (1 - f x * f y)

/-- Restrictions on partial cuts in a minimal counterexample. -/
def Residual : Prop := ∀ S : Finset V, S.Nonempty → ∀ f : V → ℝ,
    (∀ x ∈ S, -1 ≤ f x ∧ f x ≤ 1) →
    4 * (Fintype.card V : ℝ)^2 + 25 * partialCut G S f <
      4 * ((Fintype.card V : ℝ) - S.card)^2 + 50 * ∑ x ∈ S, d G x

lemma join_identity [DecidableEq V] (S : Finset V) (f g : V → ℝ) :
    loss G (fun x => if x ∈ S then f x else g x) +
    loss G (fun x => if x ∈ S then f x else -g x) + 2*partialCut G S f =
      2 * (∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, a G x y * (1 + g x * g y)) +
      4 * ∑ x ∈ S, d G x := by
  let P (x y : V) := a G x y *
    (1 + (if x ∈ S then f x else g x) * (if y ∈ S then f y else g y)) +
    a G x y * (1 + (if x ∈ S then f x else -g x) * (if y ∈ S then f y else -g y))
  let M (U T : Finset V) := ∑ x ∈ U, ∑ y ∈ T, P x y
  have decomp (U : Finset V) : M U univ = M U S + M U Sᶜ := by
    unfold M
    rw [←sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_add_sum_compl S (P x)).symm
  have hh : M univ univ = M S S + M S Sᶜ + (M Sᶜ S + M Sᶜ Sᶜ) := by
    rw [←decomp,←decomp]
    exact (sum_add_sum_compl S (fun x => ∑ y, P x y)).symm
  have h1 : M S S + 2*partialCut G S f = 4 * ∑ x ∈ S, ∑ y ∈ S, a G x y := by
    unfold M partialCut
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [P,if_pos hx,if_pos hy]; ring
  have h2 : M S Sᶜ = 2 * ∑ x ∈ S, ∑ y ∈ Sᶜ, a G x y := by
    unfold M
    simp only [mul_sum]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [P,if_pos hx,if_neg (mem_compl.mp hy)]; ring
  have h3 : M Sᶜ S = M S Sᶜ := by
    unfold M
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    unfold P; rw [a_symm G y x]; ring
  have h4 : M Sᶜ Sᶜ = 2 * ∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, a G x y * (1+g x*g y) := by
    unfold M
    simp only [mul_sum]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [P,if_neg (mem_compl.mp hx),if_neg (mem_compl.mp hy)]; ring
  have h5 : ∑ x ∈ S, d G x = (∑ x ∈ S, ∑ y ∈ S, a G x y) +
      ∑ x ∈ S, ∑ y ∈ Sᶜ, a G x y := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_add_sum_compl S (a G x)).symm
  unfold loss
  rw [←sum_add_distrib]
  have he : M univ univ = ∑ x, ((∑ y, a G x y *
      (1 + (if x ∈ S then f x else g x) * (if y ∈ S then f y else g y))) +
    ∑ y, a G x y * (1 + (if x ∈ S then f x else -g x) * (if y ∈ S then f y else -g y))) :=
    sum_congr rfl fun _ _ => sum_add_distrib
  rw [←he]
  linarith only [hh,h1,h2,h3,h4,h5]

/-- A smaller graph cannot be a counterexample. -/
def Smaller (m : ℕ) : Prop := ∀ (W : Type) [Fintype W], Fintype.card W < m →
  ∀ H : SimpleGraph W, H.CliqueFree 3 → ¬ Failure H

lemma residual_of_smallest (h : G.CliqueFree 3) (hf : Failure G)
    (hmin : Smaller (Fintype.card V)) : Residual G := by
  classical
  intro S hs f hbound
  let T := Sᶜ
  let W := {x // x ∈ T}
  let H := G.comap (fun x : W => x.val)
  have hcard : Fintype.card W = T.card := Fintype.card_coe T
  have hT : T.card + S.card = Fintype.card V := by
    unfold T; rw [card_compl]; exact Nat.sub_add_cancel (card_le_univ S)
  have hc : Fintype.card W < Fintype.card V := by
    have hp := card_pos.mpr hs
    omega
  have hno := hmin W hc H (tf_pull G h _)
  unfold Failure at hno
  push Not at hno
  obtain ⟨g,hg,hg'⟩ := hno
  let v (x : V) := if hx : x ∈ T then g ⟨x,hx⟩ else 0
  have hv (x : V) (hx : x ∉ S) : -1 ≤ v x ∧ v x ≤ 1 := by
    have ht : x ∈ T := mem_compl.mpr hx
    simpa only [v,dif_pos ht] using hg ⟨x,ht⟩
  have he : ∑ x ∈ T, ∑ y ∈ T, a G x y * (1 + v x * v y) = loss H g := by
    unfold loss
    rw [sum_subtype T (p := fun x => x ∈ T) (fun _ => Iff.rfl)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_subtype T (p := fun x => x ∈ T) (fun _ => Iff.rfl)]
    refine sum_congr rfl fun y _ => ?_
    simp only [v,H,pull_a,dif_pos x.property,dif_pos y.property]
  have h1 := hf (fun x => if x ∈ S then f x else v x) (by
    intro x; split
    · exact hbound x ‹_›
    · exact hv x ‹_›)
  have h2 := hf (fun x => if x ∈ S then f x else -v x) (by
    intro x; split
    · exact hbound x ‹_›
    · have hh := hv x ‹_›; constructor <;> linarith)
  have he' := join_identity G S f v
  have heq : (Fintype.card W : ℝ) = (Fintype.card V : ℝ) - S.card := by
    rw [eq_sub_iff_add_eq,hcard]; exact_mod_cast hT
  rw [heq] at hg'
  unfold T at he
  rw [he] at he'
  linarith only [h1,h2,he',hg']

lemma Residual.degree (h : Residual G) (x : V) :
    4*(Fintype.card V : ℝ) - 2 < 25*d G x := by
  classical
  have hx := h {x} (singleton_nonempty _) (fun _ => 1) (by norm_num)
  simp [partialCut] at hx
  linarith only [hx]

lemma Residual.failure (h : Residual G) [Nonempty V] : Failure G := by
  intro f hf
  have hx := h univ univ_nonempty f (fun x _ => hf x)
  have ht : partialCut G univ f + loss G f = 2 * ∑ x, d G x := by
    simp only [partialCut,loss,d,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  simp only [card_univ,sub_self,zero_pow (by decide : 2≠0)] at hx
  linarith only [hx,ht]

end
end Erdos23
