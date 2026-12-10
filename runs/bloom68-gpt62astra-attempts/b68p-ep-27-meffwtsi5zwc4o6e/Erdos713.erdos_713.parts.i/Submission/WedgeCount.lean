import Submission.WedgeFlags

/-! Exact ordered-wedge identities and the tail bound on intersections of sampled flags. -/
namespace E713.Wedge
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] (G : SimpleGraph X)

def high (t : ℕ) (f : Edge X) (z : X) := t ≤ co G f.1 z
def external (τ : ℝ) (t : ℕ) (f : Edge X) (z : X) := t ≤ ((nb G f.1 ∩ nb G z) \ near G τ f.2).card

private theorem weight_eq (P : Edge X → X → Prop) : weight G P =
    ∑ a, ∑ b, ∑ z, if G.Adj a b ∧ G.Adj b z ∧ z ≠ a ∧ P (a,b) z then 1 else 0 := by
  unfold weight dirs; rw [sum_filter, ← univ_product_univ, sum_product' _ _ (fun a b => if G.Adj a b then (ports G P (a,b)).card else 0)]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  by_cases hab : G.Adj a b
  · simp [hab, ports,nb,filter_filter]
  · simp [hab]

theorem weight_high (t) : weight G (high G t) = tail G t := by
  rw [weight_eq,tail]; apply sum_congr rfl; intro a _; rw [sum_comm]; apply sum_congr rfl; intro z _
  by_cases h : a ≠ z ∧ t ≤ co G a z
  · rw [if_pos h,← card_filter]; unfold co; congr 1; ext b; simp [high,h.1.symm,h.2,G.adj_comm b z]
  · simp only [if_neg h]; apply sum_eq_zero; intro b _; apply if_neg; rintro ⟨_,_,hne,hc⟩; exact h ⟨hne.symm,hc⟩

theorem weight_external (τ t) : weight G (external G τ t) = badWedges G τ t := by
  rw [weight_eq,sum_comm,badWedges]; apply sum_congr rfl; intro b _
  unfold nb; rw [sum_filter]; apply sum_congr rfl; intro a _; rw [sum_filter]
  by_cases h : G.Adj b a
  · simp only [h, if_true]; apply sum_congr rfl; intro z _; by_cases hz : G.Adj b z <;>
      simp [h.symm,hz,external,nb,ne_comm]
  · simp [h,show ¬G.Adj a b from fun e => h e.symm]

variable {G} {P : Edge X → X → Prop} {a m : ℕ} (A : Pool G P a m)

theorem shared_spec {f g : Edge X} {z} (h : z ∈ shared G P f g) :
    f ≠ g ∧ z ∈ ports G P f ∧ z ∈ ports G P g := by
  by_cases e : f=g <;> simp_all [shared]

def neighbors (R : Finset (Edge X)) (Z : Edge X → Edge X → Finset X) (f : Edge X) :=
  R.filter (fun g => (Z f g).Nonempty)

def pairCount (R : Finset (Edge X)) (Z : Edge X → Edge X → Finset X) := ∑ f ∈ R, (neighbors R Z f).card

theorem Pool.mass_le_tail (t) : (∑ f ∈ A.F, ∑ g ∈ A.F, (shared G P f g).card) ≤
    tail G t + t * pairCount A.F (shared G P) := by
  let T (x y : X) := if x ≠ y ∧ t ≤ co G x y then co G x y else 0
  have tr (w : X → ℕ) : ∑ f ∈ A.F, w f.2 ≤ ∑ x, w x := by
    rw [← sum_image A.cinj]; exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h₁ : ∑ f ∈ A.F, ∑ g ∈ A.F, T f.2 g.2 ≤ tail G t := by
    exact (sum_le_sum fun f _ => tr (T f.2)).trans (tr fun x => ∑ y, T x y)
  have hp (f) (hf : f ∈ A.F) (g) (hg : g ∈ A.F) : (shared G P f g).card ≤ T f.2 g.2 +
      (if (shared G P f g).Nonempty then t else 0) := by
    by_cases he : (shared G P f g).Nonempty
    · obtain ⟨z,hz⟩ := he
      have hn := (shared_spec hz).1
      have hne : f.2 ≠ g.2 := fun e => hn (A.cinj hf hg e)
      have hc : (shared G P f g).card ≤ co G f.2 g.2 := card_le_card fun x hx =>
        mem_inter.mpr ⟨mem_nb.mpr (mem_ports.mp (shared_spec hx).2.1).1,mem_nb.mpr (mem_ports.mp (shared_spec hx).2.2).1⟩
      dsimp [T]; split_ifs <;> grind
    · simp [not_nonempty_iff_eq_empty.mp he]
  have hs := sum_le_sum fun f hf => sum_le_sum (hp f hf)
  simp only [sum_add_distrib,sum_ite,sum_const,smul_eq_mul,mul_zero,add_zero,← sum_mul] at hs
  unfold pairCount neighbors; rw [mul_comm t]; exact hs.trans (Nat.add_le_add_right h₁ _)

end
end E713.Wedge
