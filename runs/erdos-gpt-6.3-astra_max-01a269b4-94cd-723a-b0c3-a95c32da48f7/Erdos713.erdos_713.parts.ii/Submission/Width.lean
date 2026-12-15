import Submission.Cross
import Submission.Lower

/-! ## Global restrictions on the width of local pieces -/

open SimpleGraph Filter Asymptotics

namespace Erdos713

variable {q k s : ℕ} {G : SimpleGraph (Fin q)} {H : SimpleGraph (Fin k)} {α c : ℝ}

open scoped Classical in
/-- An arithmetic test using the original graph, not just a critical subgraph. -/
def RequiredWidth (G : SimpleGraph (Fin q)) (s : ℕ) : Prop :=
  (squareGraph ⊑ G → 2 < s) ∧ (cubeBiclique ⊑ G → 3 < s) ∧
  ∀ r ≤ q, ∀ T : SimpleGraph (Fin r), T ⊑ G → 2 ≤ T.edgeFinset.card →
    T.edgeFinset.card + 2*s ≤ r*s

lemma required_width (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) (hi : α ∉ Set.range ((↑) : ℚ → ℝ))
    (hs : 0 < s) (hb : α*s ≤ 2*(s:ℝ)-1) : RequiredWidth G s := by
  classical
  have hp : (0:ℝ) < s := by exact_mod_cast hs
  have hu : α*s < 2*(s:ℝ)-1 := hb.lt_of_ne fun h => hi
    ⟨(2*(s:ℚ)-1)/s, by push_cast; exact (div_eq_iff hp.ne').mpr h.symm⟩
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · have h' : (2:ℝ) < s := by
      linarith [mul_le_mul_of_nonneg_right (lower_exponent_square h hc hf) hp.le]
    exact_mod_cast h'
  · have h' : (3:ℝ) < s := by
      linarith [mul_le_mul_of_nonneg_right (lower_exponent_cube h hc hf) hp.le]
    exact_mod_cast h'
  intro r _ T ht he
  have he' : (2:ℝ) ≤ T.edgeFinset.card := by exact_mod_cast he
  have hl := lower_exponent_strict he ht hc hf hi
  have hm := (div_lt_iff₀ (by linarith : (0:ℝ) < T.edgeFinset.card - 1)).mp
    (show (2-(r:ℝ)) / ((T.edgeFinset.card:ℝ)-1) < α - 2 by linarith)
  have h' : (T.edgeFinset.card:ℝ) + 2*s < r*(s:ℝ) + 1 := by
    linarith [mul_lt_mul_of_pos_right hm hp,
      mul_le_mul_of_nonneg_right hb (by linarith : (0:ℝ) ≤ T.edgeFinset.card - 1)]
  exact Nat.le_of_lt_succ (by exact_mod_cast h')

/-- Both a global high-degree exception bound and an attachment at a cut
supply tests of the width. The two tests can use different subgraphs. -/
def WidthTests (G : SimpleGraph (Fin q)) (H : SimpleGraph (Fin k)) : Prop :=
  ∀ s : ℕ, 0 < s → (FewHigh H s ∨ ∃ (x y : Fin k) (A : Set (Fin k)),
    Arm H x y A ∧ (H.Adj x y ∨ x = y) ∧
    tile H A x y ⊑ completeBipartiteGraph (Fin s) (Fin k)) → RequiredWidth G s

theorem width_reduction (hb : G.IsBipartite) (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) (hi : α ∉ Set.range ((↑) : ℚ → ℝ)) :
    ∃ k ≤ q, ∃ J : SimpleGraph (Fin k),
      J ⊑ G ∧ Critical J α ∧ Remaining J ∧ WidthTests G J := by
  obtain ⟨k,hk,J,hj,ht,hr⟩ := remaining_reduction hb hα hc hf hi
  refine ⟨k,hk,J,hj,ht,hr,?_⟩
  intro s hs h
  apply required_width hc hf hi hs
  rcases h with h | ⟨x,y,A,ha,hxy,hf'⟩
  · have hu := exponent_of_thick ht.thick hs (fun n _ => few_high_bound hs h n)
    rw [Nat.cast_add,Nat.cast_sub hs,Nat.cast_one] at hu
    linarith
  · have h1 : 1 < α := hα.1.lt_of_ne fun h => hi ⟨1, by push_cast; exact h⟩
    exact ht.arm_exponent h1 ha hxy hs (lt_of_lt_of_le (by decide) hr.order) hf'

/-- An upper witness for a residual subgraph. In the second alternative
only one of the pieces, together with the attachment vertices, needs to fit
in the biclique. -/
def LocalBound (H : SimpleGraph (Fin k)) (s : ℕ) := FewHigh H s ∨
  ∃ (x y : Fin k) (A : Set (Fin k)), Arm H x y A ∧ (H.Adj x y ∨ x = y) ∧
    tile H A x y ⊑ completeBipartiteGraph (Fin s) (Fin k)

/-- The witnesses of upper and lower growth can be in different parts
of the forbidden graph. There is no growth premise on any proper subgraph. -/
theorem rational_of_local_bounds (hb : G.IsBipartite)
    (ht : ∀ k ≤ q, ∀ J : SimpleGraph (Fin k), J ⊑ G → Remaining J →
      ∃ s > 0, LocalBound J s ∧ ¬ RequiredWidth G s)
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α ∈ Set.range ((↑) : ℚ → ℝ) := by
  by_contra hi
  obtain ⟨k,hk,J,hj,_,hr,hw⟩ := width_reduction hb hα hc hf hi
  obtain ⟨s,hs,hb',hne⟩ := ht k hk J hj hr
  exact hne (hw s hs hb')

/-- The lower witness is a four-cycle; individual upper witnesses are
allowed to involve just a single part of the subgraph. -/
theorem rational_of_local_two (hb : G.IsBipartite) (hl : squareGraph ⊑ G)
    (ht : ∀ k ≤ q, ∀ J : SimpleGraph (Fin k), J ⊑ G → Remaining J → LocalBound J 2)
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α ∈ Set.range ((↑) : ℚ → ℝ) := by
  refine rational_of_local_bounds hb ?_ hα hc hf
  intro k hk J hj hr
  exact ⟨2,by decide,ht k hk J hj hr,fun hw => (lt_irrefl 2) (hw.1 hl)⟩

/-- The analogous test for a forbidden graph containing `K₃,₃`. -/
theorem rational_of_local_three (hb : G.IsBipartite) (hl : cubeBiclique ⊑ G)
    (ht : ∀ k ≤ q, ∀ J : SimpleGraph (Fin k), J ⊑ G → Remaining J → LocalBound J 3)
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α ∈ Set.range ((↑) : ℚ → ℝ) := by
  refine rational_of_local_bounds hb ?_ hα hc hf
  intro k hk J hj hr
  exact ⟨3,by decide,ht k hk J hj hr,fun hw => (lt_irrefl 3) (hw.2.1 hl)⟩

end Erdos713
