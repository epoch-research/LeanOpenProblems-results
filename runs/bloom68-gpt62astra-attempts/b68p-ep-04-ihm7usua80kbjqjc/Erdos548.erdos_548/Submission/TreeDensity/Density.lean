import Submission.TreeDensity.Stopping

/-! At a fixed arc, complementary subsets have the same gap weight. Two
successful disjoint components give a copy with the specified pin. -/
namespace Erdos548.AverageStopping
open Finset SimpleGraph
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

def supported (G : SimpleGraph V) (T : SimpleGraph W) (c d : W) (x y : V) : Prop :=
  ∃ f : T.Copy G, f c = x ∧ f d = y

def badPins (G : SimpleGraph V) (T : SimpleGraph W) (c d : W) : ℕ := by
  classical
  exact ∑ x, ∑ y ∈ G.neighborFinset x, if supported G T c d x y then 0 else 1

omit [Fintype V] [Fintype W] in
private theorem mass_plus {α : Type*} [DecidableEq α] (U : Finset α) (f g : Finset α → ℕ) :
    mass U (fun S => f S + g S) = mass U f + mass U g := by simp [mass, mul_add, sum_add_distrib]

/-- Quantitative pinned-edge strengthening for any edge, in either specified orientation. -/
theorem pinned_bound (G : SimpleGraph V) (T : SimpleGraph W) (ht : T.IsTree) (c d : W) (hcd : T.Adj c d) :
    badPins G T c d ≤ (Fintype.card W - 2) * Fintype.card V := by
  classical
  obtain ⟨L,hc,hd,htL,htR,cut⟩ := tree_split T ht c d hcd
  let P := fits G (T.induce L) ⟨c,hc⟩
  let Q := fits G (T.induce Lᶜ) ⟨d,hd⟩
  let fac := (Fintype.card V - 1).factorial
  let val (x y : V) : ℕ := if supported G T c d x y then 0 else 1
  have arc (x y : V) (hxy : G.Adj x y) : val x y * fac ≤
      mass ((univ.erase x).erase y) (miss (P x)) + mass ((univ.erase x).erase y) (miss (Q y)) := by
    by_cases hp : supported G T c d x y
    · simp [val,hp]
    simp only [val, if_neg hp, one_mul]
    let U := (univ.erase x).erase y
    have hy : y ∈ univ.erase x := mem_erase.mpr ⟨hxy.ne', mem_univ _⟩
    have cardU : U.card + 1 = Fintype.card V - 1 := by
      have pos := card_pos.mpr (show (univ.erase x).Nonempty from ⟨y,hy⟩)
      simp only [U, card_erase_of_mem hy, card_erase_of_mem (mem_univ x), card_univ] at *; omega
    have H : mass U (fun _ => 1) ≤ mass U (fun S => miss (P x) S + miss (Q y) (U \ S)) := by
      apply mass_mono; intro S hS
      by_cases l : P x S
      · by_cases r : Q y (U \ S)
        · have noY := (subset_erase.mp hS).2
          have hin : U ⊆ univ.erase x := erase_subset _ _
          have disj : Disjoint S (insert y (U \ S)) := by
            apply disjoint_insert_right.mpr; exact ⟨noY, disjoint_left.mpr fun a ha hb => (mem_sdiff.mp hb).2 ha⟩
          obtain ⟨f,hf,hg,_⟩ := paste_pinned G T hc hd cut (hS.trans hin)
            (insert_subset hy (sdiff_subset.trans hin)) (notMem_erase _ _) disj (mem_insert_self y _) hxy l
            (mono_fits G (T.induce Lᶜ) ⟨d,hd⟩ y (subset_insert y _) r)
          exact (hp ⟨f,hf,hg⟩).elim
        · simp [miss,r]
      · simp [miss,l]
    simpa only [fac, mass_one, cardU, mass_plus, mass_dual, U] using H
  have flip : (∑ x, ∑ y ∈ G.neighborFinset x, mass ((univ.erase x).erase y) (miss (Q y))) = bill G Q := by
    unfold bill; simp_rw [G.neighborFinset_eq_filter, sum_filter]; rw [sum_comm]
    apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _
    rw [erase_right_comm (a := x) (b := y), G.adj_comm x y]
  have H : badPins G T c d * fac ≤ bill G P + bill G Q := calc
    _ = ∑ x, ∑ y ∈ G.neighborFinset x, val x y * fac := by simp only [badPins,val,sum_mul]
    _ ≤ ∑ x, ∑ y ∈ G.neighborFinset x,
          (mass ((univ.erase x).erase y) (miss (P x)) + mass ((univ.erase x).erase y) (miss (Q y))) :=
      sum_le_sum fun x _ => sum_le_sum fun y hy => arc _ _ ((G.mem_neighborFinset x y).mp hy)
    _ = _ := by simp only [sum_add_distrib, flip, bill]
  have hcard : Fintype.card L + Fintype.card ↥Lᶜ = Fintype.card W := by
    simpa using (card_filter_add_card_filter_not (s := (univ : Finset W)) (fun x => x ∈ L))
  have posL := Fintype.card_pos_iff.mpr (show Nonempty L from ⟨⟨c,hc⟩⟩)
  have posR := Fintype.card_pos_iff.mpr (show Nonempty ↥Lᶜ from ⟨⟨d,hd⟩⟩)
  have hsum := H.trans (add_le_add (stopping G _ htL ⟨c,hc⟩) (stopping G _ htR ⟨d,hd⟩))
  rw [← Nat.add_mul, show Fintype.card L-1 + (Fintype.card ↥Lᶜ-1) = Fintype.card W-2 by omega] at hsum
  apply Nat.le_of_mul_le_mul_right (c := fac) _ (Nat.factorial_pos _)
  simpa only [unit,fac,Nat.mul_assoc] using hsum

/-- The strict-density Erdős–Sós theorem, without restrictions on the tree or host. -/
theorem sharp [Nonempty V] (G : SimpleGraph V) (T : SimpleGraph W) (ht : T.IsTree)
    (h : (Fintype.card W - 2) * Fintype.card V < 2 * G.edgeSet.ncard) : T.IsContained G := by
  classical
  rcases subsingleton_or_nontrivial W with hW | hW
  · exact ⟨⟨⟨fun _ => Classical.arbitrary V, fun {u v} hij => (hij.ne (Subsingleton.elim u v)).elim⟩,
      fun i j _ => Subsingleton.elim i j⟩⟩
  let c := Classical.arbitrary W
  obtain ⟨d,hcd⟩ := ht.connected.preconnected.exists_adj_of_nontrivial c
  by_contra hn
  have hbad (x y : V) : ¬ supported G T c d x y := fun ⟨f,_,_⟩ => hn ⟨f⟩
  have H := pinned_bound G T ht c d hcd
  simp only [badPins, if_neg (hbad _ _), sum_const, nsmul_one, Nat.cast_id, card_neighborFinset_eq_degree,
    G.sum_degrees_eq_twice_card_edges, edgeFinset_card, Set.fintypeCard_eq_ncard] at H
  omega

end
end Erdos548.AverageStopping
