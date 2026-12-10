import Submission.QuotientBase
import Mathlib.Combinatorics.Hall.Finite

/-! Finite selection in disjoint fibres. Sparse constraints are imposed by deleting a
union of exceptional sets, never by assuming individual entries of a dense block. -/
namespace E713.Quotient
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X I A T : Type*} [Fintype X] [Fintype I] [Fintype A]

private theorem sdr (S : A → Finset X) (h : ∀ a, Fintype.card A ≤ (S a).card) : ∃ e : A ↪ X, ∀ a, e a ∈ S a := by
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' S).mp (fun t => by
    rcases t.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    · exact (card_le_univ t).trans ((h a).trans (card_le_card (subset_biUnion_of_mem _ ha))))
  exact ⟨⟨f,hf⟩,hs⟩

/-- Combine embeddings in disjoint pools when the group is a function of the label. -/
theorem grouped [DecidableEq I] (q : A → I) (C : I → Finset X) (S : A → Finset X)
    (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (hs : ∀ a, S a ⊆ C (q a))
    (h : ∀ a, Fintype.card {b // q b = q a} ≤ (S a).card) :
    ∃ e : A ↪ X, ∀ a, e a ∈ S a := by
  choose g hg using fun i => sdr (fun b : {b // q b = i} => S b.val) (fun b => by simpa only [b.prop] using h b.val)
  let f (a : A) := g (q a) ⟨a,rfl⟩
  have hf (a) : f a ∈ S a := hg _ _
  refine ⟨⟨f,?_⟩,hf⟩; intro a b he
  have eq : q a = q b := by by_contra hn; exact disjoint_left.mp (hd _ _ hn) (hs _ (hf a)) (he ▸ hs _ (hf b))
  have aux (i j : I) (e : i=j) (b : A) (hb : q b = i) : g i ⟨b,hb⟩ = g j ⟨b,hb.trans e⟩ := by subst j; rfl
  have hb : f b = g (q a) ⟨b,eq.symm⟩ := aux _ _ eq.symm b rfl
  exact congrArg Subtype.val ((g _).injective (he.trans hb))

/-- Extend a partially fixed injection on labels satisfying `P`, provided each
remaining pool pays for *all* labels. -/
theorem extendOn (P : A → Prop) [DecidablePred P] (f : {a // P a} ↪ X) (S : A → Finset X)
    (large : ∀ a, ¬ P a → Fintype.card A ≤ (S a).card) :
    ∃ e : A ↪ X, (∀ a : {a // P a}, e a.val = f a) ∧ ∀ a, ¬ P a → e a ∈ S a := by
  let U := univ.map f
  obtain ⟨g,hg⟩ := sdr (fun b : {a // ¬ P a} => S b.val \ U) (fun b => by
    have ha := large _ b.prop; have hb := card_le_card_sdiff_add_card (s := S b.val) (t := U)
    rw [Fintype.card_subtype_compl]; have hu : U.card = Fintype.card {a // P a} := by simp [U]
    omega)
  let e (a : A) := if h : P a then f ⟨a,h⟩ else g ⟨a,h⟩
  have hf (a) : f a ∈ U := mem_map.mpr ⟨a,mem_univ _,rfl⟩
  have hn (b) := (mem_sdiff.mp (hg b)).2
  refine ⟨⟨e,?_⟩,fun a => dif_pos a.prop,fun a h => ?_⟩
  · intro a b he; dsimp only [e] at he
    split_ifs at he with ha hb hb
    · exact congrArg Subtype.val (f.injective he)
    · exact False.elim (hn _ (he ▸ hf _))
    · exact False.elim (hn _ (he.symm ▸ hf _))
    · exact congrArg Subtype.val (g.injective he)
  · change e a ∈ S a; rw [show e a = _ from dif_neg h]; exact (mem_sdiff.mp (hg _)).1

def nonNbr (G : SimpleGraph X) (A : Finset X) (x : X) := A.filter (fun y => ¬ G.Adj x y)

theorem miss_sum (G : SimpleGraph X) (A B : Finset X) : miss G A B = ∑ x ∈ A, ((nonNbr G B x).card : ℝ) := by
  unfold miss mass; apply sum_congr rfl; intro x _
  simp only [nonNbr,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply sum_congr rfl; intro y _; unfold entry; split_ifs <;> norm_num <;> contradiction

def badRow (G : SimpleGraph X) (A B : Finset X) :=
  A.filter (fun x => (B.card : ℝ) < 1000 * (nonNbr G B x).card)

theorem badRow_size (G : SimpleGraph X) {A B : Finset X} (hB : 0 < B.card) (hd : Dense G A B) :
    1000 * ((badRow G A B).card : ℝ) ≤ A.card := by
  let F := badRow G A B
  have hm : ∑ x ∈ F, ((nonNbr G B x).card : ℝ) ≤ miss G A B := by
    rw [miss_sum]; exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => by positivity
  have hh := sum_le_sum (s := F) (f := fun _ => (B.card : ℝ)) (g := fun x => 1000 * (nonNbr G B x).card)
    (fun x hx => ((mem_filter.mp hx).2 : (B.card:ℝ) < _).le)
  simp only [sum_const,nsmul_eq_mul,← mul_sum] at hh
  change 1000000 * miss G A B ≤ _ at hd
  change 1000 * (F.card : ℝ) ≤ _
  exact le_of_mul_le_mul_right (by nlinarith only [hh,hm,hd] : 1000*(F.card:ℝ)*(B.card:ℝ) ≤ A.card*(B.card:ℝ)) (by exact_mod_cast hB : 0 < (B.card:ℝ))

/-- Bound all deletions in a bounded list of tests at once. -/
theorem survivors (s : Finset X) (t : Finset T) (bad : T → Finset X) (c : ℝ)
    (hb : ∀ i ∈ t, ((bad i).card : ℝ) ≤ c) :
    (s.card : ℝ) - t.card*c ≤ ((s \ t.biUnion bad).card : ℝ) := by
  have ha : ((t.biUnion bad).card : ℝ) ≤ ∑ i ∈ t, ((bad i).card : ℝ) := by exact_mod_cast (card_biUnion_le : (t.biUnion bad).card ≤ _)
  have hh := sum_le_sum hb
  have hs : (s.card : ℝ) ≤ (s \ t.biUnion bad).card + ((t.biUnion bad).card : ℝ) := by exact_mod_cast card_le_card_sdiff_add_card
  simp only [sum_const,nsmul_eq_mul] at hh; linarith

end
end E713.Quotient
