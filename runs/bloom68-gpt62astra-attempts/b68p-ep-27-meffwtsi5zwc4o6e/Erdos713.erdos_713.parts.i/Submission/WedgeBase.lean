import Submission.Count

/-! Elementary finite selection and double-counting tools for the wedge estimates. -/
namespace E713.Wedge
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X I J : Type*}

@[simp] theorem mem_nb [Fintype X] {G : SimpleGraph X} {x y : X} : y ∈ nb G x ↔ G.Adj x y := by
  simp [nb]

def hits (T : Finset I) (S : I → Finset X) (W : Finset X) := T.filter (fun i => ∃ x ∈ W, x ∈ S i)

@[simp] theorem mem_hits {T : Finset I} {S : I → Finset X} {W : Finset X} {i} :
    i ∈ hits T S W ↔ i ∈ T ∧ ∃ x ∈ W, x ∈ S i := by simp [hits]

theorem card_hits {T : Finset I} {S : I → Finset X} {W : Finset X} {D : ℕ}
    (h : ∀ x ∈ W, (T.filter (fun i => x ∈ S i)).card ≤ D) : (hits T S W).card ≤ W.card * D := by
  have e : hits T S W ⊆ W.biUnion (fun x => T.filter (fun i => x ∈ S i)) := by simp [subset_iff]; grind
  calc _ ≤ _ := (card_le_card e).trans card_biUnion_le
       _ ≤ ∑ _ ∈ W, D := sum_le_sum h
       _ = _ := by simp

theorem outside {A B : Finset X} (h : B.card < A.card) : ∃ x ∈ A, x ∉ B := by
  by_contra! hn; exact h.not_ge (card_le_card hn)

theorem flip_count (A : Finset I) (B : Finset J) (R : I → J → Prop) :
    ∑ i ∈ A, (B.filter (R i)).card = ∑ j ∈ B, (A.filter (R · j)).card := by
  simp only [card_filter]; exact sum_comm

/-- An averaged extension step, with an integer reciprocal density. -/
theorem popular {A : Finset I} {B : Finset J} {R : I → J → Prop} {d : ℕ}
    (hb : B.Nonempty) (h : ∀ i ∈ A, B.card ≤ d * (B.filter (R i)).card) :
    ∃ j ∈ B, A.card ≤ d * (A.filter (R · j)).card := by
  by_contra! hn
  have h₁ := sum_le_sum h
  have h₂ := sum_lt_sum_of_nonempty hb hn
  simp only [sum_const, smul_eq_mul, ← mul_sum, flip_count A B R] at h₁ h₂
  nlinarith only [h₁,h₂]

/-- Select disjoint blocks, by excluding the union of the previously placed blocks. -/
theorem blocks [Fintype I] (P : I → Finset X → Prop) (b : ℕ)
    (pick : ∀ i W, W.card < Fintype.card I * b → ∃ V, V.card ≤ b ∧ Disjoint V W ∧ P i V)
    (hb : 0 < b) : ∃ V : I → Finset X, (∀ i, P i (V i)) ∧ ∀ i j, i ≠ j → Disjoint (V i) (V j) := by
  suffices ∀ T : Finset I, ∃ V : I → Finset X, (∀ i ∈ T, (V i).card ≤ b ∧ P i (V i)) ∧
      ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (V i) (V j) by
    obtain ⟨V,h,g⟩ := this univ; exact ⟨V, fun i => (h i (mem_univ _)).2, fun i j => g _ (mem_univ _) _ (mem_univ _)⟩
  intro T; induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    obtain ⟨V,hV,hdis⟩ := ih
    have ht : T.card < Fintype.card I := card_lt_univ_of_notMem hi
    have hW : (T.biUnion V).card < Fintype.card I * b := calc
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ T, b := sum_le_sum fun j hj => (hV j hj).1
      _ = _ := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_right ht hb
    obtain ⟨U,hb',hd,hP⟩ := pick i _ hW
    have hd' {j} (hj : j ∈ T) := hd.mono_right (subset_biUnion_of_mem V hj)
    refine ⟨Function.update V i U, ?_, ?_⟩
    · intro j hj; rcases mem_insert.mp hj with rfl|hj
      · simpa using And.intro hb' hP
      · simpa [ne_of_mem_of_not_mem hj hi] using hV j hj
    · intro j hj l hl hne
      by_cases ej : j = i
      · subst j; simpa [hne.symm] using hd' (mem_insert.mp hl |>.resolve_left hne.symm)
      by_cases el : l = i
      · subst l; simpa [hne] using (hd' (mem_insert.mp hj |>.resolve_left hne)).symm
      simpa [ej,el] using hdis _ ((mem_insert.mp hj).resolve_left ej) _ ((mem_insert.mp hl).resolve_left el) hne

/-- Greedy SDR; sufficient even when all witness pools are identical. -/
theorem sdr [Fintype I] (S : I → Finset X) (h : ∀ i, Fintype.card I ≤ (S i).card) :
    ∃ e : I ↪ X, ∀ i, e i ∈ S i := by
  obtain ⟨V,hV,hd⟩ := blocks (fun i V => ∃ x ∈ S i, V = {x}) 1 (by
    intro i W hw
    have hW : W.card < Fintype.card I := by simpa using hw
    obtain ⟨x,hx,hx'⟩ := outside (hW.trans_le (h i))
    exact ⟨{x}, by simp, by simpa using hx', x,hx,rfl⟩) (by decide)
  choose f hf he using hV
  refine ⟨⟨f,fun i j hij => ?_⟩,hf⟩
  by_contra hne
  simpa [he,hij] using hd i j hne

/-- A filter of popular rows captures a fixed fraction of the total. -/
theorem prune {A : Finset I} {w : I → ℕ} {m d D T : ℕ}
    (hc : A.card * T ≤ m) (hw : ∀ i ∈ A, w i ≤ D) (hm : m ≤ d * ∑ i ∈ A, w i) :
    m ≤ (2*d) * ((A.filter (fun i => T ≤ (2*d)*w i)).card * D) := by
  have hp (i) (hi : i ∈ A) : (2*d)*w i ≤ T + (if T ≤ (2*d)*w i then (2*d)*D else 0) := by
    split_ifs
    · exact le_add_left (Nat.mul_le_mul_left _ (hw _ hi))
    · omega
  have hs := sum_le_sum hp
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, sum_ite] at hs
  nlinarith only [hs,hc,hm]

end
end E713.Wedge
