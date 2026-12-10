import Submission.Proof713.AliasMixAPI

/-! Greedy disjoint finite blocks and the final forbidden-neighborhood estimate. -/
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos713.AliasFill
open AliasLow Erdos713.Seq

/-- Greedily add one entire (internally injective) block at a time. The
forbidden set always contains `base` and the images of all prior blocks. -/
theorem selectBlocks {A B V : Type*} [Fintype A] [Fintype B]
    (base : Finset V) (ok : A → (B → V) → Prop)
    (pick : ∀ i F, base ⊆ F → F.card ≤ base.card + (Fintype.card A - 1) * Fintype.card B →
      ∃ e : B ↪ V, ok i e ∧ ∀ d, e d ∉ F) :
    ∃ z : A × B ↪ V, (∀ i, ok i (fun d => z (i,d))) ∧ ∀ ab, z ab ∉ base := by
  let Good (s : Finset A) (q : A → B ↪ V) : Prop :=
    (∀ i ∈ s, ok i (q i) ∧ ∀ d, q i d ∉ base) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ d c, q i d ≠ q j c
  have sel (s : Finset A) : ∃ q, Good s q := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun i => (pick i base (Subset.rfl) (by omega)).choose, by simp [Good]⟩
    | @insert i s hi ih =>
      obtain ⟨q,hq,hd⟩ := ih
      let U := s.biUnion fun j => univ.image (q j)
      have hs : s.card ≤ Fintype.card A - 1 := by
        have h := card_le_univ (insert i s); rw [card_insert_of_notMem hi] at h; omega
      have hU : U.card ≤ (Fintype.card A - 1) * Fintype.card B := calc
        _ ≤ _ := card_biUnion_le
        _ ≤ ∑ _ ∈ s, Fintype.card B := sum_le_sum fun j _ => card_image_le.trans (by simp)
        _ = s.card * Fintype.card B := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hs
      obtain ⟨e,he,hfresh⟩ := pick i (base ∪ U) subset_union_left
        ((card_union_le ..).trans (Nat.add_le_add_left hU _))
      have sep (j : A) (hj : j ∈ s) (d c : B) : e d ≠ q j c := by
        intro eq; apply hfresh d; rw [eq]; exact mem_union_right _
          (mem_biUnion.mpr ⟨j,hj,mem_image_of_mem _ (mem_univ c)⟩)
      refine ⟨Function.update q i e, ?_, ?_⟩
      · intro j hj; rcases mem_insert.mp hj with rfl|hjS
        · rw [Function.update_self]; exact ⟨he,fun d hd => hfresh d (mem_union_left _ hd)⟩
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hjS hi)]; exact hq _ hjS
      · intro j hj k hk hjk d c
        rcases mem_insert.mp hj with rfl|hjS
        · rcases mem_insert.mp hk with rfl|hkS
          · exact (hjk rfl).elim
          · rw [Function.update_self, Function.update_of_ne hjk.symm]; exact sep _ hkS _ _
        · have hji := ne_of_mem_of_not_mem hjS hi
          rcases mem_insert.mp hk with rfl|hkS
          · rw [Function.update_of_ne hji,Function.update_self]; exact (sep _ hjS _ _).symm
          · rw [Function.update_of_ne hji,Function.update_of_ne (ne_of_mem_of_not_mem hkS hi)]
            exact hd _ hjS _ hkS hjk d c
  obtain ⟨q,hq,hd⟩ := sel univ
  let z : A × B ↪ V := ⟨fun ab => q ab.1 ab.2,by
    rintro ⟨i,d⟩ ⟨j,c⟩ h
    by_cases hij : i = j
    · subst j; exact Prod.ext rfl ((q i).injective h)
    · exact (hd i (mem_univ _) j (mem_univ _) hij d c h).elim⟩
  exact ⟨z,fun i => (hq i (mem_univ _)).1,fun ab => (hq ab.1 (mem_univ _)).2 ab.2⟩

variable {V : Type*} [Fintype V]

/-- A bound on the closed neighborhoods of *bounded sets*. No global degree
or codegree asymptotic is part of the finite assignment lemma. -/
def BRoom (G : SimpleGraph V) : Prop :=
  ∀ F : Finset V, F.card ≤ 82 → (F ∪ F.biUnion (nbr G)).card + 2 * (nv V / 10) < nv V

lemma bRoom_of_degree {G : SimpleGraph V} {D : ℕ} (hD : ∀ v, (nbr G v).card ≤ D)
    (h : 82*(D+1) + 2*(nv V/10) < nv V) : BRoom G := by
  intro F hF; have hn : (F.biUnion (nbr G)).card ≤ F.card * D := calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ F, D := sum_le_sum fun v _ => hD v
    _ = _ := by simp
  have hc : (F ∪ F.biUnion (nbr G)).card ≤ 82*(D+1) := calc
    _ ≤ _ := card_union_le ..
    _ ≤ F.card + F.card*D := Nat.add_le_add_left hn _
    _ = F.card * (D+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hF
  omega

/-- A fresh b avoiding every neighbor of an already used actual label, and
ordinary to both specified typical points. -/
lemma freshB {G : SimpleGraph V} (space : BRoom G) (F : Finset V) (hF : F.card ≤ 82)
    {a y : V} (ha : typical G a) (hy : typical G y) :
    ∃ b, b ∉ F ∧ (∀ z ∈ F, ¬G.Adj z b) ∧ ¬bad G a b ∧ ¬bad G y b := by
  let N := F ∪ F.biUnion (nbr G); let A := rowBad G a; let Y := rowBad G y
  have hs : N.card + 2*(nv V/10) < nv V := space F hF
  have hA : A.card ≤ nv V/10 := by change 10*A.card ≤ nv V at ha; omega
  have hY : Y.card ≤ nv V/10 := by change 10*Y.card ≤ nv V at hy; omega
  have hu := card_union_le N A; have hv := card_union_le (N ∪ A) Y
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
    (show (N ∪ A ∪ Y).card < (univ : Finset V).card by rw [card_univ]; change _ < nv V; omega)
  simp only [mem_union,not_or,N,A,Y,rowBad,mem_filter,mem_univ,true_and,mem_biUnion,mem_nbr,
    not_exists,not_and] at hb
  exact ⟨b,hb.1.1.1,hb.1.1.2,hb.1.2,hb.2⟩

end Erdos713.AliasFill
