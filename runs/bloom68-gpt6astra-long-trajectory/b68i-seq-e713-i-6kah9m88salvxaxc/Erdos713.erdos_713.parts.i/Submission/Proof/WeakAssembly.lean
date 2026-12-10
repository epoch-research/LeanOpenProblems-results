import Submission.Proof.WeakLockCutoff

/-! Finite batch assembly with one cumulative used-image set. The local
seven-vertex ears are not allowed separate freshness or activity budgets. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
namespace WeakSector
variable {V : Type*}

/-- Choose disjoint finite batches while protecting the original seed set.
The numerical allowance at stage i is m+i*l, including all earlier batches. -/
theorem fresh_batches (a0 : V) (S : Finset V) (m r l : ℕ) (hS : S.card ≤ m)
    (P : Fin r → (Fin l → V) → Prop)
    (extend : ∀ i : Fin r, ∀ W : Finset V, S ⊆ W → W.card ≤ m+i.val*l →
      ∃ g : Fin l → V, Function.Injective g ∧ (∀ j, g j ∉ W) ∧ P i g) :
    ∃ f : Fin r → Fin l → V, (∀ i, P i (f i)) ∧
      (∀ i j, f i j ∉ S) ∧ Function.Injective (fun p : Fin r × Fin l => f p.1 p.2) := by
  let Good (k : ℕ) : Prop := ∃ f : Fin r → Fin l → V,
    (∀ i, i.val < k → P i (f i)) ∧
    (∀ i j, i.val < k → f i j ∉ S) ∧
    (∀ i i' j j', i.val < k → i'.val < k → f i j = f i' j' → i = i' ∧ j = j')
  have base : Good 0 := ⟨fun _ _ => a0,by simp⟩
  have step (k : ℕ) (hk : k < r) (hGood : Good k) : Good (k+1) := by
    obtain ⟨f,hP,hfresh,hinj⟩ := hGood
    let i : Fin r := ⟨k,hk⟩
    let I := univ.filter fun j : Fin r => j.val < k
    let W := S ∪ I.biUnion (fun j => univ.image (f j))
    have hIc : I.card ≤ k := by
      dsimp [I]
      rw [Fin.card_filter_val_lt]
      exact min_le_right _ _
    have hSW : S ⊆ W := subset_union_left
    have hW : W.card ≤ m+i.val*l := by
      calc
        W.card ≤ S.card + (I.biUnion (fun j => univ.image (f j))).card := card_union_le _ _
        _ ≤ m + ∑ j ∈ I, (univ.image (f j)).card := Nat.add_le_add hS card_biUnion_le
        _ ≤ m + ∑ _j ∈ I, l := Nat.add_le_add_left (sum_le_sum (fun j _ =>
          card_image_le.trans (by simp))) m
        _ = m + I.card*l := by simp
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right l hIc) m
    obtain ⟨g,hgi,hgW,hPg⟩ := extend i W hSW hW
    let f' := Function.update f i g
    have fi : f' i = g := by simp [f']
    have fo (j : Fin r) (hj : j ≠ i) : f' j = f j := by simp [f',hj]
    have prev (j : Fin r) (hj : j.val < k+1) (hne : j ≠ i) : j.val < k := by
      have : j.val ≠ k := fun h => hne (Fin.ext h)
      omega
    have memW (j : Fin r) (t : Fin l) (hj : j.val < k) : f j t ∈ W :=
      mem_union_right _ (mem_biUnion.2 ⟨j,mem_filter.2 ⟨mem_univ _,hj⟩,mem_image_of_mem _ (mem_univ _)⟩)
    refine ⟨f',?_,?_,?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst j; rw [fi]; exact hPg
      · rw [fo j hji]; exact hP j (prev j hj hji)
    · intro j t hj
      by_cases hji : j = i
      · subst j; rw [fi]; exact fun h => hgW t (hSW h)
      · rw [fo j hji]; exact hfresh j t (prev j hj hji)
    · intro j j' t t' hj hj' he
      by_cases hji : j = i
      · subst j
        by_cases hji' : j' = i
        · subst j'; rw [fi] at he; exact ⟨rfl,hgi he⟩
        · rw [fi,fo j' hji'] at he
          exact (hgW t (he.symm ▸ memW j' t' (prev j' hj' hji'))).elim
      · by_cases hji' : j' = i
        · subst j'; rw [fo j hji,fi] at he
          exact (hgW t' (he ▸ memW j t (prev j hj hji))).elim
        · rw [fo j hji,fo j' hji'] at he
          exact hinj j j' t t' (prev j hj hji) (prev j' hj' hji') he
  have all (k : ℕ) (hk : k ≤ r) : Good k := by
    induction k with
    | zero => exact base
    | succ k ih => exact step k (by omega) (ih (by omega))
  obtain ⟨f,hP,hfresh,hinj⟩ := all r le_rfl
  refine ⟨f,fun i => hP i i.isLt,fun i j => hfresh i j i.isLt,?_⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  obtain ⟨rfl,rfl⟩ := hinj i i' j j' i.isLt i'.isLt he
  rfl

/-- Combine seed and batches into ONE ordinary injection. -/
theorem seed_batches_injective {m r l : ℕ} (seed : Fin m → V)
    (hs : Function.Injective seed) (f : Fin r → Fin l → V)
    (hf : Function.Injective (fun p : Fin r × Fin l => f p.1 p.2))
    (hdis : ∀ i j, f i j ∉ univ.image seed) :
    Function.Injective (Sum.elim seed (fun p : Fin r × Fin l => f p.1 p.2)) := by
  intro x y he
  cases x with
  | inl a => cases y with
    | inl b => exact congrArg Sum.inl (hs he)
    | inr b =>
      change seed a = f b.1 b.2 at he
      exact (hdis b.1 b.2 (he ▸ mem_image_of_mem seed (mem_univ a))).elim
  | inr a => cases y with
    | inl b =>
      change f a.1 a.2 = seed b at he
      exact (hdis a.1 a.2 (he.symm ▸ mem_image_of_mem seed (mem_univ b))).elim
    | inr b => exact congrArg Sum.inr (hf he)

end WeakSector
