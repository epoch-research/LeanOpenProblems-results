import Submission.Core

/-! ## Uniformly repairing all small tests via a bounded finite obstruction tree -/

open SimpleGraph

namespace E74.Ann
variable {V : Type*}

/-- The maximum size needed to witness failure against `k` more edge deletions. -/
def treeBound (L : ℕ) : ℕ → ℕ
| 0 => L
| k + 1 => L + L * L * treeBound L k

private theorem shrinkPatch {G : SimpleGraph V} {W W' : Finset V} {E : Finset (Sym2 V)}
    (h : W ⊆ W') : Patch G W' E → Patch G W E := by
  rintro ⟨c, hc⟩
  exact ⟨c, fun _ _ hx hy => hc (h hx) (h hy)⟩

/-- A bounded-size obstruction to all completions of the fixed deletion set `E`. -/
private theorem treeWitness [DecidableEq (Sym2 V)] (G : SimpleGraph V) (L k : ℕ) (E : Finset (Sym2 V)) :
    (∀ D : Finset (Sym2 V), D.card ≤ k → ∃ W : Finset V,
      W.card ≤ L ∧ ¬ Patch G W (E ∪ D)) →
    ∃ U : Finset V, U.card ≤ treeBound L k ∧
      ∀ D : Finset (Sym2 V), D.card ≤ k → ¬ Patch G U (E ∪ D) := by
  classical
  induction k generalizing E with
  | zero =>
    intro h
    obtain ⟨W, hW, hn⟩ := h ∅ (by simp)
    refine ⟨W, hW, fun D hD => ?_⟩
    simpa [(Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD))] using hn
  | succ k ih =>
    intro h
    obtain ⟨W, hW, hbad⟩ := h ∅ (by simp)
    rw [Finset.union_empty] at hbad
    have steps (e : Sym2 V) : ∃ U : Finset V, U.card ≤ treeBound L k ∧
        ∀ D : Finset (Sym2 V), D.card ≤ k → ¬ Patch G U (insert e E ∪ D) := by
      apply ih
      intro D hD
      obtain ⟨K, hK, hb⟩ := h (insert e D)
        ((Finset.card_insert_le ..).trans (Nat.succ_le_succ hD))
      exact ⟨K, hK, by convert hb using 2 <;> ext x <;> simp <;> tauto⟩
    choose K hK hKb using steps
    let B : Finset (Sym2 V) := (W ×ˢ W).image fun xy => s(xy.1, xy.2)
    let U : Finset V := W ∪ B.biUnion K
    refine ⟨U, ?_, fun D hD hpatch => ?_⟩
    · have hB : B.card ≤ L * L := by
        calc
          B.card ≤ (W ×ˢ W).card := Finset.card_image_le
          _ = W.card * W.card := Finset.card_product _ _
          _ ≤ L * L := Nat.mul_le_mul hW hW
      calc
        U.card ≤ W.card + (B.biUnion K).card := Finset.card_union_le ..
        _ ≤ L + ∑ e ∈ B, (K e).card := Nat.add_le_add hW Finset.card_biUnion_le
        _ ≤ L + B.card * treeBound L k := by gcongr; exact (Finset.sum_le_sum (fun e _ => hK e)).trans_eq (by simp)
        _ ≤ treeBound L (k+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hB) _
    · have hpW := shrinkPatch (Finset.subset_union_left (s₂ := B.biUnion K)) hpatch
      obtain ⟨c, hc⟩ := hpW
      have he : ∃ e ∈ B, e ∈ D := by
        by_contra! he
        refine hbad ⟨c, fun {x y} hx hy hxy hnot => hc hx hy hxy ?_⟩
        rw [Finset.mem_union, not_or]
        exact ⟨hnot, he s(x, y) (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx,hy⟩, rfl⟩)⟩
      obtain ⟨e, heB, heD⟩ := he
      have hpc := shrinkPatch ((Finset.subset_biUnion_of_mem K heB).trans Finset.subset_union_right) hpatch
      apply hKb e (D.erase e) (by rw [Finset.card_erase_of_mem heD]; omega)
      have heq : insert e E ∪ D.erase e = E ∪ D := by
        ext x
        by_cases hx : x = e
        · subst x
          simp [heD]
        · simp [hx]
      rwa [heq]

/-- If all slightly larger tests are repairable at cost `k`, one fixed set of at most `k`
    edges repairs *every* test of a given smaller size. -/
theorem uniform_patch (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ T : Finset V, T.card ≤ treeBound L k → Repair G T k) :
    ∃ B : Finset (Sym2 V), B.card ≤ k ∧ ∀ W : Finset V, W.card ≤ L → Patch G W B := by
  classical
  by_contra! hn
  obtain ⟨T, hT, ht⟩ := treeWitness G L k ∅ (by simpa using hn)
  obtain ⟨E, he, p⟩ := h T hT
  exact ht E he (by simpa using p)

end E74.Ann
