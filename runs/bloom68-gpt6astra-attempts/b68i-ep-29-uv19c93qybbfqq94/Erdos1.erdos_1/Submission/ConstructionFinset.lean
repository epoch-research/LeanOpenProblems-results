import FormalConjecturesUtil

/-!
# Packaging injective Boolean-cube sums as a finite set of naturals

Positive integer weights with injective Boolean-cube sums give a finite set of
natural numbers of the same cardinality, with distinct sums on its powerset.
-/

namespace Erdos1Construction

/-- Positive, bounded integer weights whose Boolean-cube sums are injective give
an equally large finite set of naturals in the same bound with distinct subset sums. -/
theorem finset_of_cube_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℤ) (B : ℤ) (hpos : ∀ i, 0 < w i) (hle : ∀ i, w i ≤ B)
    (hinj : Function.Injective (fun u : ι → Bool => ∑ i, if u i then w i else 0)) :
    ∃ A : Finset ℕ, A.card = Fintype.card ι ∧ A ⊆ Finset.Icc 1 B.toNat ∧
      (fun (s : A.powerset) => s.val.sum id).Injective := by
  classical
  have hw : Function.Injective w := by
    intro i j hij
    have hsingle : (fun k => decide (k = i)) = (fun k => decide (k = j)) :=
      hinj (by simpa using hij)
    simpa using congrFun hsingle i
  let f : ι → ℕ := fun i => (w i).toNat
  have hcast (i : ι) : (f i : ℤ) = w i :=
    Int.toNat_of_nonneg (le_of_lt (hpos i))
  have hf : Function.Injective f := by
    intro i j hij
    apply hw
    simpa only [hcast] using congrArg (fun n : ℕ => (n : ℤ)) hij
  let A : Finset ℕ := Finset.univ.image f
  have hsum (S : Finset ℕ) (hS : S ⊆ A) :
      (∑ i, if decide (f i ∈ S) then w i else 0) = ((S.sum id : ℕ) : ℤ) := by
    calc
      (∑ i, if decide (f i ∈ S) then w i else 0) =
          ∑ i, if f i ∈ S then (f i : ℤ) else 0 := by simp [hcast]
      _ = ∑ n ∈ A, if n ∈ S then (n : ℤ) else 0 :=
        (Finset.sum_image (s := Finset.univ)
          (f := fun n : ℕ => if n ∈ S then (n : ℤ) else 0) hf.injOn).symm
      _ = ∑ n ∈ S, (n : ℤ) := by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]
      _ = ((S.sum id : ℕ) : ℤ) := by simp
  refine ⟨A, ?_, ?_, ?_⟩
  · change (Finset.univ.image f).card = Fintype.card ι
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    refine Finset.mem_Icc.mpr ⟨?_, Int.toNat_le_toNat (hle i)⟩
    have := hcast i
    have := hpos i
    omega
  · intro s t hst
    have hs : s.val ⊆ A := Finset.mem_powerset.mp s.property
    have ht : t.val ⊆ A := Finset.mem_powerset.mp t.property
    have heq : (fun i => decide (f i ∈ s.val)) =
        (fun i => decide (f i ∈ t.val)) := by
      apply hinj
      dsimp only
      rw [hsum s.val hs, hsum t.val ht]
      exact congrArg (fun n : ℕ => (n : ℤ)) hst
    apply Subtype.ext
    apply Finset.ext
    intro n
    by_cases hn : n ∈ A
    · rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
      exact decide_eq_decide.mp (congrFun heq i)
    · have hns : n ∉ s.val := fun h => hn (hs h)
      have hnt : n ∉ t.val := fun h => hn (ht h)
      simp [hns, hnt]

end Erdos1Construction
