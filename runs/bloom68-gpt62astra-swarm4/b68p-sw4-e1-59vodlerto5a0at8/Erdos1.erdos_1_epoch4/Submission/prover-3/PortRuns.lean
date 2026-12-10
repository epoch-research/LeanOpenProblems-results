import FormalConjecturesUtil

/-!
# High-radix runs of binary weights

`runSet h b` takes `h` binary shifts of each base weight `b i`. If the base
weights distinguish the box of digits `0, …, 2^h - 1`, then the run set has
`d * h` elements and distinct subset sums. `runSet_of_noSmallRelation` gets
the digit-box hypothesis from a bound on signed integer relations.
-/

namespace Erdos1.Radix

open scoped BigOperators

/-- In the open integer box `|c i| < q`, the kernel of the weighted sum is trivial. -/
def NoSmallRelation {d : ℕ} (q : ℕ) (b : Fin d → ℕ) : Prop :=
  ∀ c : Fin d → ℤ, (∀ i, |c i| < (q : ℤ)) → (∑ i, c i * (b i : ℤ)) = 0 → c = 0

/-- The base weights distinguish all natural digit vectors in `[0, q)^d`. -/
def DigitBoxInjective {d : ℕ} (q : ℕ) (b : Fin d → ℕ) : Prop :=
  Function.Injective fun x : Fin d → Fin q => ∑ i, (x i : ℕ) * b i

/-- Subtract two digit vectors over `ℤ` to obtain a relation in the open box. -/
theorem NoSmallRelation.digitBoxInjective {d q : ℕ} {b : Fin d → ℕ}
    (hr : NoSmallRelation q b) : DigitBoxInjective q b := by
  intro x y he
  change (∑ i, (x i : ℕ) * b i) = ∑ i, (y i : ℕ) * b i at he
  have he' : (∑ i, ((x i : ℕ) : ℤ) * (b i : ℤ)) = ∑ i, ((y i : ℕ) : ℤ) * (b i : ℤ) := by
    exact_mod_cast he
  let c : Fin d → ℤ := fun i => ((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ)
  have hc : c = 0 := hr c (fun i => by
    have hx := (x i).isLt
    have hy := (y i).isLt
    dsimp [c]
    rw [abs_lt]
    omega) (by simp only [c, sub_mul, Finset.sum_sub_distrib, he', sub_self])
  funext i
  apply Fin.ext
  have hi := congrFun hc i
  change ((x i : ℕ) : ℤ) - ((y i : ℕ) : ℤ) = 0 at hi
  omega

/-- Encode a subset of the `h` bit positions as a single digit `< 2^h`. -/
def binaryDigit {h : ℕ} (s : Finset (Fin h)) : Fin (2 ^ h) :=
  ⟨∑ j ∈ s, 2 ^ j.val, by
    have H := Nat.geomSum_lt (m := 2) (n := h) (s := s.map Fin.valEmbedding) (by decide)
      (fun _ hk => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk
        exact j.isLt)
    simpa [Finset.sum_map] using H⟩

/-- Two equal binary digits have the same set of bit positions. -/
theorem binaryDigit_injective {h : ℕ} : Function.Injective (binaryDigit (h := h)) := by
  intro s t he
  apply Finset.map_injective Fin.valEmbedding
  apply Finset.geomSum_injective (n := 2) (by decide)
  simpa [Finset.sum_map, binaryDigit] using congrArg Fin.val he

/-- The weight indexed by the base coordinate and the shift. -/
def runWeight {d h : ℕ} (b : Fin d → ℕ) (p : Fin d × Fin h) : ℕ :=
  2 ^ p.2.val * b p.1

/-- The actual finset of natural numbers, not an indexed multiset. -/
def runSet {d : ℕ} (h : ℕ) (b : Fin d → ℕ) : Finset ℕ :=
  Finset.univ.image (runWeight (h := h) b)

theorem mem_runSet {d h a : ℕ} {b : Fin d → ℕ} :
    a ∈ runSet h b ↔ ∃ i : Fin d, ∃ j : Fin h, 2 ^ j.val * b i = a := by
  simp [runSet, runWeight, Prod.exists]

private def row {d h : ℕ} (s : Finset (Fin d × Fin h)) (i : Fin d) : Finset (Fin h) :=
  Finset.univ.filter (fun j => (i, j) ∈ s)

/-- Group an indexed subset sum by its base coordinates. -/
private theorem sum_runWeight {d h : ℕ} (b : Fin d → ℕ) (s : Finset (Fin d × Fin h)) :
    s.sum (runWeight b) = ∑ i, (binaryDigit (row s i) : ℕ) * b i := by
  calc
    s.sum (runWeight b) = ∑ i, ∑ j ∈ row s i, runWeight b (i, j) :=
      Finset.sum_finset_product s Finset.univ (row s) (fun p => by simp [row])
    _ = _ := by simp only [binaryDigit, runWeight, Finset.sum_mul]

/-- Indexed subsets are determined by their sums. This already rules out
repeated individual weights (take singleton subsets). -/
theorem indexedSum_injective {d h : ℕ} {b : Fin d → ℕ} (hb : DigitBoxInjective (2 ^ h) b) :
    Function.Injective (fun s : Finset (Fin d × Fin h) => s.sum (runWeight b)) := by
  intro s t he
  have hd : (fun i => binaryDigit (row s i)) = (fun i => binaryDigit (row t i)) :=
    hb (by simpa only [sum_runWeight] using he)
  ext ⟨i, j⟩
  have hr := binaryDigit_injective (congrFun hd i)
  simpa only [row, Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp hr j

theorem runWeight_injective {d h : ℕ} {b : Fin d → ℕ} (hb : DigitBoxInjective (2 ^ h) b) :
    Function.Injective (runWeight (h := h) b) := by
  intro p q he
  have hs : ({p} : Finset _) = {q} := indexedSum_injective hb (by simpa using he)
  simpa using hs

/-- Distinct subset sums in a positive interval, with the same data as in the problem. -/
abbrev SumsDistinct (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective

/-- Digit-box version of the bridge. No disjointness assumption on the runs is needed. -/
theorem runSet_of_digitBox {d h N : ℕ} {b : Fin d → ℕ} (hh : 0 < h)
    (hb : ∀ i, 0 < b i ∧ b i ≤ N) (hbox : DigitBoxInjective (2 ^ h) b) :
    (runSet h b).card = d * h ∧ SumsDistinct (runSet h b) (2 ^ (h - 1) * N) := by
  have hw := runWeight_injective hbox
  refine ⟨?_, ?_, ?_⟩
  · rw [runSet, Finset.card_image_of_injective _ hw]
    simp
  · intro a ha
    obtain ⟨i, j, rfl⟩ := mem_runSet.mp ha
    have hj : j.val ≤ h - 1 := (Nat.le_sub_iff_add_le hh).2 j.isLt
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by positivity) (hb i).1,
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj) (hb i).2⟩
  · intro S T he
    obtain ⟨s, hs⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp S.property)
    obtain ⟨t, ht⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp T.property)
    change S.val.sum id = T.val.sum id at he
    rw [← hs, ← ht, Finset.sum_image hw.injOn, Finset.sum_image hw.injOn] at he
    have hst : s = t := indexedSum_injective hbox he
    exact Subtype.ext (hs.symm.trans ((congrArg _ hst).trans ht))

/-- High-radix run bridge from signed triviality, with the Erdős 1 spec's finite-set predicate. -/
theorem runSet_of_noSmallRelation {d h N : ℕ} {b : Fin d → ℕ} (hh : 0 < h)
    (hb : ∀ i, 0 < b i ∧ b i ≤ N) (hr : NoSmallRelation (2 ^ h) b) :
    (runSet h b).card = d * h ∧ SumsDistinct (runSet h b) (2 ^ (h - 1) * N) :=
  runSet_of_digitBox hh hb hr.digitBoxInjective

end Erdos1.Radix
