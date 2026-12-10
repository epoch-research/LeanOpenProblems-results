import FormalConjecturesUtil

/-! # Building the exceptional sets and a slow-growing function -/
namespace Erdos74.Disproof
open Filter SimpleGraph
variable {V : Type*}

theorem exists_slow_schedule (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ B i → f n ≤ i := by
  classical
  have h : ∀ n : ℕ, ∃ i, n ≤ max i (B i) := fun n => ⟨n, le_max_left _ _⟩
  let f : ℕ → ℕ := fun n => Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    let M := (Finset.range k).sup (fun i => max i (B i))
    refine ⟨M+1, fun n hn => ?_⟩
    by_contra! hlt
    have hle : max (f n) (B (f n)) ≤ M :=
      Finset.le_sup (f := fun i => max i (B i)) (Finset.mem_range.mpr hlt)
    have hspec : n ≤ max (f n) (B (f n)) := Nat.find_spec (h n)
    omega
  · intro i n hn
    exact Nat.find_min' (h n) (hn.trans (le_max_right i (B i)))

noncomputable def edgeEndpoints (F : Finset (Sym2 V)) : Finset V := by
  classical exact F.biUnion Sym2.toFinset

theorem card_edgeEndpoints (F : Finset (Sym2 V)) : (edgeEndpoints F).card ≤ F.card * 2 := by
  classical
  exact Finset.card_biUnion_le_card_mul F Sym2.toFinset 2 (by
    intro e _
    rw [Sym2.card_toFinset]
    split_ifs <;> decide)

theorem left_mem_edgeEndpoints {F : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ F) :
    x ∈ edgeEndpoints F := by
  classical exact Finset.mem_biUnion.mpr ⟨s(x,y), h, by simp [Sym2.toFinset_mk_eq]⟩

noncomputable def centers (E : ℕ → Finset (Sym2 V)) : ℕ → Finset V := by
  classical exact Nat.rec (edgeEndpoints (E 0)) fun i s => s ∪ edgeEndpoints (E (i+1))

theorem centers_mono (E : ℕ → Finset (Sym2 V)) : Monotone (centers E) := by
  classical exact monotone_nat_of_le_succ (fun _ => Finset.subset_union_left)

theorem edgeEndpoints_subset_centers (E : ℕ → Finset (Sym2 V)) (i : ℕ) :
    edgeEndpoints (E i) ⊆ centers E i := by
  classical
  cases i with
  | zero => exact Finset.Subset.rfl
  | succ i => exact Finset.subset_union_right

theorem left_mem_centers {E : ℕ → Finset (Sym2 V)} {i : ℕ} {x y : V} (h : s(x,y) ∈ E i) :
    x ∈ centers E i := edgeEndpoints_subset_centers E i (left_mem_edgeEndpoints h)

theorem card_centers {E : ℕ → Finset (Sym2 V)} (hc : ∀ i, (E i).card ≤ i) (i : ℕ) :
    (centers E i).card ≤ i*(i+1) := by
  classical
  induction i with
  | zero => exact (card_edgeEndpoints (E 0)).trans (by have := hc 0; omega)
  | succ i ih =>
    calc
      _ ≤ (centers E i).card + (edgeEndpoints (E (i+1))).card := Finset.card_union_le _ _
      _ ≤ i*(i+1) + (i+1)*2 := Nat.add_le_add ih ((card_edgeEndpoints _).trans (Nat.mul_le_mul_right _ (hc _)))
      _ = _ := by ring

theorem centers_zero {E : ℕ → Finset (Sym2 V)} (hc : ∀ i, (E i).card ≤ i) : centers E 0 = ∅ :=
  Finset.card_eq_zero.mp (Nat.le_zero.mp (card_centers hc 0))

end Erdos74.Disproof
