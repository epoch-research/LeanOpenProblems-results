import Submission.E101.Process.Code

/-! # Finite code-visible tests for distinct used wires

`distinct x M F` is the largest number of live strip flags one can select
from `F` with all off-diagonal equality bits false. It is defined on the
whole compact code space, and does not choose representatives by rounding
metric coordinates. `ListWitness` is the corresponding predicate on a
concrete list of representatives, disallowing repetitions.
-/
namespace E101.Process
open Finset
open scoped Classical
noncomputable section

/-- Entirely code-visible finitary witness: only positive live bits, strict
strip inequalities and negative name-equality bits are tested. -/
def FinsetWitness (x : Code) (M : ℝ) (A : Finset Flag) : Prop :=
  (∀ i ∈ A, x.live i.1 = true ∧ |x.off i| < M) ∧
  (A : Set Flag).Pairwise (fun i j => x.same i j = false)

@[simp] theorem finsetWitness_empty (x : Code) (M : ℝ) : FinsetWitness x M ∅ := by
  simp [FinsetWitness]

theorem FinsetWitness.mono {x : Code} {M : ℝ} {A F : Finset Flag} (h : FinsetWitness x M F)
    (sub : A ⊆ F) : FinsetWitness x M A :=
  ⟨fun i hi => h.1 i (sub hi), fun _ hi _ hj ne => h.2 (sub hi) (sub hj) ne⟩

def ListWitness (x : Code) (M : ℝ) (l : List Flag) : Prop :=
  l.Nodup ∧ FinsetWitness x M l.toFinset

/-- Distinct-strip count on any supplied finite flag set (`l.toFinset` for a
list, which need not itself be a witness and may contain repetitions). -/
def distinct (x : Code) (M : ℝ) (F : Finset Flag) : ℕ :=
  (F.powerset.filter (FinsetWitness x M)).sup Finset.card

theorem le_distinct_iff (x : Code) (M : ℝ) (F : Finset Flag) (n : ℕ) :
    n ≤ distinct x M F ↔ ∃ A ⊆ F, FinsetWitness x M A ∧ n ≤ A.card := by
  let T := F.powerset.filter (FinsetWitness x M)
  have nonempty : T.Nonempty := ⟨∅, by simp [T]⟩
  constructor
  · intro h
    obtain ⟨A,hA,e⟩ := exists_mem_eq_sup T nonempty Finset.card
    exact ⟨A,mem_powerset.1 (mem_filter.1 hA).1,(mem_filter.1 hA).2,h.trans_eq e⟩
  · rintro ⟨A,sub,w,hn⟩
    exact hn.trans (le_sup (s := T) (f := Finset.card) (mem_filter.2 ⟨mem_powerset.2 sub,w⟩))

theorem distinct_le_card (x : Code) (M : ℝ) (F : Finset Flag) : distinct x M F ≤ F.card :=
  Finset.sup_le fun _ h => card_le_card (mem_powerset.1 (mem_filter.1 h).1)

theorem distinct_mono {x : Code} {M : ℝ} {F G : Finset Flag} (h : F ⊆ G) :
    distinct x M F ≤ distinct x M G := by
  obtain ⟨A,sub,w,e⟩ := (le_distinct_iff x M F _).1 le_rfl
  exact (le_distinct_iff x M G _).2 ⟨A,sub.trans h,w,e⟩

theorem ListWitness.length_le_distinct {x : Code} {M : ℝ} {l : List Flag} (h : ListWitness x M l) :
    l.length ≤ distinct x M l.toFinset := (le_distinct_iff ..).2
      ⟨_,Subset.rfl,h.2,(List.toFinset_card_of_nodup h.1).ge⟩

/-- Superlevel tests admit witnesses of precisely the requested length. -/
theorem le_distinct_iff_listWitness (x : Code) (M : ℝ) (F : Finset Flag) (n : ℕ) :
    n ≤ distinct x M F ↔ ∃ l : List Flag, l.toFinset ⊆ F ∧ l.length = n ∧ ListWitness x M l := by
  constructor
  · intro h
    obtain ⟨A,sub,w,le⟩ := (le_distinct_iff x M F n).1 h
    obtain ⟨T,hT,card⟩ := exists_subset_card_eq le
    exact ⟨T.toList, by simpa only [toList_toFinset] using hT.trans sub, T.length_toList.trans card,
      T.nodup_toList, by simpa only [toList_toFinset] using w.mono hT⟩
  · rintro ⟨l,sub,rfl,w⟩; exact w.length_le_distinct.trans (distinct_mono sub)

/-- Global event tested by a finite list. No radius, enumeration of the
lattice, or distinguished representative for an infinite wire is involved. -/
def HasListWitness (x : Code) (M : ℝ) (n : ℕ) : Prop :=
  ∃ l : List Flag, l.length = n ∧ ListWitness x M l

end
end E101.Process
