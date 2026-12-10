import Submission.Graph.GoodPathsBasic

/-! # Packing admissible paths using their bounded proper segments -/

namespace Erdos571Proof.GoodPaths

open Finset
open scoped Classical

/-- A maximal disjoint family covers the original family by its vertex loads. -/
theorem exists_packing_of_load_bound {α β : Type*} (S : Finset α) (I : α → Finset β)
    {a b M : ℕ} (hne : ∀ p ∈ S, (I p).Nonempty)
    (ha : ∀ p ∈ S, (I p).card ≤ a)
    (hb : ∀ w, (S.filter (fun p => w ∈ I p)).card ≤ b)
    (hlarge : M * a * b < S.card) :
    ∃ P : Finset α, P ⊆ S ∧ M ≤ P.card ∧
      (P : Set α).Pairwise (fun p q => Disjoint (I p) (I q)) := by
  classical
  let T : Finset (Finset α) := S.powerset.filter (fun (P : Finset α) =>
    (P : Set α).Pairwise (fun p q => Disjoint (I p) (I q)))
  have hT : T.Nonempty := ⟨∅, by simp [T]⟩
  obtain ⟨P, hP, hmax⟩ := T.exists_max_image Finset.card hT
  have hPS : P ⊆ S := mem_powerset.mp (mem_filter.mp hP).1
  have hpair : (P : Set α).Pairwise (fun p q => Disjoint (I p) (I q)) :=
    (mem_filter.mp hP).2
  refine ⟨P, hPS, ?_, hpair⟩
  by_contra hsmall
  have hPM : P.card ≤ M := by omega
  let Z := P.biUnion I
  have hhit : ∀ p ∈ S, ∃ w ∈ Z, w ∈ I p := by
    intro p hp
    by_contra hn
    have hd : ∀ q ∈ P, Disjoint (I p) (I q) := by
      intro q hq
      apply disjoint_left.mpr
      intro w hw hwq
      exact hn ⟨w, mem_biUnion.mpr ⟨q, hq, hwq⟩, hw⟩
    have hpP : p ∉ P := by
      intro hpP
      obtain ⟨w, hw⟩ := hne p hp
      exact disjoint_left.mp (hd p hpP) hw hw
    have hnew : insert p P ∈ T := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset hp hPS), ?_⟩
      rw [coe_insert]
      exact hpair.insert (fun q hq _ => ⟨hd q hq, (hd q hq).symm⟩)
    have hle := hmax (insert p P) hnew
    rw [card_insert_of_notMem hpP] at hle
    omega
  have hZ : Z.card ≤ P.card * a := by
    calc
      Z.card ≤ ∑ p ∈ P, (I p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ P, a := sum_le_sum (fun p hp => ha p (hPS hp))
      _ = P.card * a := by simp
  have hcover : S ⊆ Z.biUnion (fun w => S.filter (fun p => w ∈ I p)) := by
    intro p hp
    obtain ⟨w, hw, hwp⟩ := hhit p hp
    exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨hp, hwp⟩⟩
  have hbound : S.card ≤ M * a * b := by
    calc
      S.card ≤ (Z.biUnion (fun w => S.filter (fun p => w ∈ I p))).card := card_le_card hcover
      _ ≤ ∑ w ∈ Z, (S.filter (fun p => w ∈ I p)).card := card_biUnion_le
      _ ≤ ∑ _w ∈ Z, b := sum_le_sum (fun w _ => hb w)
      _ = Z.card * b := by simp
      _ ≤ (P.card * a) * b := Nat.mul_le_mul_right _ hZ
      _ ≤ M * a * b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hPM)
  omega

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Nongood admissible endpoints are rich, by maximal packing. -/
theorem rich_of_bad {f : ℕ → ℕ} {j b M : ℕ} (hj : 2 ≤ j)
    (hf : ∀ a, 1 ≤ a → a < j → f a ≤ b)
    (hthreshold : M * (j - 1) ^ 2 * b ^ 2 < f j)
    {p : Path G j} (hp : Bad f p) : Rich G j M p.start p.finish := by
  classical
  let S := admissibleFiber (G := G) f j p.start p.finish
  have hne : ∀ q ∈ S, q.interior.Nonempty := by
    intro q _
    apply card_pos.mp
    rw [card_interior q (by omega)]
    omega
  have hlarge : M * (j - 1) * ((j - 1) * b ^ 2) < S.card := by
    have hb := (bad_iff f p).mp hp |>.2
    calc
      _ = M * (j - 1) ^ 2 * b ^ 2 := by ring
      _ < f j := hthreshold
      _ < S.card := hb
  obtain ⟨P, hPS, hPM, hpair⟩ := exists_packing_of_load_bound S Path.interior hne
    (fun q _ => le_of_eq (card_interior q (by omega)))
    (card_admissible_interior_le f hf p.start p.finish) hlarge
  refine ⟨P, hPM, ?_, hpair⟩
  intro q hq
  exact (mem_admissibleFiber.mp (hPS hq)).2

end Erdos571Proof.GoodPaths
