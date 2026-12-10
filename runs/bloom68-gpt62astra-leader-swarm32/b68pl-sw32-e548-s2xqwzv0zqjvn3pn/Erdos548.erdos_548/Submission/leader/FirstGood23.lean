import FormalConjecturesUtil

/-! # First-good neighbor discharge for marker-order costs

A single permutation of the palette can be used for all neighboring markers.
Of those neighbors failing the output test and not the input test, there is at
most one: two such neighbors would be comparable in the permutation.
-/

namespace Erdos548.FirstGood

open Finset
variable {V : Type*} [DecidableEq V]

/-- Set before the first occurrence of a marker. -/
def prior (l : List V) (z : V) : Finset V := (l.take (l.idxOf z)).toFinset

private theorem mem_prior {l : List V} (hn : l.Nodup) (v z : V) :
    v ∈ prior l z ↔ l.idxOf v < l.idxOf z := by
  rw [prior, List.mem_toFinset, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨i,hi,hiv⟩
    have hpos := hn.idxOf_getElem i (lt_of_lt_of_le hi (min_le_right _ _))
    rw [← hiv, hpos]
    exact lt_of_lt_of_le hi (min_le_left _ _)
  · intro h
    have hv : l.idxOf v < l.length := lt_of_lt_of_le h List.idxOf_le_length
    exact ⟨l.idxOf v,lt_min h hv,List.getElem_idxOf hv⟩

private lemma position_ne {l : List V} {z y : V} (hz : z ∈ l) (hy : y ∈ l) (hne : z ≠ y) :
    l.idxOf z ≠ l.idxOf y := by
  intro he
  apply hne
  calc
    z = l[l.idxOf z]'(List.idxOf_lt_length_of_mem hz) := (List.getElem_idxOf _).symm
    _ = l[l.idxOf y]'(List.idxOf_lt_length_of_mem hy) := by congr 1
    _ = y := List.getElem_idxOf _

/-- The pointwise comparison after a first successful real neighbor.
`transfer` only asks for genuine available sets avoiding both anchors. -/
theorem prior_transfer {R N : Finset V} {F H : V → Finset V → Prop}
    (hH : ∀ y ∈ N, Monotone (H y))
    (transfer : ∀ z ∈ N, ∀ y ∈ N, z ≠ y → ∀ A, A ⊆ (R.erase z).erase y →
      F z A → H y (insert z A)) (l : List V) (hr : l.toFinset = R) (hn : l.Nodup)
    {y z : V} (hz : z ∈ N) (hy : y ∈ N) (hlt : l.idxOf z < l.idxOf y)
    (hf : F z (prior l z)) : H y (prior l y) := by
  have hzy : z ≠ y := fun h => by simp [h] at hlt
  apply hH y hy (a := insert z (prior l z)) (b := prior l y)
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact (mem_prior hn _ _).mpr hlt
    · exact (mem_prior hn _ _).mpr (lt_trans ((mem_prior hn _ _).mp hv) hlt)
  · apply transfer z hz y hy hzy _ _ hf
    intro v hv
    have hpos := (mem_prior hn _ _).mp hv
    have hvr : v ∈ R := by
      rw [← hr, List.mem_toFinset, ← List.idxOf_lt_length_iff]
      exact lt_of_lt_of_le hpos List.idxOf_le_length
    simp only [mem_erase]
    exact ⟨fun he => by subst v; omega, fun he => by subst v; omega, hvr⟩

/-- A generic indicator-count bound, separating the ordering argument from
all choices of orders, normalization, and representation of predecessor sets. -/
theorem count_one {N : Finset V} (rank : V → ℕ) (F H : V → Prop)
    [DecidablePred F] [DecidablePred H] [DecidablePred fun z => ¬ F z]
    [DecidablePred fun z => ¬ H z]
    (hinj : ∀ {x y}, x ∈ N → y ∈ N → rank x = rank y → x = y)
    (h : ∀ {z y}, z ∈ N → y ∈ N → rank z < rank y → F z → H y) :
    (N.filter (fun y => ¬ H y)).card ≤ 1 + (N.filter (fun z => ¬ F z)).card := by
  classical
  let B := N.filter (fun y => F y ∧ ¬ H y)
  have hb : B.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro z hz y hy
    obtain ⟨hzN,hzg,hzb⟩ := mem_filter.mp hz
    obtain ⟨hyN,hyg,hyb⟩ := mem_filter.mp hy
    rcases lt_trichotomy (rank z) (rank y) with hp|hp|hp
    · exact False.elim (hyb (h hzN hyN hp hzg))
    · exact hinj hzN hyN hp
    · exact False.elim (hzb (h hyN hzN hp hyg))
  have hs : N.filter (fun y => ¬ H y) ⊆ B ∪ N.filter (fun z => ¬ F z) := by
    intro y hy
    obtain ⟨hyN,hyh⟩ := mem_filter.mp hy
    by_cases hf : F y
    · exact mem_union_left _ (mem_filter.mpr ⟨hyN,hf,hyh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hyN,hf⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by omega))

/-- Unnormalized integer transfer. To instantiate with the marker cost Γ,
use the marker-deletion identity for `hin` and `hout` (same tested orders),
`R = univ.erase x` and `N = G.neighborFinset x`. -/
theorem summed_transfer {R N : Finset V} {F H : V → Finset V → Prop}
    [∀ z, DecidablePred (F z)] [∀ z, DecidablePred (H z)]
    (ord : Finset (List V)) (hord : ∀ l ∈ ord, l.toFinset = R ∧ l.Nodup)
    (hN : N ⊆ R) (hH : ∀ y ∈ N, Monotone (H y))
    (transfer : ∀ z ∈ N, ∀ y ∈ N, z ≠ y → ∀ A, A ⊆ (R.erase z).erase y →
      F z A → H y (insert z A)) (I O : V → ℕ)
    (hin : ∀ z ∈ N, I z = (ord.filter (fun l => ¬ F z (prior l z))).card)
    (hout : ∀ y ∈ N, O y = (ord.filter (fun l => ¬ H y (prior l y))).card) :
    ∑ y ∈ N, O y ≤ ord.card + ∑ z ∈ N, I z := by
  classical
  have swap (P : V → Finset V → Prop) [∀ z, DecidablePred (P z)] :
      ∑ z ∈ N, (ord.filter (fun l => ¬ P z (prior l z))).card =
      ∑ l ∈ ord, (N.filter (fun z => ¬ P z (prior l z))).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  calc
    ∑ y ∈ N, O y = ∑ l ∈ ord, (N.filter (fun y => ¬ H y (prior l y))).card :=
      (Finset.sum_congr rfl hout).trans (swap H)
    _ ≤ ∑ l ∈ ord, (1 + (N.filter (fun z => ¬ F z (prior l z))).card) := by
      refine Finset.sum_le_sum (fun l hl => ?_)
      obtain ⟨he,hn⟩ := hord l hl
      apply count_one (fun z => l.idxOf z) _ _
      · intro z y hz hy hpos
        by_contra neq
        apply position_ne (l := l) (by simpa [← he] using hN hz) (by simpa [← he] using hN hy) neq hpos
      · exact fun hz hy => prior_transfer hH transfer l he hn hz hy
    _ = ord.card + ∑ z ∈ N, I z := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      rw [← swap F]
      congr 1
      exact (Finset.sum_congr rfl hin).symm

/-- Convenience form accepting the integer survival-indicator identity directly
(e.g. from inserting one marker among all slots). The variable ground
palette `R` includes all markers in `N`, but need not consist of neighbors. -/
theorem cost_transfer {R N : Finset V} (cost : Finset V → (Finset V → Prop) → ℕ)
    (ord : Finset (List V)) (hord : ∀ l ∈ ord, l.toFinset = R ∧ l.Nodup)
    (hN : N ⊆ R) (F J : V → Finset V → Prop) (hF : ∀ z, Monotone (F z))
    (hJ : ∀ y, Monotone (J y)) (transfer : ∀ z ∈ N, ∀ y ∈ N, z ≠ y →
      ∀ A ⊆ R.erase z, y ∉ A → F z A → J y (insert z A))
    (slot : ∀ z ∈ N, ∀ (P : Finset V → Prop) [DecidablePred P], Monotone P →
      cost (R.erase z) P = ∑ l ∈ ord, if P (prior l z) then 0 else 1) :
    (∑ y ∈ N, cost (R.erase y) (J y)) ≤ ord.card + ∑ z ∈ N, cost (R.erase z) (F z) := by
  classical
  apply summed_transfer (F := F) (H := J) ord hord hN (fun y _ => hJ y)
  · intro z hz y hy hne A ha
    apply transfer z hz y hy hne A (fun v hv => (Finset.mem_erase.mp (ha hv)).2)
    exact fun hy => (Finset.mem_erase.mp (ha hy)).1 rfl
  all_goals
    intro z hz
    rw [slot z hz _ (by first | exact hF z | exact hJ z), Finset.card_filter]
    simp
end Erdos548.FirstGood
