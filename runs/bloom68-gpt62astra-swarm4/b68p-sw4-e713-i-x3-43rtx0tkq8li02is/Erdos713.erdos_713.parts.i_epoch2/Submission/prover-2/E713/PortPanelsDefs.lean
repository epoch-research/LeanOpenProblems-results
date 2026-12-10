import Submission.E713.PortMatch

/-! # Canonical panels at a macro threshold

The secondary relation is symmetric even though liveness is oriented. A good (ordered)
primary is one for which *every* distinct ordered pair of common neighbors is in this
relation. Neither a positive primary codegree nor an arbitrary choice of secondary is
required here. -/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]

/-- Macro pairs live in at least one orientation. -/
def panelLiveEither (G : SimpleGraph V) (T k : ℕ) : Finset (V×V) :=
  Live G T k ∪ (Live G T k).image Prod.swap

@[simp] theorem mem_panelLiveEither {G : SimpleGraph V} {T k : ℕ} {p : V×V} :
    p ∈ panelLiveEither G T k ↔ p ∈ Live G T k ∨ p.swap ∈ Live G T k := by
  classical
  rw [panelLiveEither, mem_union]
  congr! 1
  exact ⟨fun h => by obtain ⟨q,hq,rfl⟩ := mem_image.mp h; simpa using hq,
    fun h => mem_image.mpr ⟨p.swap,h,Prod.swap_swap _⟩⟩

theorem card_panelLiveEither_le (G : SimpleGraph V) (T k : ℕ) :
    (panelLiveEither G T k).card ≤ 2*(Live G T k).card :=
  (card_union_le ..).trans ((Nat.add_le_add_left card_image_le _).trans_eq (two_mul _).symm)

/-- Distinct ordered macro pairs with neither orientation live. -/
def panelA (G : SimpleGraph V) (T k : ℕ) : Finset (V×V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ T ≤ C G p.1 p.2 ∧ p ∉ panelLiveEither G T k

@[simp] theorem mem_panelA {G : SimpleGraph V} {T k : ℕ} {p : V×V} :
    p ∈ panelA G T k ↔ p.1 ≠ p.2 ∧ T ≤ C G p.1 p.2 ∧ p ∉ Live G T k ∧ p.swap ∉ Live G T k := by
  simp [panelA]

theorem panelA_symm {G : SimpleGraph V} {T k : ℕ} {a b : V}
    (h : (a,b) ∈ panelA G T k) : (b,a) ∈ panelA G T k := by
  obtain ⟨hab,hs,h1,h2⟩ := mem_panelA.mp h
  exact mem_panelA.mpr ⟨hab.symm,by simpa only [C,inter_comm] using hs,h2,h1⟩

/-- All off-diagonal primaries whose entire secondary off-diagonal is in `panelA`. -/
def panelGood (G : SimpleGraph V) (T k : ℕ) : Finset (V×V) :=
  (univ : Finset V).offDiag.filter fun p => (matchCommon G p.1 p.2).offDiag ⊆ panelA G T k

@[simp] theorem mem_panelGood {G : SimpleGraph V} {T k : ℕ} {p : V×V} :
    p ∈ panelGood G T k ↔ p.1 ≠ p.2 ∧ (matchCommon G p.1 p.2).offDiag ⊆ panelA G T k := by
  simp [panelGood,mem_offDiag]

theorem panel_bad_witness {G : SimpleGraph V} {T k : ℕ} {p : V×V} (hne : p.1 ≠ p.2)
    (h : p ∉ panelGood G T k) :
    ∃ q ∈ (matchCommon G p.1 p.2).offDiag, q ∉ panelA G T k := by
  by_contra! hh
  exact h (mem_panelGood.mpr ⟨hne,hh⟩)

/-- Canonical finite panel data; the error bounds are separate theorems. -/
def panelData (G : SimpleGraph V) (T k : ℕ) : Panels G where
  A := panelA G T k
  good := panelGood G T k
  symmA := panelA_symm
  neA h := (mem_panelA.mp h).1
  panel h _ hab hay haz hby hbz := (mem_panelGood.mp h).2 (mem_offDiag.mpr
    ⟨mem_matchCommon.mpr ⟨hay.symm,haz.symm⟩,mem_matchCommon.mpr ⟨hby.symm,hbz.symm⟩,hab⟩)

/-- `T*A.card ≤ mass`, useful for absorbing a `k*A.card` slack. -/
theorem panel_card_mul_threshold_le (G : SimpleGraph V) (T k : ℕ) :
    T*(panelData G T k).A.card ≤ (panelData G T k).mass := by
  classical
  change T*(panelA G T k).card ≤ ∑ p ∈ panelA G T k, C G p.1 p.2
  calc
    _ = ∑ _ ∈ panelA G T k, T := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum fun _ hp => (mem_panelA.mp hp).2.1

/-- At most `B` macro partners per first label gives an absolute cardinality bound. -/
theorem panel_A_card_le (G : SimpleGraph V) (T k B : ℕ) (hB : ∀ a, (nearF G a T).card ≤ B) :
    (panelData G T k).A.card ≤ Fintype.card V * B := by
  classical
  let S (a : V) := (nearF G a T).image (Prod.mk a)
  have inc : panelA G T k ⊆ univ.biUnion S := by
    rintro ⟨a,b⟩ h
    obtain ⟨hab,hT,_⟩ := mem_panelA.mp h
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hab,hT⟩,rfl⟩⟩
  exact (card_le_card inc).trans <| (card_biUnion_le_card_mul univ S B
    (fun a _ => card_image_le.trans (hB a))).trans_eq (by rw [card_univ])

/-- Integer-threshold version also covers `T = ⌈√n⌉`. An omitted square-root pair
is live in at least one orientation. -/
theorem panel_missing_le_of_le_ceil (G : SimpleGraph V) (T k : ℕ)
    (hT : T ≤ ⌈Real.sqrt (Fintype.card V)⌉₊) :
    (panelData G T k).missing ≤ 2*(Live G T k).card := by
  classical
  refine (card_le_card (t := panelLiveEither G T k) ?_).trans (card_panelLiveEither_le ..)
  intro p hp
  obtain ⟨hne,hnA,hbig⟩ := (mem_filter.mp hp).2
  by_contra h
  exact hnA (mem_filter.mpr ⟨mem_univ _,hne,hT.trans (Nat.ceil_le.mpr hbig),h⟩)

/-- Real square-root threshold version. -/
theorem panel_missing_le (G : SimpleGraph V) (T k : ℕ) (hT : (T : ℝ) ≤ Real.sqrt (Fintype.card V)) :
    (panelData G T k).missing ≤ 2*(Live G T k).card :=
  panel_missing_le_of_le_ceil G T k (by exact_mod_cast hT.trans (Nat.le_ceil _))

end E713.Port
