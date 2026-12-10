import Submission.CoreSplit

/-!
# Expanding cores, their augmented labels, and eligible vertices

`Setup` keeps the disjoint expanding parts separate from the vertices assigned
an augmented label. The degree guarantees for an augmented vertex count
neighbors in the **actual part**, not merely in its augmented label class.
All size and degree estimates use natural numbers.
-/

namespace Erdos184.Core

open Finset
open scoped BigOperators

variable {V : Type*}

/-- The core data at natural scale `r` for a finite graph and an initial set
of high-degree vertices `F`. Low vertices do not carry a core label. -/
structure Setup [Fintype V] (G : SimpleGraph V) (F : Finset V) (r : ℕ) where
  parts : Finset (Finset V)
  label : V → Finset V
  low : Finset V
  eligible : Finset V
  parts_nonempty : parts.Nonempty
  parts_disjoint : ∀ {Q}, Q ∈ parts → ∀ {R}, R ∈ parts → Q ≠ R → Disjoint Q R
  two_le_card : ∀ Q ∈ parts, 2 ≤ Q.card
  large : ∀ Q ∈ parts, r ^ 995 ≤ 2 * Q.card
  expands : ∀ Q ∈ parts, Expands G (r ^ 980) Q
  parts_card : parts.card ≤ r ^ 7
  label_of_mem : ∀ {Q}, Q ∈ parts → ∀ {x}, x ∈ Q → label x = Q
  mem_low_iff : ∀ x, x ∈ low ↔ label x ∉ parts
  aug_degree : ∀ x, x ∉ low → r ^ 839 ≤ degreeIn G (label x) x
  core_degree : ∀ {Q}, Q ∈ parts → ∀ {x}, x ∈ Q → r ^ 980 ≤ degreeIn G Q x
  eligible_subset : eligible ⊆ F
  eligible_core : ∀ {x}, x ∈ eligible → x ∈ label x ∧ label x ∈ parts
  eligible_card : Fintype.card V ≤ 8 * eligible.card
  degree_low : ∀ {x}, x ∈ eligible → degreeIn G low x ≤ r ^ 904
  degree_eligible : ∀ {y}, y ∈ low → degreeIn G eligible y ≤ r ^ 846

variable (G : SimpleGraph V)

open scoped Classical in
/-- Monotonicity in the set of potential neighbors. -/
theorem degreeIn_mono {A B : Finset V} (hAB : A ⊆ B) (x : V) :
    degreeIn G A x ≤ degreeIn G B x := card_le_card (filter_subset_filter _ hAB)

open scoped Classical in
/-- Count neighbors using a cover; the covering parts need not be disjoint. -/
theorem degreeIn_le_sum_of_cover {A : Finset V} {B : Finset (Finset V)}
    (hcover : ∀ z ∈ A, ∃ Q ∈ B, z ∈ Q) (x : V) :
    degreeIn G A x ≤ ∑ Q ∈ B, degreeIn G Q x := by
  refine le_trans ?_ (card_biUnion_le (s := B) (t := fun Q ↦ Q.filter (G.Adj x)))
  apply card_le_card
  intro z hz
  obtain ⟨hzA, haz⟩ := mem_filter.mp hz
  obtain ⟨Q, hQB, hzQ⟩ := hcover z hzA
  exact mem_biUnion.mpr ⟨Q, hQB, mem_filter.mpr ⟨hzQ, haz⟩⟩

open scoped Classical in
/-- Use singleton cuts to get the minimum degree of a nonsingleton expander. -/
theorem Expands.le_degreeIn {h : ℕ} {Q : Finset V} (hexp : Expands G h Q)
    (hQ : 2 ≤ Q.card) {x : V} (hx : x ∈ Q) : h ≤ degreeIn G Q x := by
  have hs : {x} ⊆ Q := singleton_subset_iff.mpr hx
  have hsize := card_sdiff_add_card_eq_card hs
  rw [card_singleton] at hsize
  have hcut := hexp {x} hs
  rw [card_singleton, min_eq_left (by omega), Nat.mul_one, card_interedges_eq_sum_degreeIn,
    sum_singleton] at hcut
  exact hcut.trans (degreeIn_mono G sdiff_subset x)

open scoped Classical in
/-- Double-count adjacencies between two sets (without a disjointness assumption). -/
theorem card_mul_degree_le_card_mul_degree {A B : Finset V} {a b : ℕ}
    (hA : ∀ x ∈ A, a ≤ degreeIn G B x) (hB : ∀ y ∈ B, degreeIn G A y ≤ b) :
    A.card * a ≤ B.card * b := by
  calc
    _ = ∑ _x ∈ A, a := by simp
    _ ≤ ∑ x ∈ A, degreeIn G B x := sum_le_sum hA
    _ = (G.interedges B A).card :=
      (card_interedges_eq_sum_degreeIn G A B).symm.trans (card_interedges_swap G A B)
    _ = ∑ y ∈ B, degreeIn G A y := card_interedges_eq_sum_degreeIn G B A
    _ ≤ ∑ _y ∈ B, b := sum_le_sum hB
    _ = _ := by simp

open scoped Classical in
/-- Choose labels for a subfamily `B` of a partition. Members of cores keep
their own label; outside the cores use any part containing `g` neighbors, if
one exists. Hence an unlabelled vertex has fewer than `g` neighbors per core. -/
private theorem exists_core_labels {S : Finset V} (P : Finpartition S) {B : Finset (Finset V)}
    (hBP : B ⊆ P.parts) (g : ℕ) (hcore : ∀ Q ∈ B, ∀ x ∈ Q, g ≤ degreeIn G Q x) :
    ∃ label : V → Finset V,
      (∀ Q ∈ B, ∀ x ∈ Q, label x = Q) ∧
      (∀ x, label x ∈ B → g ≤ degreeIn G (label x) x) ∧
      (∀ x, label x ∉ B → ∀ Q ∈ B, degreeIn G Q x < g) := by
  let Good := fun (x : V) (Q : Finset V) ↦ Q ∈ B ∧ g ≤ degreeIn G Q x
  let label := fun x : V ↦ if P.part x ∈ B then P.part x
    else if h : ∃ Q, Good x Q then h.choose else ∅
  have hpart : ∀ x, P.part x ∈ B → x ∈ P.part x := by
    intro x hx
    exact P.mem_part_self.mpr (P.part_mem.mp (hBP hx))
  refine ⟨label, ?_, ?_, ?_⟩
  · intro Q hQ x hx
    simp only [label, P.part_eq_of_mem (hBP hQ) hx, if_pos hQ]
  · intro x hl
    by_cases hx : P.part x ∈ B
    · simpa only [label, if_pos hx] using hcore (P.part x) hx x (hpart x hx)
    simp only [label, if_neg hx] at hl ⊢
    by_cases h : ∃ R, Good x R
    · rw [dif_pos h]
      exact h.choose_spec.2
    · rw [dif_neg h] at hl
      exact (P.empty_notMem_parts (hBP hl)).elim
  · intro x hl Q hQ
    by_contra! hd
    have hh : ∃ R, Good x R := ⟨Q, hQ, hd⟩
    apply hl
    by_cases hx : P.part x ∈ B
    · simpa only [label, if_pos hx] using hx
    · simpa only [label, if_neg hx, dif_pos hh] using hh.choose_spec.1

open scoped Classical in
/-- The same degree as mathlib's, for *any* choice of local neighbor `Fintype`. -/
theorem degreeIn_univ_eq_degree [Fintype V] (x : V) [Fintype (G.neighborSet x)] :
    degreeIn G univ x = G.degree x := by
  change (univ.filter (G.Adj x)).card = (G.neighborFinset x).card
  congr 1
  ext y
  simp

private lemma absorb_one_power {c r a b : ℕ} (hr : 0 < r) (hc : c ≤ r) (hab : a < b) :
    c * r ^ a ≤ r ^ b := calc
  c * r ^ a ≤ r * r ^ a := Nat.mul_le_mul_right _ hc
  _ = r ^ (a + 1) := (pow_succ' ..).symm
  _ ≤ r ^ b := Nat.pow_le_pow_right hr hab

/-- Common cancellation for both discarded sets. -/
private lemma loss_sixteenth {n d m t : ℕ} (hd : 0 < d)
    (hn : n * d ≤ m * t) (hgap : 16 * t ≤ d) : 16 * n ≤ m := by
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    16 * n * d = 16 * (n * d) := by ac_rfl
    _ ≤ 16 * (m * t) := Nat.mul_le_mul_left _ hn
    _ = m * (16 * t) := by ac_rfl
    _ ≤ m * d := Nat.mul_le_mul_left _ hgap

/-- Apply the sparse-split loss estimate, spending at most `m/16` vertices. -/
private lemma small_parts_loss {r n m : ℕ} (hr : 64 ≤ r) (hlog : m.log2 + 1 ≤ r)
    (hn : n ≤ 4 * r ^ 980 * m * (m.log2 + 1) / r ^ 995) : 16 * n ≤ m := by
  have hrpos : 0 < r := by omega
  apply loss_sixteenth (d := r ^ 995) (t := 4 * r ^ 980 * r) (pow_pos hrpos _)
  · calc
      n * r ^ 995 ≤ 4 * r ^ 980 * m * (m.log2 + 1) :=
        (Nat.le_div_iff_mul_le (pow_pos hrpos _)).mp hn
      _ ≤ 4 * r ^ 980 * m * r := Nat.mul_le_mul_left _ hlog
      _ = m * (4 * r ^ 980 * r) := by ac_rfl
  · calc
      16 * (4 * r ^ 980 * r) = 64 * r ^ (980 + 1) := by
        rw [pow_succ r 980, show (64 : ℕ) = 16 * 4 by decide]; ac_rfl
      _ ≤ r ^ 995 := absorb_one_power hrpos hr (by decide)

private lemma big_parts_count {r n m : ℕ} (hr : 64 ≤ r) (hmax : m ≤ r ^ 1001)
    (hn : n ≤ 2 * m / r ^ 995) : n ≤ r ^ 7 := by
  apply hn.trans (Nat.div_le_of_le_mul ?_)
  calc
    2 * m ≤ 2 * r ^ 1001 := Nat.mul_le_mul_left _ hmax
    _ ≤ r ^ (995 + 7) := absorb_one_power (by omega) (by omega) (by decide)
    _ = r ^ 995 * r ^ 7 := pow_add ..

private lemma two_le_of_big {r k q : ℕ} (hr : 3 ≤ r) (hk : k ≠ 0) (h : r ^ k ≤ 2 * q) :
    2 ≤ q := by
  have hl := Nat.le_self_pow hk r
  omega

variable [Fintype V]

set_option exponentiation.threshold 1001 in
open scoped Classical in
/-- Build the cores, augment their labels, and prune the eligible set. Each of
the two discarded sets has size at most one sixteenth of the ambient order.
The lower order bound is used only to ensure that some core is present. -/
theorem exists_setup (F : Finset V) {r : ℕ} (hr : 64 ≤ r)
    (hmin : r ^ 1000 ≤ Fintype.card V) (hmax : Fintype.card V ≤ r ^ 1001)
    (hlog : (Fintype.card V).log2 + 1 ≤ r) (hsize : Fintype.card V ≤ 4 * F.card)
    (hdeg : ∀ x ∈ F, r ^ 995 ≤ degreeIn G univ x) : Nonempty (Setup G F r) := by
  set m := Fintype.card V
  have hrpos : 0 < r := by omega
  have hδ : 0 < r ^ 995 := pow_pos hrpos _
  obtain ⟨P, hexp, _, hsmall, hbig⟩ := exists_expanding_finpartition_with_sizes G (r ^ 980)
    (subset_univ F) hδ hdeg
  simp only [card_univ] at hsmall hbig
  let B := P.parts.filter fun Q ↦ r ^ 995 ≤ 2 * Q.card
  let small := F.filter fun x ↦ 2 * (P.part x).card < r ^ 995
  let F₀ := F \ small
  have hBP : B ⊆ P.parts := filter_subset ..
  have hBcard : B.card ≤ r ^ 7 := big_parts_count hr hmax hbig
  have hscard : 16 * small.card ≤ m := small_parts_loss hr hlog hsmall
  have hBsize : ∀ Q ∈ B, 2 ≤ Q.card := fun _ hQ ↦
    two_le_of_big (r := r) (k := 995) (by omega) (by decide) (mem_filter.mp hQ).2
  have hcore : ∀ Q ∈ B, ∀ x ∈ Q, r ^ 980 ≤ degreeIn G Q x :=
    fun Q hQ _x hx ↦ Expands.le_degreeIn G (hexp Q (hBP hQ)) (hBsize Q hQ) hx
  have hcover : ∀ x ∈ F₀, ∃ Q ∈ B, x ∈ Q := by
    intro x hx
    obtain ⟨hxF, hxns⟩ := mem_sdiff.mp hx
    have hge : r ^ 995 ≤ 2 * (P.part x).card := by
      by_contra! hlt
      exact hxns (mem_filter.mpr ⟨hxF, hlt⟩)
    exact ⟨P.part x, mem_filter.mpr ⟨P.part_mem.mpr (mem_univ x), hge⟩, P.mem_part (mem_univ x)⟩
  obtain ⟨label, hlabel, haug, hunlabel⟩ := exists_core_labels G P hBP (r ^ 839)
    (fun Q hQ x hx ↦ (Nat.pow_le_pow_right hrpos (show 839 ≤ 980 by decide)).trans (hcore Q hQ x hx))
  let L := univ.filter fun x ↦ label x ∉ B
  have hL : ∀ x, x ∈ L ↔ label x ∉ B := by simp [L]
  have hLF₀ : ∀ y ∈ L, degreeIn G F₀ y ≤ r ^ 846 := by
    intro y hy
    calc
      degreeIn G F₀ y ≤ ∑ Q ∈ B, degreeIn G Q y := degreeIn_le_sum_of_cover G hcover y
      _ ≤ ∑ _Q ∈ B, r ^ 839 := sum_le_sum fun Q hQ ↦ (hunlabel y ((hL y).mp hy) Q hQ).le
      _ = B.card * r ^ 839 := by simp
      _ ≤ r ^ 7 * r ^ 839 := Nat.mul_le_mul_right _ hBcard
      _ = r ^ 846 := (pow_add r 7 839).symm
  -- Every heavy vertex sends many edges to L, whose vertices have degree at most r^846 into F₀.
  let heavy := F₀.filter fun x ↦ r ^ 904 < degreeIn G L x
  let E := F₀ \ heavy
  have hHF₀ : heavy ⊆ F₀ := filter_subset ..
  have hEF₀ : E ⊆ F₀ := sdiff_subset
  have hHcard : 16 * heavy.card ≤ m := by
    apply loss_sixteenth (d := r ^ 904) (t := r ^ 846) (pow_pos hrpos _)
    · calc
        heavy.card * r ^ 904 ≤ L.card * r ^ 846 := card_mul_degree_le_card_mul_degree G
          (fun _ hx ↦ (mem_filter.mp hx).2.le)
          (fun y hy ↦ (degreeIn_mono G hHF₀ y).trans (hLF₀ y hy))
        _ ≤ m * r ^ 846 := Nat.mul_le_mul_right _ L.card_le_univ
    · exact absorb_one_power hrpos (by omega) (by decide)
  have hEcard : m ≤ 8 * E.card := by
    have h₀ : F₀.card + small.card = F.card := card_sdiff_add_card_eq_card (filter_subset ..)
    have h₁ : E.card + heavy.card = F₀.card := card_sdiff_add_card_eq_card hHF₀
    omega
  have hEcore : ∀ {x}, x ∈ E → x ∈ label x ∧ label x ∈ B := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := hcover x (hEF₀ hx)
    rw [hlabel Q hQ x hxQ]
    exact ⟨hxQ, hQ⟩
  have hmpos : 0 < m := (pow_pos hrpos 1000).trans_le hmin
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < E.card by omega)
  refine ⟨{
    parts := B
    label := label
    low := L
    eligible := E
    parts_nonempty := ⟨label x, (hEcore hx).2⟩
    parts_disjoint := fun {_} hQ {_} hR hne ↦ P.disjoint (hBP hQ) (hBP hR) hne
    two_le_card := hBsize
    large := fun _ hQ ↦ (mem_filter.mp hQ).2
    expands := fun Q hQ ↦ hexp Q (hBP hQ)
    parts_card := hBcard
    label_of_mem := fun {Q} hQ {z} hz ↦ hlabel Q hQ z hz
    mem_low_iff := hL
    aug_degree := fun z hz ↦ haug z (by by_contra hn; exact hz ((hL z).mpr hn))
    core_degree := fun {Q} hQ {z} hz ↦ hcore Q hQ z hz
    eligible_subset := hEF₀.trans sdiff_subset
    eligible_core := hEcore
    eligible_card := hEcard
    degree_low := ?_
    degree_eligible := fun hy ↦ (degreeIn_mono G hEF₀ _).trans (hLF₀ _ hy) }⟩
  intro z hz
  by_contra! hh
  exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hEF₀ hz, hh⟩)

/-- Variant taking the initial high-degree bound in terms of mathlib's
`SimpleGraph.degree`, also with nonclassical local finiteness instances. -/
theorem exists_setup_of_degree [G.LocallyFinite] (F : Finset V) {r : ℕ} (hr : 64 ≤ r)
    (hmin : r ^ 1000 ≤ Fintype.card V) (hmax : Fintype.card V ≤ r ^ 1001)
    (hlog : (Fintype.card V).log2 + 1 ≤ r) (hsize : Fintype.card V ≤ 4 * F.card)
    (hdeg : ∀ x ∈ F, r ^ 995 ≤ G.degree x) : Nonempty (Setup G F r) :=
  exists_setup G F hr hmin hmax hlog hsize fun x hx ↦ (degreeIn_univ_eq_degree G x).symm ▸ hdeg x hx

namespace Setup

variable {G : SimpleGraph V} {F : Finset V} {r : ℕ} (s : Setup G F r)

/-- Mathlib's pairwise-disjoint form, e.g. for `Finset.sum_biUnion`. -/
theorem pairwiseDisjoint : (s.parts : Set (Finset V)).PairwiseDisjoint id := by
  intro Q hQ R hR hne
  exact s.parts_disjoint hQ hR hne

theorem label_mem_iff {x : V} : s.label x ∈ s.parts ↔ x ∉ s.low := by
  simp only [s.mem_low_iff, not_not]

open scoped Classical in
/-- The augmented class of `Q`. Unlike `Q` this also includes noncore vertices
which have been assigned to it. Use with `Q ∈ s.parts`. -/
noncomputable def augmented (Q : Finset V) : Finset V := univ.filter (s.label · = Q)

@[simp] theorem mem_augmented {Q : Finset V} {x : V} : x ∈ s.augmented Q ↔ s.label x = Q := by
  simp [augmented]

theorem subset_augmented {Q : Finset V} (hQ : Q ∈ s.parts) : Q ⊆ s.augmented Q :=
  fun _ hx ↦ s.mem_augmented.mpr (s.label_of_mem hQ hx)

theorem augmented_disjoint {Q R : Finset V} (hne : Q ≠ R) :
    Disjoint (s.augmented Q) (s.augmented R) :=
  disjoint_left.mpr fun _ hxQ hxR ↦ hne ((s.mem_augmented.mp hxQ).symm.trans (s.mem_augmented.mp hxR))

theorem augmented_disjoint_low {Q : Finset V} (hQ : Q ∈ s.parts) : Disjoint (s.augmented Q) s.low := by
  apply disjoint_left.mpr
  intro x hx
  exact s.label_mem_iff.mp (by rwa [s.mem_augmented.mp hx])

/-- In particular, no actual core intersects the low set. -/
theorem disjoint_low {Q : Finset V} (hQ : Q ∈ s.parts) : Disjoint Q s.low :=
  (s.augmented_disjoint_low hQ).mono_left (s.subset_augmented hQ)

theorem eligible_disjoint_low : Disjoint s.eligible s.low :=
  disjoint_left.mpr fun _ hx ↦ s.label_mem_iff.mp (s.eligible_core hx).2

/-- The classes indexed by actual parts cover exactly the non-low vertices. -/
theorem biUnion_augmented [DecidableEq V] : s.parts.biUnion s.augmented = univ \ s.low := by
  ext x
  constructor
  · intro hx
    obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ x, s.label_mem_iff.mp (by rwa [s.mem_augmented.mp hxQ])⟩
  · intro hx
    exact mem_biUnion.mpr ⟨_, s.label_mem_iff.mpr (mem_sdiff.mp hx).2, s.mem_augmented.mpr rfl⟩

/-- Augmented vertices have many neighbors in the original, unaugmented core. -/
theorem aug_degree_of_mem {Q : Finset V} (hQ : Q ∈ s.parts) {x : V} (hx : x ∈ s.augmented Q) :
    r ^ 839 ≤ degreeIn G Q x := by
  have hn := disjoint_left.mp (s.augmented_disjoint_low hQ) hx
  simpa only [s.mem_augmented.mp hx] using s.aug_degree x hn

end Setup

end Erdos184.Core
