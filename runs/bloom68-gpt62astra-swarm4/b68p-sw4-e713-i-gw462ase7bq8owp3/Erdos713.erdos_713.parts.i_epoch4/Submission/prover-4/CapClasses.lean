import Submission.CapLock
import Submission.CapEnergy

/-!
# Extraction of eight-label near-twin classes

The graph throughout is the locked graph, **before** deletion of incomplete
blocks. Counts of wedges and of lost arcs are ordered. `extract_classes` gives
a finite certificate directly from the variance and the nongeneric wedge count.
-/

noncomputable section
namespace E713.CapClasses
open Finset CapLock

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The labels retained by the partition. -/
def covered (B : Finset (Finset V)) : Finset V := B.biUnion id

/-- All entries of a between-class adjacency block are present. -/
def Full (C D : Finset V) : Prop := ∀ z ∈ C, ∀ w ∈ D, G.Adj z w

/-- Membership in a full block between distinct retained classes. -/
def Kept (B : Finset (Finset V)) (v x : V) : Prop :=
  ∃ C ∈ B, ∃ D ∈ B, C ≠ D ∧ v ∈ C ∧ x ∈ D ∧ Full G C D

open scoped Classical in
/-- Every oriented input edge not retained, including edges with an uncovered
endpoint and edges internal to a class. -/
def dropArcs (B : Finset (Finset V)) : Finset (V × V) :=
  univ.filter fun p => G.Adj p.1 p.2 ∧ ¬ Kept G B p.1 p.2

omit [DecidableEq V] in
@[simp] lemma mem_dropArcs {B : Finset (Finset V)} {v x : V} :
    (v,x) ∈ dropArcs G B ↔ G.Adj v x ∧ ¬ Kept G B v x := by simp [dropArcs]

/-- The disjoint eight-label classes, with errors relative to *all* original
vertices and arcs. The sibling closeness is measured in `G`, not the block graph. -/
structure Certificate (K : ℕ) (ε : ℝ) where
  B : Finset (Finset V)
  apart : (B : Set (Finset V)).PairwiseDisjoint id
  eight : ∀ C ∈ B, C.card = 8
  close : ∀ C ∈ B, ∀ v ∈ C, ∀ z ∈ C, v ≠ z → Close G K v z
  miss : (((univ : Finset V) \ covered B).card : ℝ) ≤ ε * Fintype.card V
  loss : ((dropArcs G B).card : ℝ) ≤ ε * Fintype.card V * Real.sqrt (Fintype.card V)

/-- The candidate sibling set at an incidence. -/
def candidate (K : ℕ) (v x : V) : Finset V := insert v (M G K v x)

abbrev Regular (K : ℕ) := CapEnergy.regularWedge G (capacity G K) (Pass G K)

/-- On a generic wedge *both* candidates are the actual common neighborhood. -/
theorem regular_intersection {K : ℕ} {v x w : V} (hr : Regular G K v x w) :
    candidate G K v x = common G x w ∧ candidate G K v w = common G x w ∧
      (candidate G K v x).card = 8 := by
  rcases hr with ⟨hp,hc,hx,hw⟩
  change codeg G x w = 8 at hc
  have hax : capacity G K v x = 8 := by_contra fun h => hx (Or.inl h)
  have haw : capacity G K v w = 8 := by_contra fun h => hw (Or.inl h)
  have hcomm : common G w x = common G x w := inter_comm ..
  have hp' : Pass G K v w x :=
    ⟨fun h => hp.1 ((close_comm G).mp h), fun z hz => hp.2 z (hcomm ▸ hz)⟩
  exact ⟨(common_eq_of_pass_eq G hp (hc.trans hax.symm)).symm,
    (common_eq_of_pass_eq G hp' ((codeg_comm G w x).trans (hc.trans haw.symm))).symm.trans hcomm,
    (card_insert_M G K v x).trans hax⟩

open scoped Classical in
/-- Defects in one row of the ordered neighbor-pair array; no diagonal term. -/
def badRow (K : ℕ) (v x : V) : Finset V :=
  ((G.neighborFinset v).erase x).filter fun w => ¬ Regular G K v x w

def centerDefect (K : ℕ) (v : V) : ℝ :=
  ∑ x ∈ G.neighborFinset v, ((badRow G K v x).card : ℝ)

lemma sum_centerDefect (K : ℕ) : ∑ v, centerDefect G K v =
    CapEnergy.nongenericCount G (capacity G K) (Pass G K) := by
  simp [CapEnergy.nongenericCount, CapEnergy.wedgeSum, CapEnergy.flag, centerDefect,
    badRow, card_filter, Regular, Nat.cast_ite]
  congr!

/-- `t` is a small *constant*. At a typical center the minimum-defect row
loses at most `t*h` neighbors, where `h` is the square-root scale. -/
def typical (K : ℕ) (h t : ℝ) : Finset V :=
  univ.filter fun v => 3*h/2 ≤ (G.degree v : ℝ) ∧ centerDefect G K v ≤ t*h^2

/-- Neighbors certifying the specified candidate (hence adjacent to every label). -/
def support (K : ℕ) (v : V) (C : Finset V) : Finset V :=
  (G.neighborFinset v).filter fun w => candidate G K v w = C

lemma adj_of_support {K : ℕ} {v w z : V} {C : Finset V}
    (hw : w ∈ support G K v C) (hz : z ∈ C) : G.Adj z w := by
  obtain ⟨ha, he⟩ := mem_filter.mp hw
  rw [← he] at hz
  rcases mem_insert.mp hz with rfl | hz
  · exact (G.mem_neighborFinset ..).mp ha
  · exact ((mem_M G).mp hz).1.symm

/-- Data at a typical center needed in the closure step. -/
structure Local (K : ℕ) (h t : ℝ) (v : V) (C : Finset V) : Prop where
  root : v ∈ C
  eight : C.card = 8
  few : (((G.neighborFinset v) \ support G K v C).card : ℝ) ≤ t*h
  many : h ≤ ((support G K v C).card : ℝ)

/-- A row with at most `t*h` defects furnishes the local class. The anchor
itself agrees by reflexivity and is not added to the defect count. -/
theorem exists_local {K : ℕ} {h t : ℝ} (hh : 1 < h) (ht : 0 ≤ t) (ht' : t ≤ 1/4)
    {v : V} (hv : v ∈ typical G K h t) : ∃ C, Local G K h t v C := by
  classical
  obtain ⟨hd,hbad⟩ := (mem_filter.mp hv).2
  have hh' : 0 < h := by linarith
  have hnh : h ≤ (G.degree v : ℝ) := by linarith
  have hpos : 0 < G.degree v := by exact_mod_cast hh'.trans_le hnh
  have hne : (G.neighborFinset v).Nonempty := card_pos.mp (by simpa using hpos)
  have hsum : ∑ x ∈ G.neighborFinset v, ((badRow G K v x).card : ℝ) ≤
      ∑ _x ∈ G.neighborFinset v, t*h := by
    simp only [sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
    exact hbad.trans (by nlinarith only [mul_le_mul_of_nonneg_right hnh (mul_nonneg ht hh'.le)])
  obtain ⟨x,hx,hrow⟩ := exists_le_of_sum_le hne hsum
  let C := candidate G K v x
  have hout : (G.neighborFinset v) \ support G K v C ⊆ badRow G K v x := by
    intro w hw
    obtain ⟨hw, hdiff⟩ := mem_sdiff.mp hw
    have hne' : w ≠ x := by rintro rfl; exact hdiff (mem_filter.mpr ⟨hx,rfl⟩)
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne',hw⟩, fun hr => ?_⟩
    obtain ⟨h1,h2,_⟩ := regular_intersection G hr
    exact hdiff (mem_filter.mpr ⟨hw,h2.trans h1.symm⟩)
  have hfew : (((G.neighborFinset v) \ support G K v C).card : ℝ) ≤ t*h :=
    (Nat.cast_le.mpr (card_le_card hout)).trans hrow
  have hadd := card_sdiff_add_card_eq_card (filter_subset (fun w => candidate G K v w = C) (G.neighborFinset v))
  change _ + (support G K v C).card = (G.neighborFinset v).card at hadd
  have hdep : (((G.neighborFinset v) \ support G K v C).card : ℝ) + (support G K v C).card =
      G.degree v := by exact_mod_cast hadd
  have hth := mul_le_mul_of_nonneg_right ht' hh'.le
  have hmany : h ≤ ((support G K v C).card : ℝ) := by linarith
  have hgood : (badRow G K v x).card < ((G.neighborFinset v).erase x).card := by
    rw [card_erase_of_mem hx, SimpleGraph.card_neighborFinset_eq_degree]
    have : ((badRow G K v x).card : ℝ) + 1 < G.degree v := by linarith
    have : (badRow G K v x).card + 1 < G.degree v := by exact_mod_cast this
    omega
  obtain ⟨w,hw,hw'⟩ := exists_mem_notMem_of_card_lt_card hgood
  have hg : Regular G K v x w := by_contra fun hn => hw' (mem_filter.mpr ⟨hw,hn⟩)
  exact ⟨C, mem_insert_self .., (regular_intersection G hg).2.2, hfew, hmany⟩

/-- `h` common neighbors for *every* pair of members, not just root--mate pairs. -/
lemma Local.codeg_ge {K : ℕ} {h t : ℝ} {v z w : V} {C : Finset V}
    (H : Local G K h t v C) (hz : z ∈ C) (hw : w ∈ C) : h ≤ (codeg G z w : ℝ) := by
  apply H.many.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro x hx
  exact (mem_common G).mpr ⟨adj_of_support G hx hz, adj_of_support G hx hw⟩

lemma Local.close {K : ℕ} {h t : ℝ} {v z w : V} {C : Finset V}
    (H : Local G K h t v C) (hK : (K : ℝ) ≤ h) (hz : z ∈ C) (hw : w ∈ C) (hn : z ≠ w) :
    Close G K z w := ⟨hn, Nat.cast_le.mp (hK.trans (H.codeg_ge G hz hw))⟩

/-- If a member is also typical, its choice agrees. Many certifying neighbors
of `v` are adjacent to `z`, more than the number of exceptions at `z`. -/
theorem local_agreement {K : ℕ} {h t : ℝ} (hK : (K : ℝ) ≤ h) (hth : t*h < h)
    {v z : V} {C D : Finset V} (H : Local G K h t v C) (Z : Local G K h t z D)
    (hz : z ∈ C) : C = D := by
  have hlt : ((G.neighborFinset z) \ support G K z D).card < (support G K v C).card :=
    Nat.cast_lt.mp ((Z.few.trans_lt hth).trans_le H.many)
  obtain ⟨u,hu,hnot⟩ := exists_mem_notMem_of_card_lt_card hlt
  have huz := (G.mem_neighborFinset ..).mpr (adj_of_support G hu hz)
  have hsu : u ∈ support G K z D := by_contra fun hn => hnot (mem_sdiff.mpr ⟨huz,hn⟩)
  apply eq_of_subset_of_card_le _ (by rw [H.eight,Z.eight])
  intro w hw
  rw [← (mem_filter.mp hsu).2]
  by_cases he : w = z
  · exact mem_insert.mpr (.inl he)
  · exact mem_insert_of_mem ((mem_M G).mpr ⟨(adj_of_support G hu hw).symm, H.close G hK hz hw (Ne.symm he)⟩)

/-- Keep precisely those typical centers whose whole candidate is typical. -/
def cleanRoots (T : Finset V) (F : V → Finset V) : Finset V := T.filter fun v => F v ⊆ T

/-- A locally certified, closed family. Different root labels may represent
one and the same class; taking `U.image F` removes these repetitions. -/
structure ClosedFamily (K : ℕ) (h t : ℝ) (U : Finset V) (F : V → Finset V) : Prop where
  model : ∀ v ∈ U, Local G K h t v (F v)
  stable : ∀ v ∈ U, ∀ z ∈ F v, z ∈ U ∧ F z = F v

theorem clean_family {K : ℕ} {h t : ℝ} (hK : (K : ℝ) ≤ h) (hth : t*h < h)
    {T : Finset V} {F : V → Finset V} (H : ∀ v ∈ T, Local G K h t v (F v)) :
    ClosedFamily G K h t (cleanRoots T F) F where
  model v hv := H v (mem_filter.mp hv).1
  stable v hv z hz := by
    obtain ⟨hv,hs⟩ := mem_filter.mp hv
    have hzt := hs hz
    have he := local_agreement G hK hth (H v hv) (H z hzt) hz
    exact ⟨mem_filter.mpr ⟨hzt,he ▸ hs⟩,he.symm⟩

lemma ClosedFamily.covered_eq {K : ℕ} {h t : ℝ} {U : Finset V} {F : V → Finset V}
    (H : ClosedFamily G K h t U F) : covered (U.image F) = U := by
  ext z
  constructor
  · intro hz
    obtain ⟨C,hC,hz⟩ := mem_biUnion.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
    exact (H.stable v hv z hz).1
  · intro hz
    exact mem_biUnion.mpr ⟨F z,mem_image_of_mem F hz,(H.model z hz).root⟩

lemma ClosedFamily.apart {K : ℕ} {h t : ℝ} {U : Finset V} {F : V → Finset V}
    (H : ClosedFamily G K h t U F) : (↑(U.image F) : Set (Finset V)).PairwiseDisjoint id := by
  intro C hC D hD hne
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hD
  exact disjoint_left.mpr fun z hz hz' => hne ((H.stable v hv _ hz).2.symm.trans (H.stable x hx _ hz').2)

lemma ClosedFamily.eight {K : ℕ} {h t : ℝ} {U : Finset V} {F : V → Finset V}
    (H : ClosedFamily G K h t U F) {C : Finset V} (hC : C ∈ U.image F) : C.card = 8 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
  exact (H.model v hv).eight

lemma ClosedFamily.close {K : ℕ} {h t : ℝ} {U : Finset V} {F : V → Finset V}
    (H : ClosedFamily G K h t U F) (hK : (K : ℝ) ≤ h) {C : Finset V} (hC : C ∈ U.image F)
    {z w : V} (hz : z ∈ C) (hw : w ∈ C) (hne : z ≠ w) : Close G K z w := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
  exact (H.model v hv).close G hK hz hw hne

lemma centerDefect_nonneg (K : ℕ) (v : V) : 0 ≤ centerDefect G K v :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Markov at the center scale. If the degree is below `3h/2`, its deviation
from the target `m ≥ 2h` already pays at least `h²/4`. -/
theorem atypical_cost {K : ℕ} {h t m : ℝ} (hh : 0 ≤ h) (hm : 2*h ≤ m) (ht : t ≤ 1/4) :
    (((univ : Finset V) \ typical G K h t).card : ℝ) * (t*h^2) ≤
      CapEnergy.variance G m + CapEnergy.nongenericCount G (capacity G K) (Pass G K) := by
  let bad := (univ : Finset V) \ typical G K h t
  have hp (v : V) (hv : v ∈ bad) : t*h^2 ≤ ((G.degree v : ℝ) - m)^2 + centerDefect G K v := by
    have hn := (mem_sdiff.mp hv).2
    by_cases hd : 3*h/2 ≤ (G.degree v : ℝ)
    · have he : ¬ centerDefect G K v ≤ t*h^2 := fun he => hn (mem_filter.mpr ⟨mem_univ _,hd,he⟩)
      linarith only [lt_of_not_ge he, sq_nonneg ((G.degree v : ℝ)-m)]
    · have hgap : h/2 ≤ m - G.degree v := by linarith
      have hsq := (sq_le_sq₀ (by linarith only [hh] : 0 ≤ h/2) (by linarith : 0 ≤ m - G.degree v)).mpr hgap
      nlinarith only [hsq, mul_le_mul_of_nonneg_right ht (sq_nonneg h), centerDefect_nonneg G K v]
  calc
    _ = ∑ _v ∈ bad, t*h^2 := by simp [bad,nsmul_eq_mul]
    _ ≤ ∑ v ∈ bad, (((G.degree v : ℝ) - m)^2 + centerDefect G K v) := sum_le_sum hp
    _ ≤ ∑ v, (((G.degree v : ℝ) - m)^2 + centerDefect G K v) :=
      sum_le_univ_sum_of_nonneg fun v => add_nonneg (sq_nonneg _) (centerDefect_nonneg G K v)
    _ = _ := by rw [sum_add_distrib, sum_centerDefect, CapEnergy.variance]

private lemma card_biUnion_real {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → Finset β)
    {r : ℝ} (hr : ∀ a ∈ S, ((f a).card : ℝ) ≤ r) : ((S.biUnion f).card : ℝ) ≤ S.card*r := calc
  _ ≤ ((∑ a ∈ S, (f a).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
  _ = ∑ a ∈ S, ((f a).card : ℝ) := Nat.cast_sum ..
  _ ≤ ∑ _a ∈ S, r := sum_le_sum hr
  _ = _ := by simp [nsmul_eq_mul]

/-- A label outside `T` occurs in at most `14*A` choices from `T`. Each such
choice uses at least `h` of this label's close-mate mass, which is at most `14d`. -/
theorem owner_bound {K : ℕ} (hk : 31 ≤ K) (hl : Locked G K) {A h t : ℝ}
    (hK : (K : ℝ) ≤ h) (hh : 0 < h) (hd : ∀ z, (G.degree z : ℝ) ≤ A*h)
    {T : Finset V} {F : V → Finset V} (H : ∀ v ∈ T, Local G K h t v (F v))
    {z : V} (hz : z ∉ T) : ((T.filter fun v => z ∈ F v).card : ℝ) ≤ 14*A := by
  let S := T.filter fun v => z ∈ F v
  have hs : S ⊆ closeSet G K z := by
    intro v hv
    obtain ⟨hv,hzv⟩ := mem_filter.mp hv
    exact (mem_closeSet G).mpr ((H v hv).close G hK hzv (H v hv).root (fun e => hz (e ▸ hv)))
  have hm : ∑ v ∈ S, codeg G z v ≤ 14 * G.degree z :=
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans (closeMass_le G hk hl z)
  apply le_of_mul_le_mul_right _ hh
  calc
    _ = ∑ _v ∈ S, h := by simp [S,nsmul_eq_mul]
    _ ≤ ∑ v ∈ S, (codeg G z v : ℝ) := by
      apply sum_le_sum; intro v hv
      obtain ⟨hv,hzv⟩ := mem_filter.mp hv
      exact (H v hv).codeg_ge G hzv (H v hv).root
    _ ≤ 14*(G.degree z : ℝ) := by exact_mod_cast hm
    _ ≤ (14*A)*h := by linarith only [hd z]

/-- Charging each removed typical root to an atypical member of its candidate. -/
theorem clean_miss {K : ℕ} (hk : 31 ≤ K) (hl : Locked G K) {A h t : ℝ}
    (hK : (K : ℝ) ≤ h) (hh : 0 < h) (hd : ∀ z, (G.degree z : ℝ) ≤ A*h)
    {T : Finset V} {F : V → Finset V} (H : ∀ v ∈ T, Local G K h t v (F v)) :
    (((univ : Finset V) \ cleanRoots T F).card : ℝ) ≤
      (1+14*A) * ((univ \ T).card : ℝ) := by
  let bad := (univ : Finset V) \ T
  let owners (z : V) := T.filter fun v => z ∈ F v
  have hc : univ \ cleanRoots T F ⊆ bad ∪ bad.biUnion owners := by
    intro v hv
    by_cases hvt : v ∈ T
    · have hn : ¬ F v ⊆ T := fun hh => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvt,hh⟩)
      obtain ⟨z,hz,hnz⟩ := not_subset.mp hn
      exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_sdiff.mpr ⟨mem_univ _,hnz⟩,mem_filter.mpr ⟨hvt,hz⟩⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hvt⟩)
  have hb := card_biUnion_real bad owners (r := 14*A)
    (fun z hz => owner_bound G hk hl hK hh hd H (mem_sdiff.mp hz).2)
  have hsum : ((univ \ cleanRoots T F).card : ℝ) ≤ bad.card + ((bad.biUnion owners).card : ℝ) := by
    exact_mod_cast (card_le_card hc).trans (card_union_le ..)
  change _ ≤ (1+14*A) * (bad.card : ℝ)
  nlinarith only [hb, hsum]

/-- Pairs specified by their first label and a row of second labels. -/
private def rows (S : Finset V) (f : V → Finset V) : Finset (V × V) :=
  S.biUnion fun v => (f v).image fun x => (v,x)

omit [Fintype V] in
@[simp] private lemma mem_rows {S : Finset V} {f : V → Finset V} {v x : V} :
    (v,x) ∈ rows S f ↔ v ∈ S ∧ x ∈ f v := by simp [rows]

omit [Fintype V] in
private lemma card_rows {S : Finset V} {f : V → Finset V} {r : ℝ} (H : ∀ v ∈ S, ((f v).card : ℝ) ≤ r) :
    ((rows S f).card : ℝ) ≤ S.card*r :=
  card_biUnion_real _ _ fun v hv => (Nat.cast_le.mpr card_image_le).trans (H v hv)

/-- Oriented incidences not certifying the source class, with both endpoints retained. -/
def violations (K : ℕ) (U : Finset V) (F : V → Finset V) : Finset (V × V) :=
  rows U fun v => ((G.neighborFinset v \ support G K v (F v)).filter (· ∈ U))

@[simp] lemma mem_violations {K : ℕ} {U : Finset V} {F : V → Finset V} {v x : V} :
    (v,x) ∈ violations G K U F ↔ v ∈ U ∧ x ∈ U ∧ G.Adj v x ∧ x ∉ support G K v (F v) := by
  simp [violations, and_comm]

lemma ClosedFamily.few_violations {K : ℕ} {h t : ℝ} {U : Finset V} {F : V → Finset V}
    (H : ClosedFamily G K h t U F) : ((violations G K U F).card : ℝ) ≤ U.card*(t*h) :=
  card_rows fun v hv => (Nat.cast_le.mpr (card_filter_le ..)).trans (H.model v hv).few

/-- Both orientations of the block determined by an ordered pair of representatives. -/
private def rectangle (F : V → Finset V) (p : V × V) : Finset (V × V) :=
  F p.1 ×ˢ F p.2 ∪ F p.2 ×ˢ F p.1

/-- In an incomplete block with a one-entry, that entry's column is not
certified, or some row in the column is not certified in the reverse direction.
This works also for a diagonal block: looplessness rules out a full one. -/
private lemma incomplete_charge {K : ℕ} {h t : ℝ} {U : Finset V} {F : V → Finset V}
    (H : ClosedFamily G K h t U F) {v x : V} (hv : v ∈ U) (hx : x ∈ U)
    (he : G.Adj v x) (hloss : ¬ Kept G (U.image F) v x) :
    (v,x) ∈ (violations G K U F).biUnion (rectangle F) := by
  have hvv := (H.model v hv).root
  have hxx := (H.model x hx).root
  by_cases hcol : x ∈ support G K v (F v)
  · by_cases hall : ∀ z ∈ F v, z ∈ support G K x (F x)
    · have hfull : Full G (F v) (F x) := fun z hz w hw => (adj_of_support G (hall z hz) hw).symm
      have hne : F v ≠ F x := fun h => G.loopless.irrefl v (hfull v hvv v (h ▸ hvv))
      exact (hloss ⟨F v,mem_image_of_mem F hv,F x,mem_image_of_mem F hx,hne,hvv,hxx,hfull⟩).elim
    · obtain ⟨z,hz,hzbad⟩ : ∃ z ∈ F v, z ∉ support G K x (F x) := by simpa using hall
      have hst := H.stable v hv z hz
      apply mem_biUnion.mpr
      refine ⟨(x,z),(mem_violations G).mpr ⟨hx,hst.1,(adj_of_support G hcol hz).symm,hzbad⟩,?_⟩
      apply mem_union_right
      exact mem_product.mpr ⟨hst.2.symm ▸ hvv,hxx⟩
  · exact mem_biUnion.mpr ⟨(v,x),(mem_violations G).mpr ⟨hv,hx,he,hcol⟩,
      mem_union_left _ (mem_product.mpr ⟨hvv,hxx⟩)⟩

/-- Global count of **all** lost directed edges. A witness for an incomplete
block pays for at most `2*8^2` entries. Uncovered labels are paid for separately. -/
theorem ClosedFamily.drop_le {K : ℕ} {h t Δ : ℝ} {U : Finset V} {F : V → Finset V}
    (H : ClosedFamily G K h t U F) (hd : ∀ v, (G.degree v : ℝ) ≤ Δ) :
    ((dropArcs G (U.image F)).card : ℝ) ≤
      2*((univ \ U).card : ℝ)*Δ + 128*(U.card : ℝ)*(t*h) := by
  let S := (univ : Finset V) \ U
  let O := rows S (fun v => G.neighborFinset v)
  let R := violations G K U F
  let I := R.biUnion (rectangle F)
  have hO : (O.card : ℝ) ≤ S.card*Δ := card_rows fun v _ => by simpa using hd v
  have hI : (I.card : ℝ) ≤ R.card*128 := by
    apply card_biUnion_real; rintro ⟨z,w⟩ hp
    obtain ⟨hz,hw,_⟩ := (mem_violations G).mp hp
    have hle := card_union_le (F z ×ˢ F w) (F w ×ˢ F z)
    simp only [card_product,(H.model z hz).eight,(H.model w hw).eight] at hle
    exact_mod_cast hle
  have hcov : dropArcs G (U.image F) ⊆ (O ∪ O.image Prod.swap) ∪ I := by
    rintro ⟨v,x⟩ hp
    obtain ⟨he,hn⟩ := (mem_dropArcs G).mp hp
    by_cases hv : v ∈ U
    · by_cases hx : x ∈ U
      · exact mem_union_right _ (incomplete_charge G H hv hx he hn)
      · apply mem_union_left; apply mem_union_right
        exact mem_image.mpr ⟨(x,v),mem_rows.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hx⟩,(G.mem_neighborFinset ..).mpr he.symm⟩,rfl⟩
    · apply mem_union_left; apply mem_union_left
      exact mem_rows.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,(G.mem_neighborFinset ..).mpr he⟩
  have hsrc : (dropArcs G (U.image F)).card ≤ (O.card+O.card)+I.card := by
    apply (card_le_card hcov).trans
    exact (card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _)
  have hbound : ((dropArcs G (U.image F)).card : ℝ) ≤ O.card + (O.card : ℝ) + I.card := by exact_mod_cast hsrc
  have hR : (R.card : ℝ) ≤ U.card*(t*h) := H.few_violations G
  change _ ≤ 2*(S.card : ℝ)*Δ + _
  linarith only [hbound,hI,hO,hR]

/-- Scale-parameterized finite extraction. Here `m` is the degree target and
`h` is a lower comparison scale; at `m = √(8n)` take `h = √n`. The exceptional
vertex count is controlled by the two input errors, without any rounding term. -/
theorem extract_bounds {K : ℕ} (hk : 31 ≤ K) (hl : Locked G K) {A h t m : ℝ}
    (hK : (K : ℝ) ≤ h) (hh : 1 < h) (hm : 2*h ≤ m) (hA : 0 ≤ A)
    (ht : 0 < t) (ht' : t ≤ 1/4) (hd : ∀ v, (G.degree v : ℝ) ≤ A*h) :
    ∃ B : Finset (Finset V), (B : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ C ∈ B, C.card = 8) ∧ (∀ C ∈ B, ∀ v ∈ C, ∀ z ∈ C, v ≠ z → Close G K v z) ∧
      (((univ : Finset V) \ covered B).card : ℝ)*(t*h^2) ≤ (1+14*A) *
        (CapEnergy.variance G m + CapEnergy.nongenericCount G (capacity G K) (Pass G K)) ∧
      ((dropArcs G B).card : ℝ) ≤ 2*((univ \ covered B).card : ℝ)*(A*h) +
        128*(Fintype.card V : ℝ)*(t*h) := by
  let T := typical G K h t
  have hhp : 0 < h := by linarith only [hh]
  have hth : t*h < h := by nlinarith only [mul_le_mul_of_nonneg_right ht' hhp.le,hhp]
  let F (v : V) := if hv : v ∈ T then (exists_local G hh ht.le ht' hv).choose else ∅
  have H (v : V) (hv : v ∈ T) : Local G K h t v (F v) := by
    simpa only [F,dif_pos hv] using (exists_local G hh ht.le ht' hv).choose_spec
  let U := cleanRoots T F
  have HC : ClosedFamily G K h t U F := clean_family G hK hth H
  refine ⟨U.image F,HC.apart G,fun _ => HC.eight G,
    fun _ hC _ hv _ hz hne => HC.close G hK hC hv hz hne,?_⟩
  rw [HC.covered_eq G]
  constructor
  · have hc := clean_miss G hk hl hK hhp hd H
    have hb := atypical_cost G (K := K) hhp.le hm ht'
    calc
      _ ≤ ((1+14*A)*((univ \ T).card : ℝ))*(t*h^2) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (1+14*A)*(((univ \ T).card : ℝ)*(t*h^2)) := mul_assoc ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  · apply (HC.drop_le G hd).trans
    have hcard : (U.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
    gcongr

/-- Fixed small row-exception tolerance; neither the row nor the center test
needs an unspecified little-oh cutoff. -/
def tolerance (ε : ℝ) : ℝ := min (1/4) (ε/256)

lemma tolerance_pos {ε : ℝ} (hε : 0 < ε) : 0 < tolerance ε := lt_min (by norm_num) (by positivity)

/-- Budget for the **sum** of variance and ordered nongeneric wedges, in
units of `n²`. It depends only on the fixed degree cap and the desired accuracy. -/
def defectBudget (A ε : ℝ) : ℝ := tolerance ε * ε / (2*(1+2*A)*(1+14*A))

lemma defectBudget_pos {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) : 0 < defectBudget A ε := by
  unfold defectBudget
  exact div_pos (mul_pos (tolerance_pos hε) hε) (by positivity)

/-- Quantitative §4 certificate at `d₀ = √(8n)`. For each fixed `A` and `ε>0`
the allowed error is a positive constant times `n²`. Thus little-oh errors
yield arbitrarily small missing-vertex and directed-edge-loss fractions. -/
theorem extract_classes {K : ℕ} (hK : 31 ≤ K) (hl : Locked G K) {A ε : ℝ}
    (hscale : (K : ℝ) ≤ Real.sqrt (Fintype.card V)) (hA : 0 ≤ A) (hε : 0 < ε)
    (hdeg : ∀ v, (G.degree v : ℝ) ≤ A*Real.sqrt (Fintype.card V))
    (herr : CapEnergy.variance G (Real.sqrt (8*(Fintype.card V : ℝ))) +
      CapEnergy.nongenericCount G (capacity G K) (Pass G K) ≤ defectBudget A ε * (Fintype.card V : ℝ)^2) :
    Nonempty (Certificate G K ε) := by
  let n : ℝ := Fintype.card V
  let h := Real.sqrt n
  let m := Real.sqrt (8*n)
  let t := tolerance ε
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hh : 1 < h := by
    have hk' : (31 : ℝ) ≤ K := by exact_mod_cast hK
    exact (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 31) hk').trans_le hscale
  have hh0 : 0 < h := by linarith only [hh]
  have hn2 : h^2 = n := Real.sq_sqrt hn
  have hm : 2*h ≤ m := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    have hm2 : m^2 = 8*n := Real.sq_sqrt (by positivity)
    nlinarith only [hm2,hn2,hn]
  have ht : 0 < t := tolerance_pos hε
  have ht' : t ≤ 1/4 := min_le_left ..
  obtain ⟨B,hB,h8,hcl,hmass,hloss⟩ := extract_bounds G hK hl hscale hh hm hA ht ht' hdeg
  let c : ℝ := ((univ : Finset V) \ covered B).card
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hm' : c*(t*h^2) ≤ (1+14*A)*(defectBudget A ε*n^2) :=
    hmass.trans (mul_le_mul_of_nonneg_left herr (by positivity))
  have h1 : 0 < 1+2*A := by positivity
  have h2 : 0 < 1+14*A := by positivity
  have hshare : (1+2*A)*c ≤ ε*n/2 := by
    apply le_of_mul_le_mul_right (a := t*h^2) _ (by positivity)
    calc
      _ = (1+2*A)*(c*(t*h^2)) := mul_assoc ..
      _ ≤ (1+2*A)*((1+14*A)*(defectBudget A ε*n^2)) := mul_le_mul_of_nonneg_left hm' h1.le
      _ = _ := by
        rw [hn2, defectBudget]
        dsimp only [t]
        field_simp [h1.ne',h2.ne']
  have hmiss : c ≤ ε*n := by nlinarith only [hshare,mul_nonneg hA hc0,mul_nonneg hε.le hn]
  have hrow : 128*t ≤ ε/2 := by
    have hmin : t ≤ ε/256 := min_le_right ..
    linarith only [hmin]
  refine ⟨⟨B,hB,h8,hcl,hmiss,hloss.trans ?_⟩⟩
  change 2*c*(A*h) + 128*n*(t*h) ≤ ε*n*h
  have h1' := mul_le_mul_of_nonneg_right hshare hh0.le
  have h2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrow hn) hh0.le
  nlinarith only [h1',h2',mul_nonneg hc0 hh0.le]

end E713.CapClasses
