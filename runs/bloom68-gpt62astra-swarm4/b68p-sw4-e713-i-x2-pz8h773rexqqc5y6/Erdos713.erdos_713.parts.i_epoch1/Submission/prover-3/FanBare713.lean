import Submission.FanGuest713

/-!
# An oriented extremal bound for the bare fan guest

The bipartition is only required to cover the support of the host. First prune
small positive degrees. In a suitably chosen right neighbourhood `X`, few
ordered pairs are light (have fewer than 100 common neighbours). Use the
typical part of `X` to place the private leaves of disjoint contact stars,
then choose heads in `X` and two fresh common neighbours for every flag.
-/

namespace Erdos713.FanBare

open Finset SimpleGraph Function Erdos713.NonFano Erdos713.FanGuest
open scoped Classical

universe u
variable {V : Type u} [Fintype V]

/- ## Cleaning on the fixed vertex type -/

private noncomputable def score (d : ℝ) (H : SimpleGraph V) : ℝ :=
  H.edgeFinset.card - d * (Fintype.card H.support : ℝ)

private lemma score_eq (d : ℝ) (H : SimpleGraph V) [Fintype H.edgeSet] [Fintype H.support] :
    score d H = H.edgeFinset.card - d * (Fintype.card H.support : ℝ) := by
  unfold score
  congr!

/-- Prune below a real degree threshold, spending at most `d*n` edges.
Maximizing a score lets deleted vertices stay in the ambient type as isolates. -/
private lemma prune (D : SimpleGraph V) [Fintype D.edgeSet] {d : ℝ} (hd : 0 ≤ d) :
    ∃ H : SimpleGraph V, H ≤ D ∧ (D.edgeFinset.card : ℝ) - d * Fintype.card V ≤ H.edgeFinset.card ∧
      ∀ x ∈ H.support, d ≤ (H.degree x : ℝ) := by
  let P := univ.filter (fun H : SimpleGraph V ↦ H ≤ D)
  have memP {H : SimpleGraph V} : H ∈ P ↔ H ≤ D := by simp [P]
  obtain ⟨H, hH, hm⟩ := P.exists_max_image (score d) ⟨D, memP.mpr le_rfl⟩
  have hHD := memP.mp hH
  refine ⟨H, hHD, ?_, ?_⟩
  · have hp := hm D (memP.mpr le_rfl)
    rw [score_eq d D, score_eq d H] at hp
    have hs : (Fintype.card D.support : ℝ) ≤ Fintype.card V :=
      Nat.cast_le.mpr (Fintype.card_subtype_le _)
    have hcharge : 0 ≤ d * (Fintype.card H.support : ℝ) := by positivity
    linarith only [hp, mul_le_mul_of_nonneg_left hs hd, hcharge]
  · intro x hx
    let J := H.deleteIncidenceSet x
    have hJ : J ≤ H := H.deleteIncidenceSet_le x
    have hp := hm J (memP.mpr (hJ.trans hHD))
    have he : (J.edgeFinset.card : ℝ) = H.edgeFinset.card - (H.degree x : ℝ) := by
      dsimp only [J]
      rw [H.card_edgeFinset_deleteIncidenceSet, Nat.cast_sub (H.degree_le_card_edgeFinset x)]
    have hs : Fintype.card J.support + 1 ≤ Fintype.card H.support := by
      have := H.card_support_deleteIncidenceSet hx
      have : 0 < Fintype.card H.support := Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
      dsimp only [J]
      omega
    have hs' : (Fintype.card J.support : ℝ) + 1 ≤ Fintype.card H.support := by exact_mod_cast hs
    rw [score_eq d J, score_eq d H, he] at hp
    linarith only [hp, mul_le_mul_of_nonneg_left hs' hd]

/- ## Counting light wedges -/

private noncomputable def common (H : SimpleGraph V) (x z : V) : Finset V :=
  H.neighborFinset x ∩ H.neighborFinset z

private noncomputable def bad (H : SimpleGraph V) (X : Finset V) (x : V) : Finset V :=
  X.filter fun z ↦ (common H x z).card < 100

private noncomputable def mass (H : SimpleGraph V) (X : Finset V) : ℕ :=
  ∑ x ∈ X, (bad H X x).card

/-- Exchange the right centre of a light wedge with its ordered pair of ends.
A light pair can occur for at most 100 centres in the whole host. Diagonals
need not be charged separately: later we explicitly reserve all private leaves. -/
private lemma sum_mass (H : SimpleGraph V) (T : Finset V) :
    ∑ b ∈ T, mass H (H.neighborFinset b) ≤ 100 * Fintype.card V ^ 2 := by
  let L := univ.filter (fun p : V × V ↦ (common H p.1 p.2).card < 100)
  let rel (b : V) (p : V × V) := H.Adj b p.1 ∧ H.Adj b p.2
  have above (b : V) : L.bipartiteAbove rel b =
      (H.neighborFinset b ×ˢ H.neighborFinset b).filter (fun p ↦ (common H p.1 p.2).card < 100) := by
    ext p
    simp only [mem_bipartiteAbove, L, rel, mem_filter, mem_univ, true_and, mem_product,
      mem_neighborFinset, and_comm]
  have below (p : V × V) : T.bipartiteBelow rel p ⊆ common H p.1 p.2 := by
    intro b hb
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hb
    exact mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr h₁.symm, (H.mem_neighborFinset _ _).mpr h₂.symm⟩
  calc
    _ = ∑ b ∈ T, (L.bipartiteAbove rel b).card := by
      simp only [above, card_filter, sum_product, bad, mass]
    _ = ∑ p ∈ L, (T.bipartiteBelow rel p).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _ ∈ L, 100 := sum_le_sum fun p hp ↦
      (card_le_card (below p)).trans ((mem_filter.mp hp).2.le)
    _ = 100 * L.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 100 (by simpa only [Fintype.card_prod, pow_two] using card_le_univ L)

/-- A right neighbourhood with positive degree and few light ordered pairs. -/
private lemma good_neighborhood (H : SimpleGraph V) {A B : Set V} (hcut : H.IsBipartiteWith A B)
    {d : ℝ} (hd : ∀ x ∈ H.support, d ≤ (H.degree x : ℝ))
    (hm : 12800 * (Fintype.card V : ℝ) ^ 2 < d * H.edgeFinset.card) :
    ∃ b ∈ B, 128 * mass H (H.neighborFinset b) < (H.degree b) ^ 2 := by
  let T := B.toFinset
  have hcut' : H.IsBipartiteWith (A.toFinset : Set V) (T : Set V) := by simpa [T] using hcut
  have he : ∑ b ∈ T, H.degree b = H.edgeFinset.card := isBipartiteWith_sum_degrees_eq_card_edges' hcut'
  by_contra! hnone
  have hu : ∑ b ∈ T, H.degree b ^ 2 ≤ 12800 * Fintype.card V ^ 2 := calc
    _ ≤ ∑ b ∈ T, 128 * mass H (H.neighborFinset b) :=
      sum_le_sum fun b hb ↦ hnone b (Set.mem_toFinset.mp hb)
    _ = 128 * ∑ b ∈ T, mass H (H.neighborFinset b) := (mul_sum ..).symm
    _ ≤ 128 * (100 * Fintype.card V ^ 2) := Nat.mul_le_mul_left _ (sum_mass H T)
    _ = _ := by ring
  have hdeg (b : V) : d * H.degree b ≤ (H.degree b : ℝ)^2 := by
    by_cases hb : b ∈ H.support
    · simpa only [pow_two] using mul_le_mul_of_nonneg_right (hd b hb) (Nat.cast_nonneg (H.degree b))
    · simp [(H.degree_eq_zero_iff_notMem_support b).mpr hb]
  apply hm.not_ge
  calc
    d * H.edgeFinset.card = d * ∑ b ∈ T, (H.degree b : ℝ) := by congr 1; exact_mod_cast he.symm
    _ ≤ ∑ b ∈ T, (H.degree b : ℝ)^2 := by rw [mul_sum]; exact sum_le_sum fun b _ ↦ hdeg b
    _ ≤ _ := by exact_mod_cast hu

private noncomputable def typical (H : SimpleGraph V) (X : Finset V) : Finset V :=
  X.filter (fun a ↦ 64 * (bad H X a).card ≤ X.card)

/-- At least half the right neighbourhood consists of typical leaves. -/
private lemma typical_large (H : SimpleGraph V) (X : Finset V) (hX : 128 * mass H X < X.card ^ 2) :
    X.card ≤ 2 * (typical H X).card := by
  let T := X.filter (fun a ↦ ¬64 * (bad H X a).card ≤ X.card)
  have hsub : T ⊆ X := filter_subset ..
  have ht : T.card * X.card ≤ 64 * mass H X := calc
    _ = ∑ _ ∈ T, X.card := by simp
    _ ≤ ∑ a ∈ T, 64 * (bad H X a).card := sum_le_sum fun _ ha ↦ (lt_of_not_ge (mem_filter.mp ha).2).le
    _ ≤ ∑ a ∈ X, 64 * (bad H X a).card := sum_le_sum_of_subset hsub
    _ = _ := (mul_sum ..).symm
  have hlt : 2 * T.card < X.card := by
    apply Nat.lt_of_mul_lt_mul_right (a := X.card)
    nlinarith only [ht, hX]
  have hpart : (typical H X).card + T.card = X.card := card_filter_add_card_filter_not _
  omega

/-- Quantitative data for the embedding: `S` has many outgoing edges, and each
of its members has few light partners in the same large right neighbourhood. -/
private lemma prepare (D : SimpleGraph V) [Fintype D.edgeSet] {A B : Set V}
    (hcut : D.IsBipartiteWith A B)
    (hdense : 2000 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) < D.edgeFinset.card) :
    ∃ (H : SimpleGraph V) (b : V) (S : Finset V), H ≤ D ∧ H.IsBipartiteWith A B ∧ b ∈ B ∧
      S ⊆ H.neighborFinset b ∧ 1000 ≤ (H.neighborFinset b).card ∧
      (∀ a ∈ S, 64 * (bad H (H.neighborFinset b) a).card ≤ (H.neighborFinset b).card) ∧
      30 * Fintype.card V < ∑ a ∈ S, H.degree a := by
  have hn : 0 < Fintype.card V := by
    by_contra! h
    have hz : Fintype.card V = 0 := by omega
    have he := card_edgeFinset_le_card_choose_two (G := D)
    simp [hz] at he hdense
    exact hdense he
  let n : ℝ := Fintype.card V
  let d : ℝ := 1000 * Real.sqrt n
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hroot : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by dsimp only [n]; exact_mod_cast (show 1 ≤ Fintype.card V from hn))
  have hd₀ : 1000 ≤ d := by dsimp [d]; linarith
  have hd : 0 < d := by linarith
  have hsq : d ^ 2 = 1000000 * n := by dsimp [d]; rw [mul_pow, Real.sq_sqrt hn'.le]; norm_num
  obtain ⟨H, hHD, hretain, hmin⟩ := prune D hd.le
  have hHcut : H.IsBipartiteWith A B := ⟨hcut.disjoint, by intro v w h; exact hcut.mem_of_adj (hHD h)⟩
  have he : d * n < H.edgeFinset.card := by
    change 2000 * n * Real.sqrt n < _ at hdense
    change _ - d * n ≤ _ at hretain
    dsimp only [d] at hretain ⊢
    linarith only [hdense, hretain]
  have hm : 12800 * n ^ 2 < d * H.edgeFinset.card := calc
    _ < 1000000 * n ^ 2 := by nlinarith only [sq_pos_of_pos hn']
    _ = d ^ 2 * n := by rw [hsq]; ring
    _ = d * (d * n) := by ring
    _ < _ := mul_lt_mul_of_pos_left he hd
  obtain ⟨b, hb, hgood⟩ := good_neighborhood H hHcut hmin hm
  let X := H.neighborFinset b
  let S := typical H X
  have hX : X.card = H.degree b := H.card_neighborFinset_eq_degree b
  have hsupp : b ∈ H.support := by
    by_contra h
    simp [(H.degree_eq_zero_iff_notMem_support b).mpr h] at hgood
  have hbig : d ≤ (X.card : ℝ) := by rw [hX]; exact hmin b hsupp
  have hhalf : (X.card : ℝ) ≤ 2 * (S.card : ℝ) := by
    exact_mod_cast typical_large H X (by rwa [hX])
  have hSX : S ⊆ X := filter_subset ..
  refine ⟨H, b, S, hHD, hHcut, hb, hSX, ?_, fun a ha ↦ (mem_filter.mp ha).2, ?_⟩
  · exact_mod_cast hd₀.trans hbig
  · have hcnt : (S.card : ℝ) * d ≤ ∑ a ∈ S, (H.degree a : ℝ) := calc
      _ = ∑ _ ∈ S, d := by simp
      _ ≤ _ := sum_le_sum fun a ha ↦ hmin a ((H.mem_neighborFinset b a).mp (hSX ha)).mem_support_right
    have hw : 30 * n < ∑ a ∈ S, (H.degree a : ℝ) := by
      have hmult := mul_le_mul_of_nonneg_right (hbig.trans hhalf) hd.le
      nlinarith only [hmult, hsq, hn', hcnt]
    dsimp only [n] at hw
    exact_mod_cast hw

/- ## Finite choices and the three stages of the drawing -/

omit [Fintype V] in
/-- Distinct representatives are available when each list has room for every label. -/
private lemma choose_labels {I : Type*} [Fintype I] (t : I → Finset V)
    (ht : ∀ i, Fintype.card I ≤ (t i).card) : ∃ f : I ↪ V, ∀ i, f i ∈ t i := by
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · exact (s.card_le_univ.trans (ht i)).trans (card_le_card (subset_biUnion_of_mem t hi)))
  exact ⟨⟨f, hf⟩, hmem⟩

/-- More than `30*n` incidences give at least nine possible contact centres
with 22 leaves apiece. Reserve `b₀`; choose eight distinct centres, and then
choose disjoint leaves for their prescribed stars, even when the lists overlap. -/
private lemma contact_stars (H : SimpleGraph V) {A B : Set V} (hcut : H.IsBipartiteWith A B)
    (b₀ : V) (S : Finset V) (hA : ∀ a ∈ S, a ∈ A)
    (hs : 30 * Fintype.card V < ∑ a ∈ S, H.degree a) :
    ∃ (y : Line ↪ V) (a : Flag ↪ V), (∀ j, y j ∈ B) ∧ ∀ f, a f ∈ S ∧ H.Adj (a f) (y f.val.2) := by
  let L (b : V) := S.bipartiteBelow H.Adj b
  have above (a : V) : univ.bipartiteAbove H.Adj a = H.neighborFinset a := by ext b; simp
  have hsum : ∑ b : V, (L b).card = ∑ a ∈ S, H.degree a := by
    simpa only [L, above, card_neighborFinset_eq_degree] using
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := univ) H.Adj).symm
  let R := univ.filter (fun b ↦ 22 ≤ (L b).card)
  have rich : 9 ≤ R.card := by
    by_contra! hn
    have hr : ∑ b ∈ R, (L b).card ≤ 8 * Fintype.card V := calc
      _ ≤ R.card * Fintype.card V := R.sum_le_card_nsmul _ _ fun b _ ↦ card_le_univ (L b)
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have hc : ∑ b ∈ Rᶜ, (L b).card ≤ Fintype.card V * 22 := calc
      _ ≤ Rᶜ.card * 22 := Rᶜ.sum_le_card_nsmul _ _ fun b hb ↦ by
        have hn := mem_compl.mp hb
        simp only [R, mem_filter, mem_univ, true_and, not_le] at hn
        exact hn.le
      _ ≤ _ := Nat.mul_le_mul_right 22 (card_le_univ _)
    have hu := Nat.add_le_add hr hc
    rw [sum_add_sum_compl, hsum] at hu
    omega
  have rooms : Fintype.card Line ≤ (R.erase b₀).card := by
    rw [show Fintype.card Line = 8 by decide]
    by_cases hb : b₀ ∈ R
    · have := card_erase_add_one hb; omega
    · simpa [erase_eq_of_notMem hb] using (show 8 ≤ R.card by omega)
  obtain ⟨y, hy⟩ := choose_labels (fun _ : Line ↦ R.erase b₀) (fun _ ↦ rooms)
  have hL (j : Line) : 22 ≤ (L (y j)).card := (mem_filter.mp (mem_of_mem_erase (hy j))).2
  obtain ⟨a, ha⟩ := choose_labels (fun f : Flag ↦ L (y f.val.2)) (fun f ↦ card_flag ▸ hL f.val.2)
  refine ⟨y, a, ?_, fun f ↦ mem_filter.mp (ha f)⟩
  intro j
  obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 22) (hL j))
  obtain ⟨hxS, hxj⟩ := mem_filter.mp hx
  exact hcut.mem_of_mem_adj (hA x hxS) hxj

/-- Select all seven heads in the complement of the light lists of *all* 22
private leaves. Also exclude the leaves themselves; diagonal codegrees are irrelevant. -/
private lemma heads (H : SimpleGraph V) (X : Finset V) (hX : 1000 ≤ X.card) (a : Flag ↪ V)
    (htyp : ∀ f, 64 * (bad H X (a f)).card ≤ X.card) :
    ∃ p : Point ↪ V, (∀ i, p i ∈ X) ∧
      ∀ i f, p i ≠ a f ∧ 100 ≤ (common H (a f) (p i)).card := by
  let U := univ.biUnion (fun f : Flag ↦ bad H X (a f))
  let R := univ.image a
  let Z := X \ (U ∪ R)
  have hU : 64 * U.card ≤ 22 * X.card := calc
    _ ≤ 64 * ∑ f : Flag, (bad H X (a f)).card := Nat.mul_le_mul_left 64 card_biUnion_le
    _ = ∑ f : Flag, 64 * (bad H X (a f)).card := mul_sum ..
    _ ≤ ∑ _ : Flag, X.card := sum_le_sum fun f _ ↦ htyp f
    _ = _ := by simp [card_flag]
  have hR : R.card ≤ 22 := by simpa only [card_univ, card_flag] using (card_image_le (s := univ) (f := a))
  have hz : X.card ≤ Z.card + (U.card + R.card) := calc
    _ ≤ Z.card + (U ∪ R).card := card_le_card_sdiff_add_card
    _ ≤ _ := Nat.add_le_add_left (card_union_le ..) _
  have hroom : Fintype.card Point ≤ Z.card := by rw [show Fintype.card Point = 7 by decide]; omega
  obtain ⟨p, hp⟩ := choose_labels (fun _ : Point ↦ Z) (fun _ ↦ hroom)
  refine ⟨p, fun i ↦ (mem_sdiff.mp (hp i)).1, ?_⟩
  intro i f
  obtain ⟨hiX, hnot⟩ := mem_sdiff.mp (hp i)
  constructor
  · intro he
    exact hnot (mem_union_right _ (he ▸ mem_image_of_mem a (mem_univ f)))
  · by_contra! hl
    exact hnot (mem_union_left _ (mem_biUnion.mpr ⟨f, mem_univ f, mem_filter.mpr ⟨hiX, hl⟩⟩))

/-- Assign both witnesses of every flag, reserving the existing contact labels. -/
private lemma witnesses (H : SimpleGraph V) (p : Point ↪ V) (a : Flag ↪ V) (y : Line ↪ V)
    (hheavy : ∀ f : Flag, 100 ≤ (common H (a f) (p f.val.1)).card) :
    ∃ w : (Flag × Bool) ↪ V, (∀ j z, y j ≠ w z) ∧
      ∀ z, H.Adj (p z.1.val.1) (w z) ∧ H.Adj (a z.1) (w z) := by
  let R := univ.image y
  have hR : R.card ≤ 8 := by
    simpa only [card_univ, show Fintype.card Line = 8 by decide] using (card_image_le (s := univ) (f := y))
  let L (z : Flag × Bool) := common H (a z.1) (p z.1.val.1) \ R
  obtain ⟨w, hw⟩ := choose_labels L (by
    intro z
    have hu : (common H (a z.1) (p z.1.val.1)).card ≤ (L z).card + R.card := card_le_card_sdiff_add_card
    have := hheavy z.1
    rw [Fintype.card_prod, card_flag, Fintype.card_bool]
    omega)
  refine ⟨w, ?_, ?_⟩
  · intro j z he
    exact (mem_sdiff.mp (hw z)).2 (he ▸ mem_image_of_mem y (mem_univ j))
  · intro z
    obtain ⟨hza, hzp⟩ := mem_inter.mp (mem_sdiff.mp (hw z)).1
    exact ⟨(H.mem_neighborFinset _ _).mp hzp, (H.mem_neighborFinset _ _).mp hza⟩

/-- **Oriented bare embedding at a concrete absolute coefficient.** The parts
need not cover the vertices, only the edges; `D` need not be regular or have
positive minimum degree. The guest here is the canonical `FanGuest.bare`. -/
theorem oriented_bare_copy (D : SimpleGraph V) [Fintype D.edgeSet] {A B : Set V}
    (hcut : D.IsBipartiteWith A B)
    (hdense : 2000 * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) < D.edgeFinset.card) :
    ∃ c : bare.Copy D, (∀ p : BP, c (.inl p) ∈ A) ∧ ∀ l : BL, c (.inr l) ∈ B := by
  obtain ⟨H, b, S, hHD, hHcut, hb, hSX, hbig, htyp, hstars⟩ := prepare D hcut hdense
  let X := H.neighborFinset b
  have hXA (x : V) (hx : x ∈ X) : x ∈ A := hHcut.symm.mem_of_mem_adj hb ((H.mem_neighborFinset b x).mp hx)
  obtain ⟨y, a, hyB, ha⟩ := contact_stars H hHcut b S (fun x hx ↦ hXA x (hSX hx)) hstars
  obtain ⟨p, hpX, hp⟩ := heads H X hbig a (fun f ↦ htyp _ (ha f).1)
  obtain ⟨w, hwfresh, hw⟩ := witnesses H p a y (fun f ↦ (hp f.val.1 f).2)
  let pts : BP → V := Sum.elim p a
  let lns : BL → V := Sum.elim y w
  have hpts (q : BP) : pts q ∈ A := by
    rcases q with i | f
    · exact hXA _ (hpX i)
    · exact hXA _ (hSX (ha f).1)
  have hlns (l : BL) : lns l ∈ B := by
    rcases l with j | z
    · exact hyB j
    · exact hHcut.mem_of_mem_adj (hXA _ (hpX z.1.val.1)) (hw z).1
  have pi : Injective pts := p.injective.sumElim a.injective (fun i f ↦ (hp i f).1)
  have li : Injective lns := y.injective.sumElim w.injective hwfresh
  have hi : Injective (Sum.elim pts lns) := pi.sumElim li (by
    intro q l he
    exact Set.disjoint_left.mp hcut.disjoint (hpts q) (he ▸ hlns l))
  have inc : ∀ q l, bareInc q l → H.Adj (pts q) (lns l) := by
    rintro (i | f) (j | ⟨g,t⟩) h
    · exact h.elim
    · change i = g.val.1 at h
      subst i
      exact (hw (g,t)).1
    · change f.val.2 = j at h
      subst j
      exact (ha f).2
    · change f = g at h
      subst g
      exact (hw (f,t)).2
  let c : bare.Copy D := {
    toHom := ⟨Sum.elim pts lns, by
      rintro (q | l) (q' | l') edge
      · exact edge.elim
      · exact hHD (inc q l' edge)
      · exact hHD (inc q' l edge).symm
      · exact edge.elim⟩
    injective' := hi }
  exact ⟨c, hpts, hlns⟩

/-- The constant is independent of the host, the choice of cut, and all fan
and book parameters. Swapping the cut swaps the required orientation. -/
theorem exists_oriented_bare_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} [Fintype V] (D : SimpleGraph V) [Fintype D.edgeSet]
      {A B : Set V}, D.IsBipartiteWith A B →
      C * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) < D.edgeFinset.card →
      ∃ c : bare.Copy D, (∀ p : BP, c (.inl p) ∈ A) ∧ ∀ l : BL, c (.inr l) ∈ B := by
  refine ⟨2000, by norm_num, ?_⟩
  intro V _ D _ A B hcut hdense
  exact oriented_bare_copy D hcut hdense

end Erdos713.FanBare
