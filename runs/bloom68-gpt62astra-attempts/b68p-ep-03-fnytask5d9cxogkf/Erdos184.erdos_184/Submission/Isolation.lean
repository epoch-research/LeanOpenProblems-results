import Submission.BandGoals

/-! Composition of the band certificates, keeping both primary and reserved edges exact. -/
namespace EG.Bands
open Finset
universe u

variable {V : Type u} [DecidableEq V] {E : Ed V}

private theorem mem_pool {S : Finset V} {g : V → Finset V} {e : Sym2 V} :
    e ∈ Port.fanPool S g ↔ ∃ v ∈ S, ∃ w ∈ g v, s(v,w) = e := by
  simp only [Port.fanPool, mem_biUnion, mem_image]

private theorem pool_mono {S T : Finset V} {g h : V → Finset V}
    (hST : S ⊆ T) (hgh : ∀ v, g v ⊆ h v) : Port.fanPool S g ⊆ Port.fanPool T h := by
  intro e he
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_pool.mp he
  exact mem_pool.mpr ⟨v, hST hv, w, hgh v hw, rfl⟩

/-- For two subfamilies of a single fan assignment, it suffices to check common
heads at a common tail: a second representation cannot reverse the edge. -/
private theorem pools_disjoint {S T : Finset V} {g h r : V → Finset V}
    (fans : Fans E r) (hg : ∀ v, g v ⊆ r v) (hh : ∀ v, h v ⊆ r v)
    (sep : ∀ v ∈ S, v ∈ T → Disjoint (g v) (h v)) :
    Disjoint (Port.fanPool S g) (Port.fanPool T h) := by
  apply disjoint_left.mpr
  intro e he he'
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_pool.mp he
  obtain ⟨x, hx, y, hy, eq⟩ := mem_pool.mp he'
  rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact disjoint_left.mp (sep _ hv hx) hw hy
  · exact fans.2 _ _ (hg _ hw) (hh _ hy)

private theorem disjoint_unions {α : Type*} [DecidableEq α] {a b c d : Finset α}
    (hac : Disjoint a c) (had : Disjoint a d) (hbc : Disjoint b c) (hbd : Disjoint b d) :
    Disjoint (a ∪ b) (c ∪ d) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hac, had⟩, disjoint_union_right.mpr ⟨hbc, hbd⟩⟩

variable [Fintype V] {m : ℕ}

private abbrev primary (b : Setup E m) (i : Fin m) : Ed V := b.comp i ∪ arcEdges (b.far i)
private abbrev reserved (b : Setup E m) : Ed V := Port.fanPool univ (fun v => b.c v ∪ b.f v)
private abbrev compactWeight (b : Setup E m) (i : Fin m) : ℕ := (b.A i).card + D i ^ 4 * (b.H i).card
private abbrev farWeight (b : Setup E m) (i : Fin m) : ℕ := (b.W i).card + K i ^ 8 * (farH b.H i).card

private theorem reserved_sub (b : Setup E m) : reserved b ⊆ E := by
  intro e he
  obtain ⟨v, _, w, hw, rfl⟩ := mem_pool.mp he
  exact b.fans.1 v w hw

private theorem compact_pool_sub (b : Setup E m) (i : Fin m) : Port.fanPool (b.W i) b.c ⊆ reserved b :=
  pool_mono (subset_univ _) (fun _ => subset_union_left)

private theorem far_pool_sub (b : Setup E m) : Port.fanPool univ b.f ⊆ reserved b :=
  pool_mono Subset.rfl (fun _ => subset_union_right)

private theorem primary_off (b : Setup E m) (i : Fin m) : Disjoint (primary b i) (reserved b) :=
  sdiff_disjoint.mono_left (b.primarySub i)

/-- Run the compact call with just its own tails and the compact dictionary. -/
private theorem compact_call {C : ℕ} (hc : CompactPay.{u} C) (b : Setup E m) (hs : Simple E) (i : Fin m) :
    ∃ (P : Finset V) (F U : Ed V), F ⊆ b.comp i ∧ On F P ∧ P.card * t i ≤ 2 * (b.A i).card ∧
      U ⊆ Port.fanPool (b.W i) b.c ∧ Pay ((b.comp i \ F) ∪ U) (C * compactWeight b i) := by
  apply hc (b.A i) (b.W i) (b.H i) (b.comp i) i b.c
  · intro v hv
    exact hs v (mem_sdiff.mp (b.primarySub i (mem_union_left _ hv))).1
  · exact b.compactOn i
  · exact b.own i
  · exact b.compactHits i
  · exact b.compactSize i
  · exact (primary_off b i).mono subset_union_left (compact_pool_sub b i)
  · intro v hv
    exact ⟨subset_union_left.trans (b.ports i v hv).1, (b.ports i v hv).2.1.ge⟩

/-- Compact calls have distinct tails. Compact versus far calls may share a tail,
but have disjoint lists there. Far versus far separation comes from `FarPay`. -/
private theorem used_separation (b : Setup E m) {U R : Fin m → Ed V}
    (hu : ∀ i, U i ⊆ Port.fanPool (b.W i) b.c) (hr : ∀ i, R i ⊆ Port.fanPool univ b.f)
    (hrr : Pairwise fun i j => Disjoint (R i) (R j)) :
    (∀ i j, Disjoint (U i) (R j)) ∧ Pairwise (fun i j => Disjoint (U i ∪ R i) (U j ∪ R j)) := by
  have cross (i j : Fin m) : Disjoint (U i) (R j) := by
    apply Disjoint.mono (hu i) (hr j)
    exact pools_disjoint b.fans (fun _ => subset_union_left) (fun _ => subset_union_right)
      (fun v _ _ => b.split v)
  refine ⟨cross, ?_⟩
  intro i j hij
  apply disjoint_unions _ (cross i j) (cross j i).symm (hrr hij)
  apply Disjoint.mono (hu i) (hu j)
  exact pools_disjoint b.fans (fun _ => subset_union_left) (fun _ => subset_union_left)
    (fun _ hi hj => (disjoint_left.mp (b.disjW hij) hi hj).elim)

private theorem small_support (b : Setup E m) {P : Fin m → Finset V}
    (hP : ∀ i, (P i).card * t i ≤ 2 * (b.A i).card) :
    2 * (univ.biUnion P).card ≤ Fintype.card V := by
  have ht (i : Fin m) : 1024 ≤ t i := Nat.le_self_pow (Nat.two_pow_pos (i : ℕ)).ne' _
  have h := sum_le_sum (s := univ) fun i _ => (Nat.mul_le_mul_left _ (ht i)).trans (hP i)
  rw [← sum_mul, ← mul_sum] at h
  have hA := b.orderSum
  have hU : (univ.biUnion P).card ≤ ∑ i, (P i).card := card_biUnion_le
  omega

/-- In a disjoint primary family an edge kept by one call cannot have been frozen by another. -/
private theorem biUnion_band_diff {ι α : Type*} [Fintype ι] [DecidableEq α] {A F : ι → Finset α}
    (sep : Pairwise fun i j => Disjoint (A i) (A j)) (hF : ∀ i, F i ⊆ A i) :
    univ.biUnion (fun i => A i \ F i) = univ.biUnion A \ univ.biUnion F := by
  ext e
  constructor
  · intro he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp he
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hei
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, hi, ha⟩, ?_⟩
    intro hf
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hf
    by_cases hij : i = j
    · subst j; exact hn hj
    · exact disjoint_left.mp (sep hij) ha (hF j hj)
  · intro he
    obtain ⟨ha, hn⟩ := mem_sdiff.mp he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.mp ha
    exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hei, fun h => hn (mem_biUnion.mpr ⟨i, hi, h⟩)⟩⟩

/-- Add the two calls in each band, then sum the disjoint band ledgers. Return
only the spokes actually spent, so that cleanup can be called on their complement. -/
private theorem pay_bands (b : Setup E m) {Cc Cf Ct : ℕ} (totals : Totals.{u} Ct)
    {F U R : Fin m → Ed V} (hF : ∀ i, F i ⊆ b.comp i)
    (hu : ∀ i, U i ⊆ Port.fanPool (b.W i) b.c) (hr : ∀ i, R i ⊆ Port.fanPool univ b.f)
    (hrr : Pairwise fun i j => Disjoint (R i) (R j))
    (pc : ∀ i, Pay ((b.comp i \ F i) ∪ U i) (Cc * compactWeight b i))
    (pr : ∀ i, Pay (arcEdges (b.far i) ∪ R i) (Cf * farWeight b i)) :
    ∃ spent ⊆ reserved b, Pay ((univ.biUnion (primary b) \ univ.biUnion F) ∪ spent)
      ((max Cc Cf * Ct) * Fintype.card V) := by
  let used (i : Fin m) := U i ∪ R i
  let active (i : Fin m) := (primary b i \ F i) ∪ used i
  have hU (i) : U i ⊆ reserved b := (hu i).trans (compact_pool_sub b i)
  have hR (i) : R i ⊆ reserved b := (hr i).trans (far_pool_sub b)
  have hUsed (i) : used i ⊆ reserved b := union_subset (hU i) (hR i)
  obtain ⟨cross, sep⟩ := used_separation b hu hr hrr
  have localPay (i : Fin m) : Pay (active i) (max Cc Cf * (compactWeight b i + farWeight b i)) := by
    have paid := (pc i).add (pr i) (disjoint_unions
      ((b.splitPrimary i).mono_left sdiff_subset)
      ((primary_off b i).mono (sdiff_subset.trans subset_union_left) (hR i))
      ((primary_off b i).mono subset_union_right (hU i)).symm (cross i i))
    dsimp only [active, used, primary]
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint ((b.splitPrimary i).symm.mono_right (hF i)),
      union_union_union_comm]
    apply paid.mono
    rw [Nat.mul_add (max Cc Cf)]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left ..)) (Nat.mul_le_mul_right _ (le_max_right ..))
  have dis : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint active := by
    intro i _ j _ hij
    exact disjoint_unions ((b.primaryDisj hij).mono sdiff_subset sdiff_subset)
      ((primary_off b i).mono sdiff_subset (hUsed j)) ((primary_off b j).mono sdiff_subset (hUsed i)).symm
      (sep hij)
  have paid := Pay.biUnion dis (fun i _ => localPay i)
  dsimp only [active] at paid
  rw [biUnion_union, biUnion_band_diff (A := primary b) b.primaryDisj (fun i => (hF i).trans subset_union_left)] at paid
  refine ⟨univ.biUnion used, biUnion_subset.mpr (fun i _ => hUsed i), paid.mono ?_⟩
  rw [← mul_sum, sum_add_distrib, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (totals b)

/-- The three ledgers are exact: active primaries with spent spokes, unused
spokes alone, and the small set outside *all* primaries and reservations. -/
private theorem finish_ledger (b : Setup E m) {F spent : Ed V} {k Cl : ℕ} (cleanup : Cleanup.{u} Cl)
    (hF : F ⊆ univ.biUnion (primary b)) (hs : spent ⊆ reserved b)
    (p : Pay ((univ.biUnion (primary b) \ F) ∪ spent) k) :
    Pay (E \ F) (t 0 ^ 512 * Fintype.card V + (k + Cl * Fintype.card V)) := by
  let A := univ.biUnion (primary b)
  have hA : A ⊆ E \ reserved b := biUnion_subset.mpr fun i _ => b.primarySub i
  have dis : Disjoint A (reserved b) := sdiff_disjoint.mono_left hA
  have clean := cleanup b (reserved b \ spent) sdiff_subset
  have paid := p.add clean (disjoint_union_left.mpr ⟨dis.mono sdiff_subset sdiff_subset, disjoint_sdiff⟩)
  rw [union_assoc, union_sdiff_of_subset hs] at paid
  have inner : Pay ((A ∪ reserved b) \ F) (k + Cl * Fintype.card V) := by
    rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint (dis.symm.mono_right hF)]
    exact paid
  have outer : Pay (E \ (A ∪ reserved b)) (t 0 ^ 512 * Fintype.card V) := (Pay.singles _).mono b.otherSmall
  rw [← sdiff_union_sdiff_cancel (union_subset (hA.trans sdiff_subset) (reserved_sub b)) (hF.trans subset_union_left)]
  exact outer.add inner (sdiff_disjoint.mono_right sdiff_subset)

/-- Uniform setup and payment bounds give one exact payment outside a frozen
subgraph supported on at most half the vertices. -/
theorem exists_isolation_of_parts
    (setup : ∀ {V : Type u} [DecidableEq V] [Fintype V] (E : Ed V), Simple E → ∃ m, Nonempty (Setup E m))
    (compact : ∃ C, CompactPay.{u} C) (far : ∃ C, FarPay.{u} C)
    (cleanup : ∃ C, Cleanup.{u} C) (totals : ∃ C, Totals.{u} C) : ∃ C, Isolation.{u} C := by
  obtain ⟨Cc, hc⟩ := compact
  obtain ⟨Cf, hf⟩ := far
  obtain ⟨Cl, hl⟩ := cleanup
  obtain ⟨Ct, ht⟩ := totals
  refine ⟨t 0 ^ 512 + (max Cc Cf * Ct + Cl), ?_⟩
  intro V _ _ E hs
  classical
  obtain ⟨m, ⟨b⟩⟩ := setup E hs
  choose P F U hF hon hP hu pc using compact_call hc b hs
  obtain ⟨R, hr, hrr, pr⟩ := hf b
  obtain ⟨spent, hspent, pay⟩ := pay_bands b ht hF hu hr hrr pc pr
  have hFrozen : univ.biUnion F ⊆ univ.biUnion (primary b) :=
    biUnion_mono fun i _ => (hF i).trans subset_union_left
  refine ⟨univ.biUnion P, univ.biUnion F, ?_, ?_, small_support b hP, ?_⟩
  · exact hFrozen.trans (biUnion_subset.mpr fun i _ => (b.primarySub i).trans sdiff_subset)
  · intro v w he
    obtain ⟨i, hi, hvw⟩ := mem_biUnion.mp he
    obtain ⟨hv, hw⟩ := hon i v w hvw
    exact ⟨mem_biUnion.mpr ⟨i, hi, hv⟩, mem_biUnion.mpr ⟨i, hi, hw⟩⟩
  · rw [Nat.add_mul, Nat.add_mul]
    exact finish_ledger b hl hFrozen hspent pay

end EG.Bands
