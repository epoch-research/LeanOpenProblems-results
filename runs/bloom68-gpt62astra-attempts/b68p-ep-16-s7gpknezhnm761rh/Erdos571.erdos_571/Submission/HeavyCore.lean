import Submission.Scaffold

/-!
# Common rich endpoints of heavy paths

`dense_relation_core` extracts a rectangle from a dense finite relation. It first
keeps columns of large degree, then chooses distinct rows, retaining a fixed
fraction of the surviving columns at every step.

`heavy_core` applies this argument to rich endpoint pairs of paths with a
common vertex at position one. In particular, neither the common-column
size bound nor the minimum-degree threshold depends on the richness test `B`.
-/

namespace E571

section DenseRelation

/-- If every column has degree at least `d / q`, some row sees at least a
`1 / (q * k)` fraction of the columns. All bounds use cross multiplication. -/
private theorem pick_dense_row {α β : Type*} (rows : Finset α) (cols : Finset β)
    (r : α → β → Prop) [DecidableRel r] {k q d : ℕ} (hd : 0 < d) (hr : rows.card ≤ k * d)
    (hc : cols.Nonempty) (hdeg : ∀ y ∈ cols, d ≤ q * (rows.filter fun x => r x y).card) :
    ∃ x ∈ rows, cols.card ≤ (q * k) * (cols.filter (r x)).card := by
  obtain ⟨y, hy⟩ := hc
  have hr' : rows.Nonempty := Finset.card_pos.mp
    ((Nat.pos_of_mul_pos_left (hd.trans_le (hdeg y hy))).trans_le (Finset.card_filter_le ..))
  obtain ⟨x, hx, hmax⟩ := rows.exists_max_image (fun a => (cols.filter (r a)).card) hr'
  refine ⟨x, hx, Nat.le_of_mul_le_mul_left ?_ hd⟩
  calc
    d * cols.card = ∑ _y ∈ cols, d := by simp [Nat.mul_comm]
    _ ≤ ∑ y ∈ cols, q * (rows.filter fun a => r a y).card := Finset.sum_le_sum hdeg
    _ = q * ∑ a ∈ rows, (cols.filter (r a)).card := by
      rw [← Finset.mul_sum]
      exact congrArg (q * ·) (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
    _ ≤ q * (rows.card * (cols.filter (r x)).card) :=
      Nat.mul_le_mul_left _ (rows.sum_le_card_nsmul _ _ hmax)
    _ ≤ q * ((k * d) * (cols.filter (r x)).card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)
    _ = d * ((q * k) * (cols.filter (r x)).card) := by ac_rfl

/-- Thin a set of high-degree columns `M` times. Even after removing the
previously chosen rows, every surviving column has degree at least `d / (2*q)`. -/
private theorem thin_dense_columns {α β : Type*} (rows : Finset α) (cols : Finset β)
    (r : α → β → Prop) [DecidableRel r] {k q d : ℕ} (hd : 0 < d) (hr : rows.card ≤ k * d)
    (hc : cols.Nonempty) (hdeg : ∀ y ∈ cols, d ≤ q * (rows.filter fun x => r x y).card)
    (M : ℕ) (hM : 2 * q * M ≤ d) :
    ∃ S ⊆ rows, ∃ U ⊆ cols, S.card = M ∧ cols.card ≤ (2 * q * k) ^ M * U.card ∧
      ∀ x ∈ S, ∀ y ∈ U, r x y := by
  classical
  induction M with
  | zero => exact ⟨∅, Finset.empty_subset _, cols, Finset.Subset.rfl, rfl, by simp, by simp⟩
  | succ m ih =>
    have hm : 2 * q * m ≤ d := (Nat.mul_le_mul_left _ (Nat.le_succ m)).trans hM
    obtain ⟨S, hS, U, hU, hcard, hsize, hrect⟩ := ih hm
    have hUn : U.Nonempty := Finset.card_pos.mp
      (Nat.pos_of_mul_pos_left ((Finset.card_pos.mpr hc).trans_le hsize))
    have hfresh (y : β) (hy : y ∈ U) :
        d ≤ (2 * q) * ((rows \ S).filter fun x => r x y).card := by
      have heq : (rows.filter fun x => r x y) \ S = (rows \ S).filter fun x => r x y := by
        ext x
        simp [and_assoc, and_comm]
      have hcut := Finset.card_le_card_sdiff_add_card (s := rows.filter fun x => r x y) (t := S)
      rw [heq] at hcut
      have h := (hdeg y (hU hy)).trans (Nat.mul_le_mul_left q hcut)
      rw [Nat.mul_add, hcard] at h
      rw [Nat.mul_assoc] at hm ⊢
      omega
    obtain ⟨x, hx, hkeep⟩ := pick_dense_row (rows \ S) U r hd
      ((Finset.card_le_card Finset.sdiff_subset).trans hr) hUn hfresh
    obtain ⟨hxrow, hxS⟩ := Finset.mem_sdiff.mp hx
    refine ⟨insert x S, Finset.insert_subset hxrow hS, U.filter (r x),
      (Finset.filter_subset _ _).trans hU, by simp [hxS, hcard], ?_, ?_⟩
    · calc
        cols.card ≤ (2 * q * k) ^ m * U.card := hsize
        _ ≤ (2 * q * k) ^ m * ((2 * q * k) * (U.filter (r x)).card) := Nat.mul_le_mul_left _ hkeep
        _ = _ := by rw [pow_succ]; ac_rfl
    · intro a ha y hy
      obtain rfl | ha := Finset.mem_insert.mp ha
      · exact (Finset.mem_filter.mp hy).2
      · exact hrect a ha y (Finset.mem_filter.mp hy).1

/-- Finite dense-relation extraction. There are at most `k * d` rows and `b * t`
columns, and the number of incidences, times `c`, is at least `d * t`. For
large enough `d` one can take `M` distinct rows with at least `t / J` common
columns. The constants are uniform in both scales and in the relation. -/
theorem dense_relation_core (k b c M : ℕ) (hb : 0 < b) :
    ∃ J d₀ : ℕ, 0 < d₀ ∧ ∀ {α β : Type*} (rows : Finset α) (cols : Finset β)
      (r : α → β → Prop) [DecidableRel r] {d t : ℕ}, d₀ ≤ d → 0 < t → rows.card ≤ k * d → cols.card ≤ b * t →
      d * t ≤ c * ∑ y ∈ cols, (rows.filter fun x => r x y).card →
      ∃ S ⊆ rows, ∃ U ⊆ cols, S.card = M ∧ t ≤ J * U.card ∧ ∀ x ∈ S, ∀ y ∈ U, r x y := by
  classical
  let q := 2 * c * b
  refine ⟨(2 * c * k) * (2 * q * k) ^ M, 2 * q * M + 1, Nat.zero_lt_succ _, ?_⟩
  intro α β rows cols r _ d t hd ht hr hc hmany
  let deg (y : β) := (rows.filter fun x => r x y).card
  let good := cols.filter fun y => d ≤ q * deg y
  let bad := cols \ good
  have hbad : 2 * c * (∑ y ∈ bad, deg y) ≤ d * t := by
    apply Nat.le_of_mul_le_mul_left (c := b) _ hb
    calc
      b * (2 * c * ∑ y ∈ bad, deg y) = ∑ y ∈ bad, q * deg y := by
        rw [← Finset.mul_sum]; dsimp [q]; ac_rfl
      _ ≤ ∑ _y ∈ bad, d := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨hyc, hyn⟩ := Finset.mem_sdiff.mp hy
        exact le_of_not_ge (fun h => hyn (Finset.mem_filter.mpr ⟨hyc, h⟩))
      _ = bad.card * d := by simp
      _ ≤ (b * t) * d := Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.sdiff_subset).trans hc)
      _ = b * (d * t) := by ac_rfl
  have hsum : (∑ y ∈ bad, deg y) + (∑ y ∈ good, deg y) = ∑ y ∈ cols, deg y :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  have hmass : d * t ≤ 2 * c * (∑ y ∈ good, deg y) := by
    change d * t ≤ c * ∑ y ∈ cols, deg y at hmany
    rw [← hsum, Nat.mul_add] at hmany
    rw [Nat.mul_assoc] at hbad ⊢
    omega
  have hd' : 0 < d := by omega
  have hgood : t ≤ (2 * c * k) * good.card := by
    apply Nat.le_of_mul_le_mul_left _ hd'
    calc
      d * t ≤ 2 * c * (∑ y ∈ good, deg y) := hmass
      _ ≤ 2 * c * (good.card * (k * d)) := Nat.mul_le_mul_left _
        (good.sum_le_card_nsmul _ _ fun _ _ => (Finset.card_filter_le ..).trans hr)
      _ = d * ((2 * c * k) * good.card) := by ac_rfl
  obtain ⟨S, hS, U, hU, hcard, hsize, hrect⟩ := thin_dense_columns rows good r hd' hr
    (Finset.card_pos.mp (Nat.pos_of_mul_pos_left (ht.trans_le hgood)))
    (fun _ hy => (Finset.mem_filter.mp hy).2) M (by omega : 2 * q * M ≤ d)
  refine ⟨S, hS, U, hU.trans (Finset.filter_subset _ _), hcard, ?_, hrect⟩
  simpa only [Nat.mul_assoc] using hgood.trans (Nat.mul_le_mul_left _ hsize)

end DenseRelation

section HeavyPaths

open E571.Seq

variable {X : Type} {K l A L d B : ℕ}

/-- A prefix of length one costs no multiplicity when both ends are fixed. -/
private theorem card_fiber_one_le (T : Finset (Seq X 1)) (x v : X) :
    (fiber T x v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, hpx, hpv⟩ := mem_fiber.mp hp
  obtain ⟨_, hqx, hqv⟩ := mem_fiber.mp hq
  funext j
  fin_cases j
  · exact hpx.trans hqx.symm
  · exact hpv.trans hqv.symm

open scoped Classical in
private theorem card_fiber_at_one_le {T : Finset (Seq X l)} (hl : 2 ≤ l)
    (hthin : ThinCuts T (l - 1) A) (x y v : X) :
    ((fiber T x y).filter fun p => p ⟨1, by omega⟩ = v).card ≤ A := by
  let i : Fin (l + 1) := ⟨1, by omega⟩
  refine (card_filter_fiber_apply_le_mul T i x y v).trans ?_
  calc
    _ ≤ 1 * A := Nat.mul_le_mul (card_fiber_one_le _ _ _)
      (hthin 1 (l - 1) (by omega) (by omega) le_rfl v y)
    _ = A := Nat.one_mul _

open scoped Classical in
/-- Fix position one of many heavy paths. The columns are the possible ends of
rooted `(l-1)`-paths, and each incidence arises from at most `A` paths. -/
private theorem heavy_rich_columns [Fintype X] {G : SimpleGraph X} {T : Finset (Seq X l)}
    (hl : 2 ≤ l) (hD : ∀ x, G.degree x ≤ K * d) (hT : T ⊆ paths G l)
    (hthin : ThinCuts T (l - 1) A) (hmany : Fintype.card X * d ^ l < (heavy T B).card * L) :
    ∃ (v : X) (cols : Finset X), cols.card ≤ K ^ (l - 1) * d ^ (l - 1) ∧
      d * d ^ (l - 1) ≤ (A * L) * ∑ y ∈ cols,
        ((G.neighborFinset v).filter fun x => B < (fiber T x y).card).card := by
  let i : Fin (l + 1) := ⟨1, by omega⟩
  obtain ⟨v, _, hv⟩ := Finset.exists_lt_sum_fiber_of_maps_to_of_nsmul_lt_sum
    (s := heavy T B) (t := Finset.univ) (f := fun p => p i) (w := fun _ => L) (b := d ^ l)
    (fun _ _ => Finset.mem_univ _) (by simpa using hmany)
  let F := (heavy T B).filter fun p => p i = v
  have hF : d ^ l < F.card * L := by simpa [F] using hv
  have hmem {p : Seq X l} (hp : p ∈ F) :
      p ∈ T ∧ p i = v ∧ B < (fiber T (first p) (last p)).card := by
    obtain ⟨hh, hpv⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpT, hrich⟩ := Finset.mem_filter.mp hh
    exact ⟨hpT, hpv, hrich⟩
  let rooted := (paths G (l - 1)).filter fun q => first q = v
  let cols := rooted.image last
  have hcols : cols.card ≤ K ^ (l - 1) * d ^ (l - 1) := calc
    cols.card ≤ rooted.card := Finset.card_image_le
    _ ≤ (K * d) ^ (l - 1) := card_filter_apply_le hD (S := paths G (l - 1)) Finset.Subset.rfl 0 v
    _ = _ := mul_pow ..
  have hlast (p : Seq X l) (hp : p ∈ F) : last p ∈ cols := by
    obtain ⟨hpT, hpv, _⟩ := hmem hp
    have hs : (splitAt p i).2 ∈ rooted := Finset.mem_filter.mpr
      ⟨mem_paths.mpr (path_slice (mem_paths.mp (hT hpT)) 1 (l - 1) (by omega)),
       (first_splitAt_snd p i).trans hpv⟩
    rw [← last_splitAt_snd p i]
    exact Finset.mem_image_of_mem _ hs
  let rows := G.neighborFinset v
  have hfirst (p : Seq X l) (hp : p ∈ F) : first p ∈ rows := by
    obtain ⟨hpT, hpv, _⟩ := hmem hp
    change first p ∈ G.neighborFinset v
    rw [G.mem_neighborFinset, ← hpv]
    exact ((mem_paths.mp (hT hpT)).2 ⟨0, by omega⟩).symm
  let r (x y : X) := B < (fiber T x y).card
  have hcol (y : X) : (F.filter fun p => last p = y).card ≤
      A * (rows.filter fun x => r x y).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := first)
    · intro p hp
      obtain ⟨hpF, hpy⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hfirst p hpF, hpy ▸ (hmem hpF).2.2⟩
    · intro x _
      apply (Finset.card_le_card ?_).trans (card_fiber_at_one_le hl hthin x y v)
      intro p hp
      obtain ⟨hpy, hpx⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpF, hpy⟩ := Finset.mem_filter.mp hpy
      obtain ⟨hpT, hpv, _⟩ := hmem hpF
      exact Finset.mem_filter.mpr ⟨mem_fiber.mpr ⟨hpT, hpx, hpy⟩, hpv⟩
  have hcount : F.card ≤ A * ∑ y ∈ cols, (rows.filter fun x => r x y).card := calc
    F.card = ∑ y ∈ cols, (F.filter fun p => last p = y).card :=
      Finset.card_eq_sum_card_fiberwise (f := last) hlast
    _ ≤ ∑ y ∈ cols, A * (rows.filter fun x => r x y).card := Finset.sum_le_sum fun y _ => hcol y
    _ = _ := (Finset.mul_sum ..).symm
  refine ⟨v, cols, hcols, ?_⟩
  calc
    d * d ^ (l - 1) = d ^ l := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ l)]
    _ ≤ F.card * L := hF.le
    _ ≤ (A * ∑ y ∈ cols, (rows.filter fun x => r x y).card) * L := Nat.mul_le_mul_right _ hcount
    _ = _ := by dsimp [rows, r]; ac_rfl

end HeavyPaths

/-- Many heavy paths with thin proper cuts yield `M` neighbors of a common hub,
all rich to a common set of order `d^(l-1)`. Both constants are chosen before
`B`, the host graph, and the path family. -/
theorem heavy_core (K l A L M : ℕ) (hl : 2 ≤ l) (hK : 1 ≤ K) :
    ∃ J d₀ : ℕ, ∀ (X : Type) [Fintype X] (G : SimpleGraph X) (d B : ℕ) (T : Finset (Seq X l)),
      Degrees G d (K * d) → d₀ ≤ d → T ⊆ Seq.paths G l → Seq.ThinCuts T (l - 1) A →
      Fintype.card X * d ^ l < (Seq.heavy T B).card * L →
      ∃ (v : X) (S Y : Finset X), S.card = M ∧ (∀ x ∈ S, G.Adj v x) ∧
        d ^ (l - 1) ≤ J * Y.card ∧ ∀ x ∈ S, ∀ y ∈ Y, B < (Seq.fiber T x y).card := by
  classical
  obtain ⟨J, d₀, hd₀, hrect⟩ := dense_relation_core K (K ^ (l - 1)) (A * L) M (Nat.pow_pos hK)
  refine ⟨J, d₀, ?_⟩
  intro X _ G d B T hdeg hd hT hthin hmany
  obtain ⟨v, cols, hc, hmass⟩ := heavy_rich_columns hl (fun x => (hdeg x).2) hT hthin hmany
  obtain ⟨S, hS, Y, _, hcard, hsize, hrich⟩ := hrect (G.neighborFinset v) cols
    (fun x y => B < (Seq.fiber T x y).card) hd (Nat.pow_pos (hd₀.trans_le hd))
    ((G.card_neighborFinset_eq_degree v).le.trans (hdeg v).2) hc hmass
  exact ⟨v, S, Y, hcard, fun x hx => (G.mem_neighborFinset v x).mp (hS hx), hsize, hrich⟩

end E571
