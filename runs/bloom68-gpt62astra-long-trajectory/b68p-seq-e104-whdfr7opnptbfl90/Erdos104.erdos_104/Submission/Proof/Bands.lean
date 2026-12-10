import FormalConjecturesUtil

/-! # Cutting a sequence of rank permutations into sweep bands

`Audit104.Bands.sweep_band_partition` groups any chosen good times by rank band, time slab
and a bucket of cumulative local variation. It bounds the number of groups and the number
of **distinct labels over the whole group**, not just at one time. Ranks and movement are
natural numbers (`Nat.dist`), including in the quantitative bounds.

Instead of choosing a random shift, we use a capped tent weight at each grid point. At a
rank needed by a mark, its band's weight is `k`; at any one time its total mass is at most
`6*k^2`. One label move changes weights at only a bounded number of grid points. Thus the
sum of local variations is bounded by a constant times the actual rank movement.
-/

namespace Audit104.Bands

open Finset

variable {α : Type*} [Fintype α] {M T L k V : ℕ}

/-- The adjacent-time sum of absolute movements in *natural-number* rank. The sum is empty
if `T ≤ 1`; there is no wraparound edge. -/
def movement (π : Fin T → α ≃ Fin M) : ℕ :=
  ∑ e : Fin (T - 1), ∑ i : α,
    Nat.dist (π ⟨e.val, by have := e.isLt; omega⟩ i).val
      (π ⟨e.val + 1, by have := e.isLt; omega⟩ i).val

/-- All labels within `k` ranks of any mark at any time in `g`. -/
noncomputable def nearby (π : Fin T → α ≃ Fin M) (y : Fin T → Fin M) (k : ℕ)
    (g : Finset (Fin T)) : Finset α := by
  classical exact univ.filter fun i ↦ ∃ t ∈ g, Nat.dist (π t i).val (y t).val ≤ k

@[simp] theorem mem_nearby {π : Fin T → α ≃ Fin M} {y : Fin T → Fin M}
    {g : Finset (Fin T)} {i : α} :
    i ∈ nearby π y k g ↔ ∃ t ∈ g, Nat.dist (π t i).val (y t).val ≤ k := by
  classical simp [nearby]

/-- Nonempty groups partition the specified good marks. The `labels_le` bound is on the
union of all needed labels, without any restriction on the number of visits to a band. -/
structure IsBandPartition (π : Fin T → α ≃ Fin M) (y : Fin T → Fin M) (sl : Fin T → Fin L)
    (good : Finset (Fin T)) (k : ℕ) (G : Finset (Finset (Fin T))) : Prop where
  inside : ∀ g ∈ G, g ⊆ good
  nonempty : ∀ g ∈ G, g.Nonempty
  covers : ∀ t ∈ good, ∃! g, g ∈ G ∧ t ∈ g
  same_slab : ∀ g ∈ G, ∀ u ∈ g, ∀ v ∈ g, sl u = sl v
  mark_dist : ∀ g ∈ G, ∀ u ∈ g, ∀ v ∈ g, Nat.dist (y u).val (y v).val < k
  labels_le : ∀ g ∈ G, (nearby π y k g).card ≤ 7 * k

/-- Capped tent weight at grid point `b*k`. -/
def weight (k b r : ℕ) : ℕ := min k (3 * k - Nat.dist r (b * k))

private lemma weight_le (k b r : ℕ) : weight k b r ≤ k := min_le_left ..

/-- A needed rank has full weight for the band of its mark. -/
theorem weight_eq_of_near {r y : ℕ} (hk : 0 < k) (h : Nat.dist r y ≤ k) :
    weight k (y / k) r = k := by
  have hl := Nat.div_mul_le_self y k
  have hu := Nat.lt_div_mul_add (a := y) hk
  unfold weight Nat.dist at *
  omega

private lemma weight_lipschitz (k b r s : ℕ) :
    Nat.dist (weight k b r) (weight k b s) ≤ Nat.dist r s := by
  have h₁ := Nat.dist.triangle_inequality r s (b * k)
  have h₂ := Nat.dist.triangle_inequality s r (b * k)
  rw [Nat.dist_comm s r] at h₂
  unfold weight
  generalize Nat.dist r (b * k) = x at *
  generalize Nat.dist s (b * k) = y at *
  generalize Nat.dist r s = d at *
  unfold Nat.dist
  omega

private def gridWindow (k r : ℕ) := Icc (r / k - 3) (r / k + 3)

private lemma card_gridWindow (k r : ℕ) : (gridWindow k r).card ≤ 7 := by
  rw [gridWindow, Nat.card_Icc]; omega

private lemma mem_gridWindow {b r : ℕ} (hk : 0 < k) (h : weight k b r ≠ 0) :
    b ∈ gridWindow k r := by
  have hl := Nat.div_mul_le_self r k
  have hu := Nat.lt_div_mul_add (a := r) hk
  unfold weight Nat.dist at h
  rw [gridWindow, mem_Icc]
  constructor
  · by_contra! hn
    have hn' : b + 3 ≤ r / k := by omega
    have hh := (Nat.mul_le_mul_right k hn').trans hl
    rw [Nat.add_mul] at hh
    omega
  · by_contra! hn
    have hn' : r / k + 4 ≤ b := by omega
    have hh := Nat.mul_le_mul_right k hn'
    rw [Nat.add_mul] at hh
    omega

private lemma sum_le_support {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ)
    (hf : ∀ i ∈ s, f i ≤ d) :
    ∑ i ∈ s, f i ≤ (s.filter fun i ↦ f i ≠ 0).card * d := by
  rw [← sum_filter_ne_zero s]
  simpa using sum_le_card_nsmul (s.filter fun i ↦ f i ≠ 0) f d
    (fun i hi ↦ hf i (mem_filter.mp hi).1)

/-- Total weight variation over any set of grid points for one move of a single label. -/
theorem weight_traffic (hk : 0 < k) (bands : Finset ℕ) (r s : ℕ) :
    ∑ b ∈ bands, Nat.dist (weight k b r) (weight k b s) ≤ 14 * Nat.dist r s := by
  let f (b : ℕ) := Nat.dist (weight k b r) (weight k b s)
  have hc : (bands.filter fun b ↦ f b ≠ 0) ⊆ gridWindow k r ∪ gridWindow k s := by
    intro b hb
    by_contra! hn
    have hnr : b ∉ gridWindow k r := fun h ↦ hn (mem_union_left _ h)
    have hns : b ∉ gridWindow k s := fun h ↦ hn (mem_union_right _ h)
    have hr : weight k b r = 0 := not_ne_iff.mp (fun h ↦ hnr (mem_gridWindow hk h))
    have hs : weight k b s = 0 := not_ne_iff.mp (fun h ↦ hns (mem_gridWindow hk h))
    exact (mem_filter.mp hb).2 (by simp [f, hr, hs])
  have hcard : (bands.filter fun b ↦ f b ≠ 0).card ≤ 14 := calc
    _ ≤ _ := card_le_card hc
    _ ≤ _ := card_union_le ..
    _ ≤ 7 + 7 := Nat.add_le_add (card_gridWindow ..) (card_gridWindow ..)
  exact (sum_le_support bands f _ (fun b _ ↦ weight_lipschitz k b r s)).trans
    (Nat.mul_le_mul_right _ hcard)

/-- At one time, the weight in a band has mass at most `6*k²`, using only rank injectivity. -/
theorem weight_mass (k b : ℕ) (π : α ≃ Fin M) : ∑ i, weight k b (π i).val ≤ 6 * k ^ 2 := by
  let f (i : α) := weight k b (π i).val
  have hc : (univ.filter fun i ↦ f i ≠ 0).card ≤ (Ico (b*k-3*k) (b*k+3*k)).card := by
    apply card_le_card_of_injOn (fun i ↦ (π i).val)
    · intro i hi
      have h : f i ≠ 0 := (mem_filter.mp hi).2
      unfold f weight Nat.dist at h
      exact mem_Ico.mpr (by dsimp; omega)
    · exact (Fin.val_injective.comp π.injective).injOn
  rw [Nat.card_Ico] at hc
  have hcard : (univ.filter fun i ↦ f i ≠ 0).card ≤ 6*k := by omega
  calc
    _ ≤ _ := sum_le_support univ f k (fun i _ ↦ weight_le k b (π i).val)
    _ ≤ 6*k*k := Nat.mul_le_mul_right _ hcard
    _ = _ := by ring

/-- Extend a finite rank trajectory for convenient prefix sums. Only times `< T` are used. -/
private def rankAt (π : Fin T → α ≃ Fin M) (n : ℕ) (i : α) : ℕ :=
  if h : n < T then (π ⟨n, h⟩ i).val else 0

omit [Fintype α] in
private lemma rankAt_fin (π : Fin T → α ≃ Fin M) (t : Fin T) (i : α) :
    rankAt π t.val i = (π t i).val := by simp [rankAt, t.isLt]

private lemma movement_eq (π : Fin T → α ≃ Fin M) : movement π =
    ∑ n ∈ range (T - 1), ∑ i, Nat.dist (rankAt π n i) (rankAt π (n + 1) i) := by
  rw [movement, sum_range]
  refine sum_congr rfl fun e _ ↦ ?_
  have he := e.isLt
  have h₁ : e.val < T := by omega
  have h₂ : e.val + 1 < T := by omega
  simp only [rankAt, dif_pos h₁, dif_pos h₂]

private def edgeCost (π : Fin T → α ≃ Fin M) (k b n : ℕ) (i : α) : ℕ :=
  Nat.dist (weight k b (rankAt π n i)) (weight k b (rankAt π (n + 1) i))

private def cumulative (π : Fin T → α ≃ Fin M) (k b n : ℕ) : ℕ :=
  ∑ e ∈ range n, ∑ i, edgeCost π k b e i

private lemma cumulative_mono (π : Fin T → α ≃ Fin M) (k b : ℕ) :
    Monotone (cumulative π k b) := fun _ _ h ↦ sum_le_sum_of_subset (range_mono h)

private lemma cumulative_total (π : Fin T → α ≃ Fin M) (hk : 0 < k) (bands : Finset ℕ) :
    ∑ b ∈ bands, cumulative π k b (T - 1) ≤ 14 * movement π := by
  calc
    _ = ∑ n ∈ range (T - 1), ∑ i, ∑ b ∈ bands, edgeCost π k b n i := by
      unfold cumulative
      rw [sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ n ∈ range (T - 1), ∑ i, 14 * Nat.dist (rankAt π n i) (rankAt π (n+1) i) :=
      sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ weight_traffic hk bands _ _
    _ = _ := by rw [movement_eq]; simp_rw [Finset.mul_sum]

private lemma dist_lt_of_div_eq {x y : ℕ} (hk : 0 < k) (h : x / k = y / k) :
    Nat.dist x y < k := by
  have hx := Nat.div_mul_le_self x k
  have hx' := Nat.lt_div_mul_add (a := x) hk
  have hy := Nat.div_mul_le_self y k
  have hy' := Nat.lt_div_mul_add (a := y) hk
  rw [h] at hx hx'
  unfold Nat.dist
  omega

private lemma path_le (f : ℕ → ℕ) {u t v : ℕ} (hut : u ≤ t) (htv : t ≤ v) :
    f t ≤ f u + ∑ n ∈ Ico u v, Nat.dist (f n) (f (n+1)) := by
  have h : f t ≤ f u + ∑ n ∈ Ico u t, Nat.dist (f n) (f (n+1)) := by
    induction t, hut using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ico_succ_top hn]
      have := Nat.dist_tri_right (f n) (f (n+1))
      omega
  exact h.trans (Nat.add_le_add_left (sum_le_sum_of_subset (Ico_subset_Ico_right htv)) _)

/-- From the first to the last time in one bucket the total local variation is at most `k²`.
A transient label still costs its full weight, even if it leaves before the last time. -/
private lemma labels_of_one_bucket (π : Fin T → α ≃ Fin M) (y : Fin T → Fin M) (hk : 0 < k)
    {g : Finset (Fin T)} (hg : g.Nonempty) {b q : ℕ}
    (band : ∀ t ∈ g, (y t).val / k = b)
    (bucket : ∀ t ∈ g, cumulative π k b t.val / k ^ 2 = q) :
    (nearby π y k g).card ≤ 7 * k := by
  classical
  let u := g.min' hg
  let v := g.max' hg
  have hu : u ∈ g := g.min'_mem hg
  have hv : v ∈ g := g.max'_mem hg
  have huv : u.val ≤ v.val := g.min'_le v hv
  have hbudget : ∑ e ∈ Ico u.val v.val, ∑ i, edgeCost π k b e i ≤ k^2 := by
    have hs : cumulative π k b u.val + (∑ e ∈ Ico u.val v.val, ∑ i, edgeCost π k b e i) =
        cumulative π k b v.val := sum_range_add_sum_Ico _ huv
    have heq := (bucket u hu).trans (bucket v hv).symm
    have hl := Nat.div_mul_le_self (cumulative π k b u.val) (k^2)
    have hh := Nat.lt_div_mul_add (a := cumulative π k b v.val) (b := k^2) (by positivity)
    rw [← heq] at hh
    omega
  let w (n : ℕ) (i : α) := weight k b (rankAt π n i)
  have hmass : ∑ i, w u.val i ≤ 6 * k ^ 2 := by
    simpa only [w, rankAt_fin] using weight_mass k b (π u)
  have hi (i : α) (hi : i ∈ nearby π y k g) :
      k ≤ w u.val i + ∑ e ∈ Ico u.val v.val, edgeCost π k b e i := by
    obtain ⟨t, ht, hr⟩ := mem_nearby.mp hi
    have hw : w t.val i = k := by
      dsimp only [w]; rw [rankAt_fin, ← band t ht]; exact weight_eq_of_near hk hr
    calc
      k = w t.val i := hw.symm
      _ ≤ _ := path_le (fun n ↦ w n i) (g.min'_le t ht) (g.le_max' t ht)
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    (nearby π y k g).card * k = ∑ _ ∈ nearby π y k g, k := by simp
    _ ≤ ∑ i ∈ nearby π y k g, (w u.val i + ∑ e ∈ Ico u.val v.val, edgeCost π k b e i) :=
      sum_le_sum hi
    _ ≤ ∑ i, (w u.val i + ∑ e ∈ Ico u.val v.val, edgeCost π k b e i) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = (∑ i, w u.val i) + ∑ e ∈ Ico u.val v.val, ∑ i, edgeCost π k b e i := by
      rw [sum_add_distrib]; exact congrArg _ sum_comm
    _ ≤ 6 * k^2 + k^2 := Nat.add_le_add hmass hbudget
    _ = 7 * k * k := by ring

/-- The second coordinate adds the slab and bucket numbers instead of pairing them: for a
fixed band these are both monotone, so the sum separates all distinct visited pairs. -/
private def groupKey (π : Fin T → α ≃ Fin M) (y : Fin T → Fin M) (sl : Fin T → Fin L)
    (k : ℕ) (t : Fin T) : ℕ × ℕ :=
  let b := (y t).val / k
  (b, (sl t).val + cumulative π k b t.val / k^2)

/-- The actual partition of the chosen marks; this construction does not need a variation
bound as input. `sweepGroups_isBandPartition` and `card_sweepGroups_le` certify it. -/
def sweepGroups (π : Fin T → α ≃ Fin M) (y : Fin T → Fin M) (sl : Fin T → Fin L)
    (good : Finset (Fin T)) (k : ℕ) : Finset (Finset (Fin T)) :=
  let key := groupKey π y sl k
  (good.image key).image fun p ↦ good.filter fun t ↦ key t = p

private lemma eq_parts_of_sum_eq {ι : Type*} [LinearOrder ι] {f g : ι → ℕ}
    (hf : Monotone f) (hg : Monotone g) {u v : ι} (h : f u + g u = f v + g v) :
    f u = f v ∧ g u = g v := by
  rcases le_total u v with h' | h' <;> have := hf h' <;> have := hg h' <;> omega

private lemma key_parts (π : Fin T → α ≃ Fin M) (y : Fin T → Fin M) (sl : Fin T → Fin L)
    (hsl : Monotone sl) {u v : Fin T} (he : groupKey π y sl k u = groupKey π y sl k v) :
    (y u).val / k = (y v).val / k ∧ sl u = sl v ∧
    cumulative π k ((y u).val / k) u.val / k^2 = cumulative π k ((y u).val / k) v.val / k^2 := by
  let b := (y u).val / k
  have hb : (y u).val / k = (y v).val / k := congrArg Prod.fst he
  have h : (sl u).val + cumulative π k b u.val / k^2 =
      (sl v).val + cumulative π k ((y v).val / k) v.val / k^2 := congrArg Prod.snd he
  rw [← hb] at h
  have hh := eq_parts_of_sum_eq (f := fun t : Fin T ↦ (sl t).val)
    (g := fun t ↦ cumulative π k b t.val / k^2) (fun _ _ h ↦ hsl h)
    (fun _ _ h ↦ Nat.div_le_div_right (cumulative_mono π k b h)) h
  exact ⟨hb, Fin.ext hh.1, hh.2⟩

/-- Qualitative partition and per-group quantitative guarantees for the explicit groups. -/
theorem sweepGroups_isBandPartition (π : Fin T → α ≃ Fin M) (y : Fin T → Fin M)
    (sl : Fin T → Fin L) (good : Finset (Fin T)) (hk : 0 < k) (hsl : Monotone sl) :
    IsBandPartition π y sl good k (sweepGroups π y sl good k) := by
  let key := groupKey π y sl k
  let F (p : ℕ × ℕ) := good.filter fun t ↦ key t = p
  have hG : sweepGroups π y sl good k = (good.image key).image F := rfl
  have lift (g : Finset (Fin T)) : g ∈ sweepGroups π y sl good k ↔ ∃ s ∈ good, F (key s) = g := by
    rw [hG, image_image, mem_image]
    rfl
  have hF {t : Fin T} {p : ℕ × ℕ} : t ∈ F p ↔ t ∈ good ∧ key t = p := mem_filter
  have hsame {g : Finset (Fin T)} (hg : g ∈ sweepGroups π y sl good k) {u v : Fin T}
      (hu : u ∈ g) (hv : v ∈ g) : key u = key v := by
    obtain ⟨s, hs, rfl⟩ := (lift g).mp hg
    exact (hF.mp hu).2.trans (hF.mp hv).2.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := (lift g).mp hg
    exact filter_subset ..
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := (lift g).mp hg
    exact ⟨s, hF.mpr ⟨hs, rfl⟩⟩
  · intro t ht
    refine ⟨F (key t), ⟨(lift _).mpr ⟨t, ht, rfl⟩, hF.mpr ⟨ht, rfl⟩⟩, ?_⟩
    intro g hg
    obtain ⟨s, hs, rfl⟩ := (lift g).mp hg.1
    rw [(hF.mp hg.2).2]
  · intro g hg u hu v hv
    exact (key_parts π y sl hsl (hsame hg hu hv)).2.1
  · intro g hg u hu v hv
    exact dist_lt_of_div_eq hk (congrArg Prod.fst (hsame hg hu hv))
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := (lift g).mp hg
    apply labels_of_one_bucket π y hk ⟨s, hF.mpr ⟨hs, rfl⟩⟩
      (b := (y s).val / k) (q := cumulative π k ((y s).val / k) s.val / k^2)
    · exact fun t ht ↦ congrArg Prod.fst (hF.mp ht).2
    · exact fun t ht ↦ (key_parts π y sl hsl (hF.mp ht).2.symm).2.2.symm

/-- Sharper group count with all division taking place in `ℕ`. There is no factor of the
number of bands or slabs in front of the movement term. -/
theorem card_sweepGroups_le (π : Fin T → α ≃ Fin M) (y : Fin T → Fin M) (sl : Fin T → Fin L)
    (good : Finset (Fin T)) (hk : 0 < k) (hV : movement π ≤ V) :
    (sweepGroups π y sl good k).card ≤ (M / k + 1) * L + 14 * V / k^2 := by
  let B := range (M / k + 1)
  let lastBucket (b : ℕ) := cumulative π k b (T-1) / k^2
  let codes (b : ℕ) := (range (L + lastBucket b)).image fun j ↦ (b, j)
  let key := groupKey π y sl k
  have hincl : good.image key ⊆ B.biUnion codes := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    let b := (y t).val / k
    have hb : b ∈ B := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (y t).isLt.le))
    have ht' := t.isLt
    have hn : t.val ≤ T-1 := by omega
    have hc : cumulative π k b t.val / k^2 ≤ lastBucket b :=
      Nat.div_le_div_right (cumulative_mono π k b hn)
    have hs := (sl t).isLt
    apply mem_biUnion.mpr ⟨b, hb, ?_⟩
    exact mem_image.mpr ⟨(sl t).val + cumulative π k b t.val / k^2, mem_range.mpr (by omega), rfl⟩
  have hcodes (b : ℕ) : (codes b).card ≤ L + lastBucket b := by
    simpa only [card_range, codes] using
      (card_image_le (s := range (L + lastBucket b)) (f := fun j ↦ (b, j)))
  have hsum : ∑ b ∈ B, lastBucket b ≤ 14 * V / k^2 := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    calc
      _ = ∑ b ∈ B, lastBucket b * k^2 := sum_mul ..
      _ ≤ ∑ b ∈ B, cumulative π k b (T-1) := sum_le_sum fun b _ ↦ Nat.div_mul_le_self _ _
      _ ≤ 14 * movement π := cumulative_total π hk B
      _ ≤ _ := Nat.mul_le_mul_left _ hV
  calc
    _ ≤ (good.image key).card := card_image_le
    _ ≤ (B.biUnion codes).card := card_le_card hincl
    _ ≤ ∑ b ∈ B, (codes b).card := card_biUnion_le
    _ ≤ ∑ b ∈ B, (L + lastBucket b) := sum_le_sum fun b _ ↦ hcodes b
    _ = (M / k + 1) * L + ∑ b ∈ B, lastBucket b := by simp [sum_add_distrib, B]
    _ ≤ _ := Nat.add_le_add_left hsum _

/-- Sweep-band partition theorem. All floors in the displayed estimate are natural-number
divisions. Use `good := univ` to cover every time, or restrict to any subset of good marks.
In addition to the displayed count, `IsBandPartition` gives `< k` mark-rank diameter, a
single slab per group, and at most `7*k` distinct nearby labels per group. -/
theorem sweep_band_partition (π : Fin T → α ≃ Fin M) (y : Fin T → Fin M) (sl : Fin T → Fin L)
    (good : Finset (Fin T)) (hk : 0 < k) (hsl : Monotone sl) (hV : movement π ≤ V) :
    ∃ G : Finset (Finset (Fin T)),
      G.card ≤ 14 * ((M / k + 2) * (L + 1) + V / k^2) ∧ IsBandPartition π y sl good k G := by
  refine ⟨sweepGroups π y sl good k, ?_, sweepGroups_isBandPartition π y sl good hk hsl⟩
  have hd : 0 < k^2 := by positivity
  have h : V ≤ (V / k^2 + 1) * k^2 := by
    rw [Nat.add_mul, Nat.one_mul]; exact (Nat.lt_div_mul_add hd).le
  have hf : 14 * V / k^2 ≤ 14 * (V / k^2 + 1) := calc
    _ ≤ 14 * ((V / k^2 + 1) * k^2) / k^2 := Nat.div_le_div_right (Nat.mul_le_mul_left 14 h)
    _ = _ := by rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hd]
  calc
    _ ≤ _ := card_sweepGroups_le π y sl good hk hV
    _ ≤ (M / k + 1) * L + 14 * (V / k^2 + 1) := Nat.add_le_add_left hf _
    _ ≤ _ := by simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega

/-- Version without prescribed slabs: one slot, with the sharper count. -/
theorem sweep_band_partition_no_slabs (π : Fin T → α ≃ Fin M) (y : Fin T → Fin M)
    (good : Finset (Fin T)) (hk : 0 < k) (hV : movement π ≤ V) :
    ∃ G : Finset (Finset (Fin T)), G.card ≤ M / k + 1 + 14 * V / k^2 ∧
      IsBandPartition π y (fun _ ↦ (0 : Fin 1)) good k G := by
  let sl (_ : Fin T) : Fin 1 := 0
  refine ⟨sweepGroups π y sl good k, ?_, sweepGroups_isBandPartition π y sl good hk monotone_const⟩
  simpa only [Nat.mul_one] using card_sweepGroups_le π y sl good hk hV

/-- A witness sharing a consecutive rank block of length `len ≤ k` with a mark is covered. -/
theorem mem_nearby_of_rank_block {π : Fin T → α ≃ Fin M} {y : Fin T → Fin M}
    {g : Finset (Fin T)} {t : Fin T} {i : α} {a len : ℕ} (ht : t ∈ g) (hlen : len ≤ k)
    (hy : (y t).val ∈ Ico a (a + len)) (hi : (π t i).val ∈ Ico a (a + len)) :
    i ∈ nearby π y k g := by
  refine mem_nearby.mpr ⟨t, ht, ?_⟩
  simp only [mem_Ico] at hi hy
  unfold Nat.dist; omega

/-- For example `W t` may be the three witnesses at time `t`; the bound is on distinct
labels over the whole group. No condition is needed on witnesses at discarded times. -/
theorem IsBandPartition.witness_union_le [DecidableEq α] {π : Fin T → α ≃ Fin M}
    {y : Fin T → Fin M} {sl : Fin T → Fin L} {good : Finset (Fin T)} {G : Finset (Finset (Fin T))}
    (P : IsBandPartition π y sl good k G) {g : Finset (Fin T)} (hg : g ∈ G)
    (W : Fin T → Finset α) (hW : ∀ t ∈ g, ∃ a len : ℕ, len ≤ k ∧ (y t).val ∈ Ico a (a + len) ∧
      ∀ i ∈ W t, (π t i).val ∈ Ico a (a + len)) : (g.biUnion W).card ≤ 7 * k := by
  apply le_trans (card_le_card ?_) (P.labels_le g hg)
  intro i hi
  obtain ⟨t, ht, hit⟩ := mem_biUnion.mp hi
  obtain ⟨a, len, hlen, hy, hWi⟩ := hW t ht
  exact mem_nearby_of_rank_block ht hlen hy (hWi i hit)

/-- The partition can be used to sum estimates for the number of marked times. -/
theorem IsBandPartition.sum_card {π : Fin T → α ≃ Fin M} {y : Fin T → Fin M}
    {sl : Fin T → Fin L} {good : Finset (Fin T)} {G : Finset (Finset (Fin T))}
    (P : IsBandPartition π y sl good k G) : ∑ g ∈ G, g.card = good.card := by
  have hdis : (G : Set (Finset (Fin T))).PairwiseDisjoint id := by
    intro g hg j hj hne
    apply disjoint_left.mpr
    intro t ht ht'
    exact hne ((P.covers t (P.inside g hg ht)).unique ⟨hg, ht⟩ ⟨hj, ht'⟩)
  have he : G.biUnion id = good := by
    ext t
    constructor
    · intro ht
      obtain ⟨g, hg, ht'⟩ := mem_biUnion.mp ht
      exact P.inside g hg ht'
    · intro ht
      obtain ⟨g, hg, ht'⟩ := (P.covers t ht).exists
      exact mem_biUnion.mpr ⟨g, hg, ht'⟩
  simpa only [he, id_eq] using (card_biUnion hdis).symm

end Audit104.Bands
