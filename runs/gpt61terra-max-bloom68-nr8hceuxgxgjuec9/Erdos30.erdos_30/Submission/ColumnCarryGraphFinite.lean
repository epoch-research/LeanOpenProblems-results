import FormalConjecturesUtil

/-!
Finite graph-to-carry checks for ColumnFirstMomentResearch.md.

The assumption `UniqueDifferences` is the ordinary Sidon positive-difference
condition for the displayed, strictly ordered marks.  This file checks the
lag injection, sign partition, carry-bin disjointness, weighted first-moment
identity, and boundary telescope for an actual proper-digit graph.  The
separate `ColumnSidonCubic.lean` combines them with the scalar theorem to
formalize the complete one-column bound; the infinite countermodels are not
formalized.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace ColumnCarryGraphFinite

open scoped BigOperators

def markDiff (M : ℕ) (f : ℕ → ℤ) (i j : ℕ) : ℤ :=
  (M:ℤ)*(j:ℤ)+f j-((M:ℤ)*(i:ℤ)+f i)

def UniqueDifferences (n M : ℕ) (f : ℕ → ℤ) : Prop :=
  ∀ i j k l, i < j → j < n → k < l → l < n →
    markDiff M f i j = markDiff M f k l → i=k ∧ j=l

def increment (f : ℕ → ℤ) (h i : ℕ) : ℤ := f (i+h)-f i

def lag (n : ℕ) (f : ℕ → ℤ) (h : ℕ) : Finset ℤ :=
  (Finset.range (n-h)).image (increment f h)

def positive (n : ℕ) (f : ℕ → ℤ) (h : ℕ) : Finset ℤ :=
  (lag n f h).filter (fun x => 0<x)

def negative (n : ℕ) (f : ℕ → ℤ) (h : ℕ) : Finset ℤ :=
  (lag n f h).filter (fun x => x<0)

def zeros (n : ℕ) (f : ℕ → ℤ) (h : ℕ) : Finset ℤ :=
  (lag n f h).filter (fun x => x=0)

def carriedNegative (n M : ℕ) (f : ℕ → ℤ) (h : ℕ) : Finset ℤ :=
  (negative n f h).image (fun x => (M:ℤ)+x)

def bins (M : ℕ) : Finset ℤ := Finset.Icc 1 ((M:ℤ)-1)

/-- Fixed-lag increments are injective as functions of the starting column. -/
theorem increment_injective {n M h : ℕ} {f : ℕ → ℤ}
    (hu : UniqueDifferences n M f) (hh : 1 ≤ h) :
    Set.InjOn (increment f h) (↑(Finset.range (n-h)) : Set ℕ) := by
  intro i hi j hj heq
  have hi' : i < n-h := Finset.mem_range.mp hi
  have hj' : j < n-h := Finset.mem_range.mp hj
  have hi2 : i+h<n := by omega
  have hj2 : j+h<n := by omega
  have hd : markDiff M f i (i+h) = markDiff M f j (j+h) := by
    simp only [markDiff, increment, Nat.cast_add] at heq ⊢
    nlinarith
  exact (hu i (i+h) j (j+h) (by omega) hi2 (by omega) hj2 hd).1

/-- The row contains exactly one value per starting column. -/
theorem lag_card {n M h : ℕ} {f : ℕ → ℤ}
    (hu : UniqueDifferences n M f) (hh : 1 ≤ h) :
    (lag n f h).card = n-h := by
  rw [lag, Finset.card_image_of_injOn (increment_injective hu hh), Finset.card_range]

/-- Each row has at most one zero increment. -/
theorem zeros_card_le_one (n : ℕ) (f : ℕ → ℤ) (h : ℕ) :
    (zeros n f h).card ≤ 1 := by
  have hs : zeros n f h ⊆ ({0} : Finset ℤ) := by
    intro x hx
    have hz := (Finset.mem_filter.mp hx).2
    simpa using hz
  have ht := Finset.card_le_card hs
  simpa using ht

/-- Signed lag counts partition all starting columns. -/
theorem signed_partition {n M h : ℕ} {f : ℕ → ℤ}
    (hu : UniqueDifferences n M f) (hh : 1 ≤ h) :
    (positive n f h).card + (negative n f h).card +
      (zeros n f h).card = n-h := by
  have hp := Finset.card_filter_add_card_filter_not (s := lag n f h) (fun x => 0<x)
  have hn := Finset.card_filter_add_card_filter_not
    (s := (lag n f h).filter (fun x => ¬0<x)) (fun x => x<0)
  have hneg : ((lag n f h).filter (fun x => ¬0<x)).filter (fun x => x<0) =
      negative n f h := by
    ext x
    simp only [negative, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx,hnot⟩,hn⟩; exact ⟨hx,hn⟩
    · rintro ⟨hx,hn⟩; exact ⟨⟨hx, by omega⟩,hn⟩
  have hzero : ((lag n f h).filter (fun x => ¬0<x)).filter (fun x => ¬x<0) =
      zeros n f h := by
    ext x
    simp only [zeros, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx,hnot⟩,hn⟩; exact ⟨hx, by omega⟩
    · rintro ⟨hx,hz⟩; exact ⟨⟨hx, by omega⟩, by omega⟩
  rw [hneg,hzero] at hn
  have hc := lag_card hu hh
  dsimp [positive] at *
  omega

/-- Every actual increment lies in the proper signed digit range. -/
theorem increment_bound {n M h i : ℕ} {f : ℕ → ℤ}
    (hf : ∀ j < n, 0 ≤ f j ∧ f j < (M:ℤ))
    (hi : i ∈ Finset.range (n-h)) :
    1-(M:ℤ) ≤ increment f h i ∧ increment f h i ≤ (M:ℤ)-1 := by
  have hi' : i<n-h := Finset.mem_range.mp hi
  have hi2 : i+h<n := by omega
  have hb1 := hf i (by omega)
  have hb2 := hf (i+h) hi2
  dsimp [increment]
  omega

/-- Positive increments occupy proper integer carry bins. -/
theorem positive_subset_bins {n M h : ℕ} {f : ℕ → ℤ}
    (hf : ∀ j < n, 0 ≤ f j ∧ f j < (M:ℤ)) :
    positive n f h ⊆ bins M := by
  intro x hx
  rcases Finset.mem_filter.mp hx with ⟨hx,hpos⟩
  rcases Finset.mem_image.mp hx with ⟨i,hi,hiEq⟩
  have hb := increment_bound hf hi
  simp only [bins, Finset.mem_Icc]
  rw [← hiEq]
  omega

/-- Shifted negative increments occupy the same proper integer carry bins. -/
theorem carried_negative_subset_bins {n M h : ℕ} {f : ℕ → ℤ}
    (hf : ∀ j < n, 0 ≤ f j ∧ f j < (M:ℤ)) :
    carriedNegative n M f h ⊆ bins M := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨y,hy,hyEq⟩
  rcases Finset.mem_filter.mp hy with ⟨hy,hneg⟩
  rcases Finset.mem_image.mp hy with ⟨i,hi,hiEq⟩
  have hb := increment_bound hf hi
  simp only [bins, Finset.mem_Icc]
  rw [← hyEq, ← hiEq]
  omega

/-- A carry-bin collision would give equal ordinary positive differences at
    two different column lags. -/
theorem adjacent_carry_disjoint {n M h : ℕ} {f : ℕ → ℤ}
    (hu : UniqueDifferences n M f) (hh : 1 ≤ h) :
    Disjoint (positive n f h) (carriedNegative n M f (h+1)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_filter.mp hx with ⟨hx,hpos⟩
  rcases Finset.mem_image.mp hx with ⟨i,hi,hiEq⟩
  rcases Finset.mem_image.mp hy with ⟨y,hy,hyEq⟩
  rcases Finset.mem_filter.mp hy with ⟨hy,hneg⟩
  rcases Finset.mem_image.mp hy with ⟨j,hj,hjEq⟩
  have hi' : i<n-h := Finset.mem_range.mp hi
  have hj' : j<n-(h+1) := Finset.mem_range.mp hj
  have hi2 : i+h<n := by omega
  have hj2 : j+(h+1)<n := by omega
  have hd : markDiff M f i (i+h) = markDiff M f j (j+(h+1)) := by
    simp only [markDiff, increment, Nat.cast_add, Nat.cast_one] at hiEq hjEq hyEq ⊢
    nlinarith
  have hpair := hu i (i+h) j (j+(h+1)) (by omega) hi2 (by omega) hj2 hd
  omega

/-- Shifting negative values does not change their count. -/
theorem carried_negative_card (n M h : ℕ) (f : ℕ → ℤ) :
    (carriedNegative n M f h).card = (negative n f h).card := by
  unfold carriedNegative
  apply Finset.card_image_of_injOn
  intro a ha b hb heq
  exact add_left_cancel heq

/-- The user's packing inequality, from actual graph hypotheses. -/
theorem adjacent_count_packing {n M h : ℕ} {f : ℕ → ℤ}
    (hM : 1 ≤ M) (hu : UniqueDifferences n M f) (hh : 1 ≤ h)
    (hf : ∀ j < n, 0 ≤ f j ∧ f j < (M:ℤ)) :
    (positive n f h).card + (negative n f (h+1)).card ≤ M-1 := by
  have hd := adjacent_carry_disjoint hu hh
  have hs : positive n f h ∪ carriedNegative n M f (h+1) ⊆ bins M :=
    Finset.union_subset (positive_subset_bins hf) (carried_negative_subset_bins hf)
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd, carried_negative_card, bins, Int.card_Icc] at hc
  have hM' : (1:ℤ) ≤ (M:ℤ) := by exact_mod_cast hM
  have hcast : (((M:ℤ)-1+1-1).toNat : ℤ) = (M:ℤ)-1 := by
    have h0 : 0 ≤ (M:ℤ)-1+1-1 := by linarith
    simpa using Int.toNat_of_nonneg h0
  have hc' := (Nat.cast_le (α := ℤ)).2 hc
  rw [hcast] at hc'
  have hm : ((M-1:ℕ):ℤ) = (M:ℤ)-1 := by simpa using (Nat.cast_sub hM : ((M-1:ℕ):ℤ) = (M:ℤ)-(1:ℤ))
  omega

/-- Signed sums of increments telescope to the two boundary blocks. -/
theorem increment_boundary_telescope (n h : ℕ) (f : ℕ → ℤ) (hh : h ≤ n) :
    (∑ i ∈ Finset.range (n-h), increment f h i) =
      (∑ i ∈ Finset.range h, f (n-h+i)) -
        (∑ i ∈ Finset.range h, f i) := by
  have h1 := Finset.sum_range_add f h (n-h)
  have h2 := Finset.sum_range_add f (n-h) h
  have hs1 : h+(n-h)=n := by omega
  have hs2 : n-h+h=n := by omega
  rw [hs1] at h1
  rw [hs2] at h2
  have hc : (∑ i ∈ Finset.range (n-h), f (h+i)) =
      (∑ i ∈ Finset.range (n-h), f (i+h)) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    omega
  simp only [increment, Finset.sum_sub_distrib]
  rw [hc] at h1
  linarith

/-- Every row is contained in the complete signed-digit interval. -/
theorem lag_subset_signed_interval {n M h : ℕ} {f : ℕ → ℤ}
    (hf : ∀ j < n, 0 ≤ f j ∧ f j < (M:ℤ)) :
    lag n f h ⊆ Finset.Icc (1-(M:ℤ)) ((M:ℤ)-1) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i,hi,hx⟩
  have hb := increment_bound hf hi
  simp only [Finset.mem_Icc]
  rw [← hx]
  exact hb

/-- The lag-1 injection yields n≤2M, used to justify the optimized blocks. -/
theorem first_lag_capacity {n M : ℕ} {f : ℕ → ℤ}
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hu : UniqueDifferences n M f)
    (hf : ∀ j < n, 0 ≤ f j ∧ f j < (M:ℤ)) : n ≤ 2*M := by
  have hs := lag_subset_signed_interval (h := 1) hf
  have hc := Finset.card_le_card hs
  rw [lag_card hu (h := 1) (by omega), Int.card_Icc] at hc
  have hM' : (1:ℤ) ≤ (M:ℤ) := by exact_mod_cast hM
  have hcast : ((((M:ℤ)-1)+1-(1-(M:ℤ))).toNat : ℤ) = 2*(M:ℤ)-1 := by
    have h0 : 0 ≤ ((M:ℤ)-1)+1-(1-(M:ℤ)) := by linarith
    rw [Int.toNat_of_nonneg h0]
    ring
  have hc' := (Nat.cast_le (α := ℤ)).2 hc
  rw [hcast] at hc'
  have hn' : ((n-1:ℕ):ℤ) = (n:ℤ)-1 := by
    simpa using (Nat.cast_sub hn : ((n-1:ℕ):ℤ) = (n:ℤ)-(1:ℤ))
  omega

def signedTotal (n : ℕ) (f : ℕ → ℤ) (h : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n-h), increment f h i

/-- Successive lag sums differ only by two reflected boundary digits. -/
theorem signedTotal_succ (n h : ℕ) (f : ℕ → ℤ) (hh : h+1 ≤ n) :
    signedTotal n f (h+1)-signedTotal n f h = f (n-h-1)-f h := by
  have h1 := increment_boundary_telescope n (h+1) f (by omega)
  have h0 := increment_boundary_telescope n h f (by omega)
  have hright : (∑ i ∈ Finset.range (h+1), f (n-(h+1)+i)) =
      f (n-h-1)+(∑ i ∈ Finset.range h, f (n-h+i)) := by
    rw [Finset.sum_range_succ']
    have hindex : n-(h+1)+0=n-h-1 := by omega
    simp only [hindex]
    have heq : (∑ i ∈ Finset.range h, f (n-(h+1)+(i+1))) =
        (∑ i ∈ Finset.range h, f (n-h+i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      omega
    rw [heq]
    ring
  have hleft : (∑ i ∈ Finset.range (h+1), f i) =
      (∑ i ∈ Finset.range h, f i)+f h := Finset.sum_range_succ f h
  rw [hright,hleft] at h1
  dsimp [signedTotal]
  linarith

/-- Block Lipschitz estimate for the actual digit-graph first moments. -/
theorem signedTotal_block_upper {n M j H : ℕ} {f : ℕ → ℤ}
    (hj : j+H ≤ n)
    (hf : ∀ i < n, 0 ≤ f i ∧ f i < (M:ℤ)) :
    signedTotal n f (j+H)-signedTotal n f j ≤ (H:ℤ)*((M:ℤ)-1) := by
  have hpoint : ∀ r ∈ Finset.range H,
      signedTotal n f (j+r+1)-signedTotal n f (j+r) ≤ (M:ℤ)-1 := by
    intro r hr
    have hr' : r<H := Finset.mem_range.mp hr
    have hh : j+r+1≤n := by omega
    have h0 := hf (j+r) (by omega)
    have h1 := hf (n-(j+r)-1) (by omega)
    rw [signedTotal_succ n (j+r) f hh]
    omega
  have hs := Finset.sum_le_sum (s := Finset.range H) hpoint
  have ht := Finset.sum_range_sub (fun r => signedTotal n f (j+r)) H
  have ht' : (∑ r ∈ Finset.range H,
      (signedTotal n f (j+r+1)-signedTotal n f (j+r))) =
      signedTotal n f (j+H)-signedTotal n f j := by
    simpa only [show ∀ r : ℕ, j+(r+1)=j+r+1 by omega, Nat.add_zero] using ht
  rw [ht'] at hs
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hs

def holes (n M : ℕ) (f : ℕ → ℤ) (h : ℕ) : Finset ℤ :=
  bins M \ (positive n f h ∪ carriedNegative n M f (h+1))

def negativeMagnitude (n : ℕ) (f : ℕ → ℤ) (h : ℕ) : ℤ :=
  ∑ x ∈ negative n f h, -x

def missingSum (n M : ℕ) (f : ℕ → ℤ) (h : ℕ) : ℤ :=
  ∑ x ∈ holes n M f h, x

def signedCount (n : ℕ) (f : ℕ → ℤ) (h : ℕ) : ℤ :=
  ((positive n f h).card : ℤ) - ((negative n f h).card : ℤ)

/-- The number of integer carry bins. -/
theorem bins_card {M : ℕ} (hM : 1 ≤ M) : (bins M).card = M-1 := by
  rw [bins, Int.card_Icc]
  have hM' : (1:ℤ) ≤ (M:ℤ) := by exact_mod_cast hM
  have hcast : (((M:ℤ)-1+1-1).toNat : ℤ) = (M:ℤ)-1 := by
    have h0 : 0 ≤ (M:ℤ)-1+1-1 := by linarith
    simpa using Int.toNat_of_nonneg h0
  have hnat : ((M-1:ℕ):ℤ) = (M:ℤ)-1 := by
    simpa using (Nat.cast_sub hM : ((M-1:ℕ):ℤ) = (M:ℤ)-(1:ℤ))
  omega

/-- The bin sum by pairing x with M-x; no division in the integer statement. -/
theorem bins_sum {M : ℕ} (hM : 1 ≤ M) :
    2*(∑ x ∈ bins M, x) = (M:ℤ)*((M:ℤ)-1) := by
  have hreflect : (∑ x ∈ bins M, ((M:ℤ)-x)) = ∑ x ∈ bins M, x := by
    apply Finset.sum_bij (fun x _ => (M:ℤ)-x)
    · intro x hx
      simp only [bins, Finset.mem_Icc] at hx ⊢
      omega
    · intro x hx y hy heq
      omega
    · intro y hy
      refine ⟨(M:ℤ)-y, ?_, ?_⟩
      · simp only [bins, Finset.mem_Icc] at hy ⊢
        omega
      · ring
    · intro x hx
      rfl
  rw [Finset.sum_sub_distrib] at hreflect
  simp only [Finset.sum_const, nsmul_eq_mul] at hreflect
  rw [bins_card hM] at hreflect
  have hm : ((M-1:ℕ):ℤ) = (M:ℤ)-1 := by
    simpa using (Nat.cast_sub hM : ((M-1:ℕ):ℤ) = (M:ℤ)-(1:ℤ))
  rw [hm] at hreflect
  nlinarith

/-- Cardinality partition of occupied and empty carry bins. -/
theorem holes_card_partition {n M h : ℕ} {f : ℕ → ℤ}
    (hM : 1 ≤ M) (hu : UniqueDifferences n M f) (hh : 1 ≤ h)
    (hf : ∀ j < n, 0 ≤ f j ∧ f j < (M:ℤ)) :
    (holes n M f h).card + (positive n f h).card +
      (negative n f (h+1)).card = M-1 := by
  have hd := adjacent_carry_disjoint hu hh
  have hs : positive n f h ∪ carriedNegative n M f (h+1) ⊆ bins M :=
    Finset.union_subset (positive_subset_bins hf) (carried_negative_subset_bins hf)
  have hc := Finset.card_sdiff_add_card_eq_card hs
  rw [Finset.card_union_of_disjoint hd, carried_negative_card, bins_card hM] at hc
  dsimp [holes]
  omega

/-- The signed-count gradient retains the exact number of empty bins. -/
theorem signed_gradient_exact {n M h : ℕ} {f : ℕ → ℤ}
    (hM : 1 ≤ M) (hu : UniqueDifferences n M f) (hh : 1 ≤ h)
    (hn : h+1 ≤ n) (hf : ∀ j < n, 0 ≤ f j ∧ f j < (M:ℤ)) :
    signedCount n f (h+1)-signedCount n f h =
      2*((holes n M f h).card:ℤ)+2*((n:ℤ)-(M:ℤ)-(h:ℤ))+1-
        ((zeros n f h).card:ℤ)-((zeros n f (h+1)).card:ℤ) := by
  have hc0 := congrArg (fun x : ℕ => (x:ℤ)) (signed_partition hu (h := h) hh)
  have hc1 := congrArg (fun x : ℕ => (x:ℤ)) (signed_partition hu (h := h+1) (by omega))
  have he := congrArg (fun x : ℕ => (x:ℤ)) (holes_card_partition hM hu hh hf)
  have hcast0 : ((n-h:ℕ):ℤ)=(n:ℤ)-(h:ℤ) := Nat.cast_sub (by omega)
  have hcast1 : ((n-(h+1):ℕ):ℤ)=(n:ℤ)-((h:ℤ)+1) := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  have hcastM : ((M-1:ℕ):ℤ)=(M:ℤ)-1 := by
    simpa using (Nat.cast_sub hM : ((M-1:ℕ):ℤ)=(M:ℤ)-(1:ℤ))
  simp only [Nat.cast_add, hcast0, hcast1] at hc0 hc1
  simp only [Nat.cast_add, hcastM] at he
  unfold signedCount
  omega

/-- The negative magnitudes form distinct proper carry bins. -/
theorem negativeMagnitude_bound {n M h : ℕ} {f : ℕ → ℤ}
    (hM : 1 ≤ M) (hf : ∀ j < n, 0 ≤ f j ∧ f j < (M:ℤ)) :
    0 ≤ negativeMagnitude n f h ∧
      2*negativeMagnitude n f h ≤ (M:ℤ)*((M:ℤ)-1) := by
  let mag : Finset ℤ := (negative n f h).image (fun x => -x)
  have hinj : Set.InjOn (fun x : ℤ => -x) (↑(negative n f h) : Set ℤ) := by
    intro a ha b hb heq
    change -a = -b at heq
    omega
  have hsub : mag ⊆ bins M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y,hy,hx⟩
    rcases Finset.mem_filter.mp hy with ⟨hy,hneg⟩
    rcases Finset.mem_image.mp hy with ⟨i,hi,hiEq⟩
    have hb := increment_bound hf hi
    simp only [bins, Finset.mem_Icc]
    rw [← hx, ← hiEq]
    omega
  have heq : (∑ x ∈ mag, x) = negativeMagnitude n f h := by
    dsimp [mag, negativeMagnitude]
    rw [Finset.sum_image hinj]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
    intro x hx hnot
    simp only [bins, Finset.mem_Icc] at hx
    change 0 ≤ x
    omega : ∀ x ∈ bins M, x ∉ mag → 0 ≤ (fun x : ℤ => x) x)
  rw [heq] at hle
  have h0 : 0 ≤ negativeMagnitude n f h := by
    unfold negativeMagnitude
    apply Finset.sum_nonneg
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    omega
  have hsum := bins_sum hM
  constructor
  · exact h0
  · nlinarith

/-- The hole-value sum is bounded by the number of holes times M-1. -/
theorem missingSum_bound {n M h : ℕ} {f : ℕ → ℤ} :
    0 ≤ missingSum n M f h ∧
      missingSum n M f h ≤ ((M:ℤ)-1)*((holes n M f h).card:ℤ) := by
  have hbounds : ∀ x ∈ holes n M f h, 0 ≤ x ∧ x ≤ (M:ℤ)-1 := by
    intro x hx
    have hb : x ∈ bins M := (Finset.mem_sdiff.mp hx).1
    simp only [bins, Finset.mem_Icc] at hb
    omega
  constructor
  · unfold missingSum
    exact Finset.sum_nonneg (by intro x hx; exact (hbounds x hx).1)
  · have hs := Finset.sum_le_sum (s := holes n M f h) (by
      intro x hx
      exact (hbounds x hx).2 : ∀ x ∈ holes n M f h, (fun x : ℤ => x) x ≤ (fun _ => (M:ℤ)-1) x)
    unfold missingSum
    simp only [Finset.sum_const, nsmul_eq_mul] at hs
    nlinarith

/-- The sum of positive increments is T+R for the actual graph. -/
theorem positive_sum_identity {n M h : ℕ} {f : ℕ → ℤ}
    (hu : UniqueDifferences n M f) (hh : 1 ≤ h) :
    (∑ x ∈ positive n f h, x) = signedTotal n f h + negativeMagnitude n f h := by
  have hparts : (∑ x ∈ lag n f h, x) =
      (∑ x ∈ positive n f h, x)+(∑ x ∈ negative n f h, x) := by
    simp only [positive, negative, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hp : 0<x
    · have hn : ¬x<0 := by omega
      simp [hp,hn]
    · by_cases hn : x<0
      · simp [hp,hn]
      · have hz : x=0 := by omega
        simp [hz]
  have hrow : (∑ x ∈ lag n f h, x) = signedTotal n f h := by
    unfold lag signedTotal
    exact Finset.sum_image (increment_injective hu hh)
  have hneg : negativeMagnitude n f h = -(∑ x ∈ negative n f h, x) := by
    unfold negativeMagnitude
    rw [Finset.sum_neg_distrib]
  linarith

/-- The sum of carried negative bins is M N-R. -/
theorem carriedNegative_sum (n M h : ℕ) (f : ℕ → ℤ) :
    (∑ x ∈ carriedNegative n M f h, x) =
      (M:ℤ)*((negative n f h).card:ℤ)-negativeMagnitude n f h := by
  have hinj : Set.InjOn (fun x : ℤ => (M:ℤ)+x) (↑(negative n f h) : Set ℤ) := by
    intro a ha b hb heq
    exact add_left_cancel heq
  have himage : (∑ x ∈ carriedNegative n M f h, x) =
      ∑ x ∈ negative n f h, ((M:ℤ)+x) := by
    unfold carriedNegative
    exact Finset.sum_image hinj
  have hneg : negativeMagnitude n f h = -(∑ x ∈ negative n f h, x) := by
    unfold negativeMagnitude
    rw [Finset.sum_neg_distrib]
  rw [Finset.sum_add_distrib] at himage
  simp only [Finset.sum_const, nsmul_eq_mul] at himage
  nlinarith

/-- Exact weighted partition of the integer carry bins. -/
theorem graph_weighted_moment {n M h : ℕ} {f : ℕ → ℤ}
    (hM : 1 ≤ M) (hu : UniqueDifferences n M f) (hh : 1 ≤ h)
    (hf : ∀ j < n, 0 ≤ f j ∧ f j < (M:ℤ)) :
    (M:ℤ)*((M:ℤ)-1) = 2*(signedTotal n f h+negativeMagnitude n f h+
      (M:ℤ)*((negative n f (h+1)).card:ℤ)-negativeMagnitude n f (h+1)+
      missingSum n M f h) := by
  have hd := adjacent_carry_disjoint hu hh
  have hs : positive n f h ∪ carriedNegative n M f (h+1) ⊆ bins M :=
    Finset.union_subset (positive_subset_bins hf) (carried_negative_subset_bins hf)
  have hsplit := Finset.sum_sdiff (f := fun x : ℤ => x) hs
  rw [Finset.sum_union hd] at hsplit
  have hpos := positive_sum_identity hu hh
  have hcarry := carriedNegative_sum n M (h+1) f
  have hbin := bins_sum hM
  change missingSum n M f h + ((∑ x ∈ positive n f h, x) +
    (∑ x ∈ carriedNegative n M f (h+1), x)) = ∑ x ∈ bins M, x at hsplit
  nlinarith

/-- The first-moment rearrangement obtained from an actual Sidon graph. -/
theorem graph_first_moment {n M h : ℕ} {f : ℕ → ℤ}
    (hM : 1 ≤ M) (hu : UniqueDifferences n M f) (hh : 1 ≤ h)
    (hn : h+1 ≤ n) (hf : ∀ j < n, 0 ≤ f j ∧ f j < (M:ℤ)) :
    (M:ℤ)*signedCount n f (h+1) =
      (M:ℤ)*((n:ℤ)-(M:ℤ)-(h:ℤ)-((zeros n f (h+1)).card:ℤ))+
        2*(signedTotal n f h+negativeMagnitude n f h-negativeMagnitude n f (h+1)+
          missingSum n M f h) := by
  have hc := congrArg (fun x : ℕ => (x:ℤ)) (signed_partition hu (h := h+1) (by omega))
  have hcast : ((n-(h+1):ℕ):ℤ)=(n:ℤ)-((h:ℤ)+1) := by
    rw [Nat.cast_sub hn]
    push_cast
    ring
  simp only [Nat.cast_add,hcast] at hc
  have hcm := congrArg (fun x : ℤ => (M:ℤ)*x) hc
  have hmoment := graph_weighted_moment hM hu hh hf
  unfold signedCount
  nlinarith


end ColumnCarryGraphFinite
