import Submission.SquareDiffCount773

/-! # Counting actual nonzero ray lags

All budgets below are natural numbers and the inequalities are cross-multiplied.
`nonzeroLags` is an image of the *actual* pairs, not a containing interval.
`positiveDiffs` takes the orientation `n > m` and keeps the signed difference `n²-m²`.
-/

namespace Erdos773.RayLag

open Finset RowRays

/-- Definitionally the same `[1,N]` maximum as `FrameLag.maxTau`, without that dependency. -/
def dBound (N : ℕ) : ℕ := (Icc 1 N).sup (fun n => n.divisors.card)

theorem tau_le_dBound {n N : ℕ} (hn : 0 < n) (hN : n ≤ N) : n.divisors.card ≤ dBound N :=
  le_sup (f := fun n : ℕ => n.divisors.card) (mem_Icc.mpr ⟨hn,hN⟩)

theorem dBound_mono : Monotone dBound := fun _ _ h => sup_mono (Icc_subset_Icc_right h)

/-- Ordinary pairs in a varying finite family, retaining their indices. -/
def pairsOn {α β : Type*} (A : Finset α) (R : α → Finset β) : Finset (α × β) :=
  (A.sigma R).map (Equiv.sigmaEquivProd α β).toEmbedding

@[simp] theorem mem_pairsOn {α β : Type*} {A : Finset α} {R : α → Finset β} {p : α × β} :
    p ∈ pairsOn A R ↔ p.1 ∈ A ∧ p.2 ∈ R p.1 := by rw [pairsOn,mem_map_equiv]; exact mem_sigma

@[simp] theorem card_pairsOn {α β : Type*} (A : Finset α) (R : α → Finset β) :
    (pairsOn A R).card = ∑ a ∈ A, (R a).card := by rw [pairsOn,card_map,card_sigma]

/-- Signed product in the orientation of `RowRays.RayHit`. -/
def prodLag (p : ℤ × ℤ) : ℤ := p.2 * p.1

/-- Remove the zero base once and the zero multiplier at most once per remaining base. -/
def corePairs (A : Finset ℤ) (R : ℤ → Finset ℤ) : Finset (ℤ × ℤ) :=
  pairsOn (A.erase 0) (fun a => (R a).erase 0)

@[simp] theorem mem_corePairs {A : Finset ℤ} {R : ℤ → Finset ℤ} {p : ℤ × ℤ} :
    p ∈ corePairs A R ↔ p.1 ≠ 0 ∧ p.1 ∈ A ∧ p.2 ≠ 0 ∧ p.2 ∈ R p.1 := by
  simp [corePairs, and_assoc]

def nonzeroLags (A : Finset ℤ) (R : ℤ → Finset ℤ) : Finset ℤ :=
  (corePairs A R).image prodLag

@[simp] theorem mem_nonzeroLags {A : Finset ℤ} {R : ℤ → Finset ℤ} {h : ℤ} :
    h ∈ nonzeroLags A R ↔ ∃ a ∈ A, ∃ r ∈ R a, a ≠ 0 ∧ r ≠ 0 ∧ r*a = h := by
  simp only [nonzeroLags,mem_image,Prod.exists,mem_corePairs,prodLag]; grind

theorem ne_zero_of_mem_nonzeroLags {A : Finset ℤ} {R : ℤ → Finset ℤ} {h : ℤ}
    (hh : h ∈ nonzeroLags A R) : h ≠ 0 := by
  obtain ⟨a,_,r,_,ha,hr,rfl⟩ := mem_nonzeroLags.mp hh
  exact mul_ne_zero hr ha

/-- At a **nonzero signed product** the first factor determines the second,
with at most two signs for each ordinary divisor. No box hypotheses. -/
theorem product_fiber_le (P : Finset (ℤ × ℤ)) {h : ℤ} (hh : h ≠ 0) :
    (P.filter (fun p => prodLag p = h)).card ≤ 2*h.natAbs.divisors.card := by
  let T := h.natAbs.divisors
  let D := T.image (fun x : ℕ => (x:ℤ)) ∪ T.image (fun x : ℕ => -(x:ℤ))
  have hD : D.card ≤ 2*T.card := (card_union_le ..).trans
    ((Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm)
  refine le_trans (card_le_card_of_injOn (t := D) Prod.fst ?_ ?_) hD
  · rintro ⟨a,r⟩ hp
    have he : r*a = h := (mem_filter.mp hp).2
    have hd : a.natAbs ∈ T := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr
      (he ▸ dvd_mul_left a r),Int.natAbs_ne_zero.mpr hh⟩
    rcases Int.natAbs_eq a with H | H
    · exact mem_union_left _ (mem_image.mpr ⟨_,hd,H.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hd,H.symm⟩)
  · rintro ⟨a,r⟩ hx ⟨b,s⟩ hy (e : a=b); subst b
    have he : r*a = h := (mem_filter.mp hx).2
    have he' : s*a = h := (mem_filter.mp hy).2
    exact Prod.ext rfl (mul_right_cancel₀ (right_ne_zero_of_mul (he ▸ hh)) (he.trans he'.symm))

/-- Sharp density-independent upper multiplicity on the exact image. -/
theorem corePairs_le {A : Finset ℤ} {R : ℤ → Finset ℤ} {N : ℕ}
    (hN : ∀ h ∈ nonzeroLags A R, h.natAbs ≤ N) :
    (corePairs A R).card ≤ 2*dBound N * (nonzeroLags A R).card := by
  apply card_le_mul_card_image _ _
  intro h hh
  have hn := ne_zero_of_mem_nonzeroLags hh
  exact (product_fiber_le _ hn).trans
    (Nat.mul_le_mul_left 2 (tau_le_dBound (Int.natAbs_pos.mpr hn) (hN h hh)))

theorem natAbs_le_of_abs_le {x : ℤ} {B : ℕ} (h : |x| ≤ (B:ℤ)) : x.natAbs ≤ B := by
  rw [← Int.natCast_natAbs] at h; exact_mod_cast h

/-- Horizontal and multiplier box sizes need not be the density normalizations. -/
theorem abs_lags_le {A : Finset ℤ} {R : ℤ → Finset ℤ} {U V : ℕ}
    (hA : ∀ a ∈ A, |a| ≤ (U:ℤ)) (hR : ∀ a ∈ A, ∀ r ∈ R a, |r| ≤ (V:ℤ))
    {h : ℤ} (hh : h ∈ nonzeroLags A R) : h.natAbs ≤ U*V := by
  obtain ⟨a,ha,r,hr,_,_,rfl⟩ := mem_nonzeroLags.mp hh
  rw [mul_comm,Int.natAbs_mul]
  exact Nat.mul_le_mul (natAbs_le_of_abs_le (hA a ha)) (natAbs_le_of_abs_le (hR a ha r hr))

theorem density_erase {α : Type*} [DecidableEq α] {A : Finset α} {H K : ℕ} (a : α)
    (hd : H ≤ K*A.card) : H-K ≤ K*(A.erase a).card := by
  by_cases ha : a ∈ A
  · rw [← A.card_erase_add_one ha,Nat.mul_add,Nat.mul_one] at hd; omega
  · rw [erase_eq_of_notMem ha]; omega

/-- Exact one-per-fiber losses; no largeness or positivity hypotheses. -/
theorem corePairs_lower {A : Finset ℤ} {R : ℤ → Finset ℤ} {H D K J : ℕ}
    (hdA : H ≤ K*A.card) (hdR : ∀ a ∈ A, D ≤ J*(R a).card) :
    (H-K)*(D-J) ≤ K*J*(corePairs A R).card := by
  have hsum : (A.erase 0).card * (D-J) ≤ J*(corePairs A R).card := calc
    _ = ∑ _a ∈ A.erase 0, (D-J) := by simp
    _ ≤ ∑ a ∈ A.erase 0, J*((R a).erase 0).card := sum_le_sum (fun a ha =>
      density_erase 0 (hdR a (mem_of_mem_erase ha)))
    _ = _ := by rw [corePairs,card_pairsOn,mul_sum]
  calc
    _ ≤ (K*(A.erase 0).card)*(D-J) := Nat.mul_le_mul_right _ (density_erase 0 hdA)
    _ = K*((A.erase 0).card*(D-J)) := Nat.mul_assoc ..
    _ ≤ K*(J*(corePairs A R).card) := Nat.mul_le_mul_left _ hsum
    _ = _ := (Nat.mul_assoc ..).symm

/-- Factor-four density loss if each scale is at least twice its own budget. -/
theorem rich_corePairs {A : Finset ℤ} {R : ℤ → Finset ℤ} {H D K J : ℕ}
    (hH : 2*K ≤ H) (hD : 2*J ≤ D)
    (hdA : H ≤ K*A.card) (hdR : ∀ a ∈ A, D ≤ J*(R a).card) :
    H*D ≤ 4*K*J*(corePairs A R).card := calc
  _ ≤ (2*(H-K))*(2*(D-J)) := Nat.mul_le_mul (by omega) (by omega)
  _ = 4*((H-K)*(D-J)) := by ring
  _ ≤ 4*(K*J*(corePairs A R).card) := Nat.mul_le_mul_left _ (corePairs_lower hdA hdR)
  _ = _ := by ring

/-- At least `HD / (8 K J dBound(UV))` distinct **nonzero** lags. If both
budgets are `K` and the widths are `H,D`, the denominator is `8 K² dBound(HD)`. -/
theorem rich_nonzeroLags {A : Finset ℤ} {R : ℤ → Finset ℤ} {H D U V K J : ℕ}
    (hH : 2*K ≤ H) (hD : 2*J ≤ D)
    (hdA : H ≤ K*A.card) (hdR : ∀ a ∈ A, D ≤ J*(R a).card)
    (hA : ∀ a ∈ A, |a| ≤ (U:ℤ)) (hR : ∀ a ∈ A, ∀ r ∈ R a, |r| ≤ (V:ℤ)) :
    H*D ≤ 8*K*J*dBound (U*V)*(nonzeroLags A R).card := calc
  _ ≤ _ := rich_corePairs hH hD hdA hdR
  _ ≤ 4*K*J*(2*dBound (U*V)*(nonzeroLags A R).card) := Nat.mul_le_mul_left _
    (corePairs_le (fun _ => abs_lags_le hA hR))
  _ = _ := by ring

/-- When the multiplier sets already exclude zero (e.g. `positiveDiffs`), no
`2J ≤ D` side condition or second zero cut is needed. -/
theorem rich_nonzeroLags_of_no_zero {A : Finset ℤ} {R : ℤ → Finset ℤ} {H D U V K J : ℕ}
    (hH : 2*K ≤ H) (hdA : H ≤ K*A.card) (hdR : ∀ a ∈ A, D ≤ J*(R a).card)
    (h0 : ∀ a ∈ A, 0 ∉ R a)
    (hA : ∀ a ∈ A, |a| ≤ (U:ℤ)) (hR : ∀ a ∈ A, ∀ r ∈ R a, |r| ≤ (V:ℤ)) :
    H*D ≤ 4*K*J*dBound (U*V)*(nonzeroLags A R).card := by
  have hsz : (A.erase 0).card*D ≤ J*(corePairs A R).card := calc
    _ = ∑ _a ∈ A.erase 0, D := by simp
    _ ≤ ∑ a ∈ A.erase 0, J*((R a).erase 0).card := sum_le_sum fun a ha => by
      rw [erase_eq_of_notMem (h0 a (mem_of_mem_erase ha))]; exact hdR a (mem_of_mem_erase ha)
    _ = _ := by rw [corePairs,card_pairsOn,mul_sum]
  have hd := density_erase 0 hdA
  calc
    _ ≤ (2*(K*(A.erase 0).card))*D := Nat.mul_le_mul_right _ (by omega)
    _ = 2*K*((A.erase 0).card*D) := by ring
    _ ≤ 2*K*(J*(corePairs A R).card) := Nat.mul_le_mul_left _ hsz
    _ ≤ 2*K*(J*(2*dBound (U*V)*(nonzeroLags A R).card)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (corePairs_le (fun _ => abs_lags_le hA hR)))
    _ = _ := by ring

/-- Decorated form: a joint witness (or any predicate on the original pair and lag)
is taken from *one and the same* surviving preimage. -/
theorem witnesses_on_lags {A : Finset ℤ} {R : ℤ → Finset ℤ} {P : ℤ → ℤ → ℤ → Prop}
    (hit : ∀ a ∈ A, ∀ r ∈ R a, P a r (r*a)) {h : ℤ} (hh : h ∈ nonzeroLags A R) :
    ∃ a ∈ A, ∃ r ∈ R a, a ≠ 0 ∧ r ≠ 0 ∧ r*a = h ∧ P a r h := by
  obtain ⟨a,ha,r,hr,h₁,h₂,rfl⟩ := mem_nonzeroLags.mp hh
  exact ⟨a,ha,r,hr,h₁,h₂,rfl,hit a ha r hr⟩

/-- Ordered positive core, with exactly one preferred orientation per unordered pair. -/
def descending (S : Finset ℕ) : Finset (ℕ × ℕ) := S.offDiag.filter fun p => p.2 < p.1

@[simp] theorem mem_descending {S : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ descending S ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.2 < p.1 := by
  simp only [descending,mem_filter,mem_offDiag]; grind

def squareLag (p : ℕ × ℕ) : ℤ := sqZ p.1 - sqZ p.2

def positiveDiffs (S : Finset ℕ) : Finset ℤ := (descending S).image squareLag

@[simp] theorem mem_positiveDiffs {S : Finset ℕ} {r : ℤ} :
    r ∈ positiveDiffs S ↔ ∃ n ∈ S, ∃ m ∈ S, m < n ∧ sqZ n - sqZ m = r := by
  simp only [positiveDiffs,mem_image,Prod.exists,mem_descending,squareLag]; grind

theorem positiveDiffs_subset (S : Finset ℕ) : positiveDiffs S ⊆ squareDiffs S := by
  intro r hr; obtain ⟨n,hn,m,hm,_,he⟩ := mem_positiveDiffs.mp hr
  exact mem_squareDiffs.mpr ⟨n,hn,m,hm,he⟩

theorem pos_of_mem_positiveDiffs {S : Finset ℕ} {r : ℤ} (hr : r ∈ positiveDiffs S) : 0 < r := by
  obtain ⟨n,_,m,_,hlt,rfl⟩ := mem_positiveDiffs.mp hr
  exact sub_pos.mpr (by unfold sqZ; exact_mod_cast Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0))

/-- Tight pointwise fiber bound `τ(|r|)` in the positive orientation, via
`(n-m,n+m)`. The parity restrictions on a possible factorization need not be counted. -/
theorem square_fiber_le (S : Finset ℕ) {r : ℤ} (hr : r ≠ 0) :
    ((descending S).filter (fun p => squareLag p = r)).card ≤ r.natAbs.divisors.card := by
  rw [← card_map (f := (⟨fun d => (d,r.natAbs / d),fun _ _ h => congrArg Prod.fst h⟩ : ℕ ↪ ℕ × ℕ)),
    Nat.map_div_right_divisors]
  let f (p : ℕ × ℕ) := (p.1 - p.2,p.1 + p.2)
  apply card_le_card_of_injOn f
  · rintro ⟨n,m⟩ hp
    have hlt : m < n := (mem_descending.mp (mem_filter.mp hp).1).2.2
    have he : sqZ n - sqZ m = r := (mem_filter.mp hp).2
    have he' : (((n-m)*(n+m) : ℕ):ℤ) = r := by
      rw [Nat.cast_mul,Nat.cast_sub hlt.le,Nat.cast_add,← he]; unfold sqZ; ring
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨by simpa only [Int.natAbs_natCast] using congrArg Int.natAbs he',
      Int.natAbs_ne_zero.mpr hr⟩
  · rintro ⟨n,m⟩ hp ⟨u,v⟩ hq he
    have h₁ : n-m=u-v := congrArg Prod.fst he
    have h₂ : n+m=u+v := congrArg Prod.snd he
    have : m < n := (mem_descending.mp (mem_filter.mp hp).1).2.2
    have : v < u := (mem_descending.mp (mem_filter.mp hq).1).2.2
    exact Prod.ext (by omega) (by omega)

/-- Only the diagonal `n=m` is lost before orientation. -/
theorem card_descending_twice (S : Finset ℕ) :
    2*(descending S).card = S.card*(S.card-1) := by
  let E := S.offDiag.filter (fun p => ¬p.2 < p.1)
  have eqc : (descending S).card = E.card := le_antisymm
    (card_le_card_of_injOn Prod.swap (fun ⟨n,m⟩ h => by
      obtain ⟨hn,hm,hlt⟩ := mem_descending.mp h
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hm,hn,hlt.ne⟩,not_lt_of_ge hlt.le⟩)
      Prod.swap_injective.injOn)
    (card_le_card_of_injOn Prod.swap (fun ⟨n,m⟩ h => by
      obtain ⟨hs,he⟩ := mem_filter.mp h
      obtain ⟨hn,hm,hne⟩ := mem_offDiag.mp hs
      exact mem_descending.mpr ⟨hm,hn,by dsimp at *; omega⟩) Prod.swap_injective.injOn)
  have hc := S.offDiag.card_filter_add_card_filter_not (fun p => p.2 < p.1)
  change (descending S).card + E.card = _ at hc
  rw [← eqc,← two_mul,offDiag_card] at hc
  simpa only [Nat.mul_sub,Nat.mul_one] using hc

/-- Density-independent bound on positive distinct square differences, including tiny sets. -/
theorem positiveDiffs_count {M : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc M (2*M)) :
    S.card*(S.card-1) ≤ 2*dBound (4*M^2)*(positiveDiffs S).card := by
  have hcap : (descending S).card ≤ dBound (4*M^2)*(positiveDiffs S).card := by
    apply card_le_mul_card_image _ _
    intro r hr
    have hpos := pos_of_mem_positiveDiffs hr
    have hN := abs_of_mem_squareDiffs hs (positiveDiffs_subset _ hr)
    apply (square_fiber_le S hpos.ne').trans (tau_le_dBound (Int.natAbs_pos.mpr hpos.ne') _)
    exact natAbs_le_of_abs_le (by simpa using hN)
  rw [← card_descending_twice]
  exact (Nat.mul_le_mul_left 2 hcap).trans_eq (by ring)

/-- `M² / (4K² dBound(4M²))` distinct strictly positive multipliers, with
`m<n` witnesses in the original `S` (see `mem_positiveDiffs`). -/
theorem rich_positiveDiffs {M K : ℕ} {S : Finset ℕ} (hM : 2*K ≤ M)
    (hs : S ⊆ Icc M (2*M)) (hd : M ≤ K*S.card) :
    M^2 ≤ 4*K^2*dBound (4*M^2)*(positiveDiffs S).card := by
  have hd' : M-K ≤ K*(S.card-1) := by rw [Nat.mul_sub,Nat.mul_one]; omega
  calc
    _ ≤ M*(2*(M-K)) := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ (K*S.card)*(2*(K*(S.card-1))) := Nat.mul_le_mul hd (Nat.mul_le_mul_left _ hd')
    _ = (2*K^2)*(S.card*(S.card-1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (positiveDiffs_count hs)
    _ = _ := by ring

end Erdos773.RayLag
