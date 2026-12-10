import Submission.InvBase

/-!
# Charging poor common-neighbor sets

Mark each vertex of a common-neighbor set `S` belonging to some poor `k`-subset
of `S`. The unmarked residue is rich, so has at most `r` vertices. On an
exceptional pair even a residue of size `r` cannot account for all of `S`.
Thus the marked vertices pay for `S` with multiplicity at most `r+1`.

For each marked root, either there is a low partner (on low endpoints this
charges an ordered low/low square), or the remaining vertices of its poor set
belong to the root's mate list. For the latter charge one chooses the first
endpoint, the root, and the rest of the poor set *before* the second endpoint:
there are fewer than `b` choices for that endpoint in `U`.
-/

namespace Inv713
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V]

private def poorCommon (G : SimpleGraph V) (U T : Finset V) : Finset V :=
  U.filter fun w ↦ ∀ x ∈ T, G.Adj x w

private def poorRoots (G : SimpleGraph V) (U : Finset V) (b k : ℕ) (S : Finset V) : Finset V :=
  S.filter fun x ↦ ∃ T ∈ S.powersetCard k, x ∈ T ∧ (poorCommon G U T).card < b

/-- Excluding rich sets of size exactly `r+1` also excludes every larger rich set. -/
theorem rich_card_le_of_no_succ (G : SimpleGraph V) (U : Finset V) (b k r : ℕ)
    (hno : ∀ Q : Finset V, Q.card = r + 1 → ¬rich G U b k Q)
    {S : Finset V} (hS : rich G U b k S) : S.card ≤ r := by
  by_contra! h
  obtain ⟨Q, hQS, hQ⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  exact hno Q hQ (fun T hT ↦ hS T (powersetCard_mono hQS hT))

private theorem poor_residue_rich (G : SimpleGraph V) (U S : Finset V) (b k : ℕ)
    (hk : 0 < k) : rich G U b k (S \ poorRoots G U b k S) := by
  intro T hT
  by_contra hn
  have hp : (poorCommon G U T).card < b := lt_of_not_ge hn
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by rwa [hcard])
  obtain ⟨hxS, hxr⟩ := mem_sdiff.mp (hsub hx)
  exact hxr (mem_filter.mpr ⟨hxS, T, powersetCard_mono sdiff_subset hT, hx, hp⟩)

private theorem poor_card_le_roots (G : SimpleGraph V) (U S : Finset V) (r b k : ℕ)
    (hk : 0 < k) (hno : ∀ Q : Finset V, Q.card = r + 1 → ¬rich G U b k Q)
    (he : r < S.card ∨ (S.card = r ∧ ¬rich G U b k S)) :
    S.card ≤ (r + 1) * (poorRoots G U b k S).card := by
  let R := poorRoots G U b k S
  have hr : rich G U b k (S \ R) := poor_residue_rich G U S b k hk
  have hs := rich_card_le_of_no_succ G U b k r hno hr
  have hpos : 0 < R.card := by
    by_contra! h
    have hem : R = ∅ := card_eq_zero.mp (by omega)
    rw [hem, sdiff_empty] at hs hr
    rcases he with hlt | ⟨_, hn⟩
    · exact (not_lt_of_ge hs) hlt
    · exact hn hr
  have hsub : R ⊆ S := filter_subset _ _
  calc
    S.card = (S \ R).card + R.card := (card_sdiff_add_card_eq_card hsub).symm
    _ ≤ r * R.card + R.card := Nat.add_le_add_right (hs.trans (Nat.le_mul_of_pos_right r hpos)) _
    _ = (r + 1) * R.card := by rw [Nat.add_mul, one_mul]

private def poorLowPartners (G : SimpleGraph V) (L : ℕ) (S : Finset V) (x : V) : Finset V :=
  S.filter fun z ↦ z ≠ x ∧ cd G x z < L

/-- Leaf sets of poor stars at `x`, with leaves drawn from a single mate list.
Highness between two leaves is not needed. -/
private def poorStars (G : SimpleGraph V) (U : Finset V) (L k b : ℕ) (x v : V) :
    Finset (Finset V) :=
  ((mates G L x v).powersetCard (k - 1)).filter fun A ↦ (poorCommon G U (insert x A)).card < b

private def poorStarAt (G : SimpleGraph V) (U : Finset V) (L k b : ℕ) (x v w : V) : ℕ :=
  ∑ A ∈ poorStars G U L k b x v, if w ∈ poorCommon G U (insert x A) then 1 else 0

private def poorStarCharge (G : SimpleGraph V) (U : Finset V) (L k b : ℕ) (v w : V) : ℕ :=
  ∑ x ∈ nb G v, poorStarAt G U L k b x v w

private def poorLowCharge (G : SimpleGraph V) (L : ℕ) (v w : V) : ℕ :=
  if v ≠ w ∧ cd G v w < L then ∑ x ∈ co G v w, (poorLowPartners G L (co G v w) x).card else 0

private theorem poor_root_charge (G : SimpleGraph V) (U : Finset V) (L k b : ℕ)
    {v w x : V} (hw : w ∈ U) (hx : x ∈ poorRoots G U b k (co G v w)) :
    1 ≤ (poorLowPartners G L (co G v w) x).card + poorStarAt G U L k b x v w := by
  obtain ⟨_, T, hT, hxT, hpoor⟩ := mem_filter.mp hx
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hT
  by_cases hlo : (poorLowPartners G L (co G v w) x).Nonempty
  · have hp := card_pos.mpr hlo
    omega
  · have hmates : T.erase x ⊆ mates G L x v := by
      intro z hz
      obtain ⟨hzx, hzT⟩ := mem_erase.mp hz
      have hzS := hsub hzT
      refine mem_filter.mpr ⟨inter_subset_left hzS, hzx.symm, le_of_not_gt ?_⟩
      intro hlt
      exact hlo ⟨z, mem_filter.mpr ⟨hzS, hzx, hlt⟩⟩
    have hstar : T.erase x ∈ poorStars G U L k b x v := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hmates, ?_⟩, ?_⟩
      · rw [card_erase_of_mem hxT, hcard]
      · rwa [insert_erase hxT]
    have hwT : w ∈ poorCommon G U (insert x (T.erase x)) := by
      rw [insert_erase hxT]
      exact mem_filter.mpr ⟨hw, fun z hz ↦ ((mem_co ..).mp (hsub hz)).2.symm⟩
    have hs : 1 ≤ poorStarAt G U L k b x v w := by
      have hh := single_le_sum (f := fun A : Finset V ↦ if w ∈ poorCommon G U (insert x A) then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) hstar
      simpa only [if_pos hwT, poorStarAt] using hh
    omega

private theorem poor_roots_le_charges (G : SimpleGraph V) (U : Finset V) (L k b : ℕ)
    {v w : V} (hw : w ∈ U) (hlo : v ≠ w ∧ cd G v w < L) :
    (poorRoots G U b k (co G v w)).card ≤ poorLowCharge G L v w + poorStarCharge G U L k b v w := by
  let S := co G v w
  let R := poorRoots G U b k S
  have hRS : R ⊆ S := filter_subset _ _
  have hSv : S ⊆ nb G v := inter_subset_left
  rw [poorLowCharge, if_pos hlo]
  calc
    R.card = ∑ _x ∈ R, 1 := card_eq_sum_ones R
    _ ≤ ∑ x ∈ R, ((poorLowPartners G L S x).card + poorStarAt G U L k b x v w) :=
      sum_le_sum fun _ hx ↦ poor_root_charge G U L k b hw hx
    _ ≤ ∑ x ∈ S, ((poorLowPartners G L S x).card + poorStarAt G U L k b x v w) :=
      sum_le_sum_of_subset hRS
    _ = (∑ x ∈ S, (poorLowPartners G L S x).card) + ∑ x ∈ S, poorStarAt G U L k b x v w :=
      sum_add_distrib
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset (f := fun x ↦ poorStarAt G U L k b x v w) hSv) _

/-- The outer diagonal in `lowSquares` is the ordered pair of endpoints;
no change of square orientation or multiplicity estimate is needed. -/
private theorem poor_low_sum (G : SimpleGraph V) (L : ℕ) :
    (∑ v, ∑ w, poorLowCharge G L v w) = lowSquares G L := rfl

private theorem poor_starAt_sum_le (G : SimpleGraph V) (U : Finset V) (L k b K : ℕ)
    (hK : ∀ x v, G.Adj x v → h G L x v ≤ K) {x v : V} (hxv : G.Adj x v) :
    (∑ w, poorStarAt G U L k b x v w) ≤ K^(k-1) * b := by
  have hcount : (poorStars G U L k b x v).card ≤ K^(k-1) := by
    calc
      _ ≤ ((mates G L x v).powersetCard (k - 1)).card := card_le_card (filter_subset _ _)
      _ = (h G L x v).choose (k - 1) := card_powersetCard _ _
      _ ≤ (h G L x v)^(k-1) := Nat.choose_le_pow _ _
      _ ≤ _ := Nat.pow_le_pow_left (hK x v hxv) _
  calc
    _ = ∑ A ∈ poorStars G U L k b x v, ∑ w, if w ∈ poorCommon G U (insert x A) then 1 else 0 :=
      sum_comm
    _ ≤ ∑ _A ∈ poorStars G U L k b x v, b := by
      refine sum_le_sum fun A hA ↦ ?_
      rw [← card_eq_sum_ite (subset_univ (poorCommon G U (insert x A)))]
      exact (mem_filter.mp hA).2.le
    _ = (poorStars G U L k b x v).card * b := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

/-- Choose an ordered graph incidence first, its leaves second, and the
other common neighbor last. The first choice costs precisely `mass G`. -/
private theorem poor_star_sum_le (G : SimpleGraph V) (U : Finset V) (L k b K : ℕ)
    (hK : ∀ x v, G.Adj x v → h G L x v ≤ K) :
    (∑ v, ∑ w, poorStarCharge G U L k b v w) ≤ mass G * K^(k-1) * b := by
  calc
    _ = ∑ v, ∑ x ∈ nb G v, ∑ w, poorStarAt G U L k b x v w := sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ ∑ v, ∑ _x ∈ nb G v, K^(k-1) * b := sum_le_sum fun v _ ↦ sum_le_sum fun x hx ↦
      poor_starAt_sum_le G U L k b K hK ((mem_nb ..).mp hx).symm
    _ = _ := by simp [mass, sum_mul, Nat.mul_assoc]

/-- The total codegree of the distinct exceptional pairs in `U × U`.

The coefficient of the high-endpoint contribution is one, and the uniform
constant on the remaining error terms is `r+1`. No disjointness of rich
`r`-sets is required for this estimate. -/
theorem poor_badMass_le (G : SimpleGraph V) (U : Finset V) (L r k b K : ℕ)
    (hk : 0 < k) (hK : ∀ x v, G.Adj x v → h G L x v ≤ K)
    (hno : ∀ S : Finset V, S.card = r + 1 → ¬rich G U b k S) :
    badMass G U (fun v w ↦ r < cd G v w ∨ (cd G v w = r ∧ ¬rich G U b k (co G v w))) ≤
      heavySum G L + (r + 1) * (lowSquares G L + mass G * K^(k-1) * b) := by
  let E (v w : V) := r < cd G v w ∨ (cd G v w = r ∧ ¬rich G U b k (co G v w))
  let H (v w : V) := if hi G L v w then cd G v w else 0
  let F (v w : V) := H v w + (r + 1) * (poorLowCharge G L v w + poorStarCharge G U L k b v w)
  have pointwise (v w : V) (hw : w ∈ U) : (if v ≠ w ∧ E v w then cd G v w else 0) ≤ F v w := by
    by_cases he : v ≠ w ∧ E v w
    · rw [if_pos he]
      by_cases hhi : hi G L v w
      · simp [F, H, hhi]
      · have hlo : v ≠ w ∧ cd G v w < L := ⟨he.1, lt_of_not_ge fun hl ↦ hhi ⟨he.1, hl⟩⟩
        simp only [F, H, if_neg hhi, zero_add]
        exact (poor_card_le_roots G U (co G v w) r b k hk hno he.2).trans
          (Nat.mul_le_mul_left _ (poor_roots_le_charges G U L k b hw hlo))
    · simp [he]
  calc
    badMass G U E ≤ ∑ v ∈ U, ∑ w ∈ U, F v w := by
      unfold badMass
      refine sum_le_sum fun v _ ↦ sum_le_sum fun w hw ↦ ?_
      by_cases he : v ≠ w ∧ E v w <;> simpa only [he, if_true, if_false] using pointwise v w hw
    _ ≤ ∑ v ∈ U, ∑ w, F v w := sum_le_sum fun _ _ ↦ sum_le_sum_of_subset (subset_univ U)
    _ ≤ ∑ v, ∑ w, F v w := sum_le_sum_of_subset (subset_univ U)
    _ = heavySum G L + (r + 1) * (lowSquares G L + ∑ v, ∑ w, poorStarCharge G U L k b v w) := by
      rw [← poor_low_sum]
      simp only [F, H, heavySum, Nat.mul_add, sum_add_distrib, mul_sum]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (poor_star_sum_le G U L k b K hK) _)) _

/-- The strict-excess part used in the tilted estimate is controlled by the same bound. -/
theorem poor_excessMass_le (G : SimpleGraph V) (U : Finset V) (L r k b K : ℕ)
    (hk : 0 < k) (hK : ∀ x v, G.Adj x v → h G L x v ≤ K)
    (hno : ∀ S : Finset V, S.card = r + 1 → ¬rich G U b k S) :
    badMass G U (fun v w ↦ r < cd G v w) ≤
      heavySum G L + (r + 1) * (lowSquares G L + mass G * K^(k-1) * b) := by
  refine le_trans ?_ (poor_badMass_le G U L r k b K hk hK hno)
  unfold badMass
  refine sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ ?_
  by_cases he : v ≠ w ∧ r < cd G v w
  · rw [if_pos he, if_pos ⟨he.1, Or.inl he.2⟩]
  · simp [he]

end
end Inv713
