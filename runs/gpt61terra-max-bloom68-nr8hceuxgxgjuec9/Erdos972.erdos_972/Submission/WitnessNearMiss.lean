import Submission.PrimeRatioDensity
import Submission.WitnessScaleRigidity

/-!
# Dense good slopes with non-transferring close prime witnesses

The theorem in this file is an unconditional Baire-category result using the
actual primes.  It does not construct an exceptional irrational slope.
-/

noncomputable section

namespace Erdos972.WitnessNearMiss

open Erdos972.ClosedSlopes Erdos972.GenericSlopes

/-- Slopes immediately to the left of the lower endpoint of some prime
window with input beyond the cutoff. -/
def lowerNear (ε : ℕ → ℝ) (N : ℕ) : Set ℝ :=
  ⋃ p : ℕ, ⋃ _hp : p.Prime, ⋃ _hN : N < p,
    ⋃ q : ℕ, ⋃ _hq : q.Prime,
      Set.Ioo ((q : ℝ) / p - ε p / p) ((q : ℝ) / p)

def lowerNearRel (ε : ℕ → ℝ) (N : ℕ) : Set Slope :=
  ((↑) : Slope → ℝ) ⁻¹' lowerNear ε N

theorem lowerNear_isOpen (ε : ℕ → ℝ) (N : ℕ) : IsOpen (lowerNear ε N) := by
  unfold lowerNear
  exact isOpen_iUnion fun p => isOpen_iUnion fun _hp => isOpen_iUnion fun _hN =>
    isOpen_iUnion fun q => isOpen_iUnion fun _hq => isOpen_Ioo

theorem lowerNearRel_isOpen (ε : ℕ → ℝ) (N : ℕ) : IsOpen (lowerNearRel ε N) :=
  (lowerNear_isOpen ε N).preimage continuous_subtype_val

theorem mem_lowerNear_iff (ε : ℕ → ℝ) (N : ℕ) (α : ℝ) :
    α ∈ lowerNear ε N ↔ ∃ p q : ℕ, p.Prime ∧ N < p ∧ q.Prime ∧
      (q : ℝ) / p - ε p / p < α ∧ α < (q : ℝ) / p := by
  simp only [lowerNear, Set.mem_iUnion, Set.mem_Ioo]
  constructor
  · rintro ⟨p, hp, hn, q, hq, hlo, hhi⟩
    exact ⟨p, q, hp, hn, hq, hlo, hhi⟩
  · rintro ⟨p, q, hp, hn, hq, hlo, hhi⟩
    exact ⟨p, hp, hn, q, hq, hlo, hhi⟩

theorem lowerNear_meets_interval (ε : ℕ → ℝ) (hε : ∀ p, 0 < ε p)
    (N : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ x ∈ lowerNear ε N, a < x ∧ x < b := by
  obtain ⟨p, q, hp, hpN, hq, hrlo, hrhi⟩ := primeRatioDense N a b ha hab
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdiv : 0 < ε p / (p : ℝ) := div_pos (hε p) hp0
  let r : ℝ := (q : ℝ) / (p : ℝ)
  let x : ℝ := (max a (r - ε p / (p : ℝ)) + r) / 2
  have hm : max a (r - ε p / (p : ℝ)) < r := by
    apply max_lt
    · exact hrlo
    · linarith
  have hxlo : r - ε p / (p : ℝ) < x := by
    have := le_max_right a (r - ε p / (p : ℝ))
    dsimp [x]
    linarith
  have hxhi : x < r := by dsimp [x]; linarith
  have hxa : a < x := by
    have := le_max_left a (r - ε p / (p : ℝ))
    dsimp [x]
    linarith
  refine ⟨x, (mem_lowerNear_iff ε N x).2 ⟨p, q, hp, hpN, hq, hxlo, hxhi⟩,
    hxa, ?_⟩
  exact hxhi.trans hrhi

/-- Restricting interval density to the open slope domain. -/
private theorem dense_restriction_of_between {s : Set ℝ}
    (h : ∀ a b : ℝ, 1 ≤ a → a < b → ∃ x ∈ s, a < x ∧ x < b) :
    Dense (((↑) : Slope → ℝ) ⁻¹' s) := by
  have hd : Dense (s ∪ Set.Iio (1 : ℝ)) := by
    apply dense_of_exists_between
    intro a b hab
    by_cases ha : a < 1
    · let t : ℝ := min b 1
      have hat : a < t := lt_min hab ha
      have hmidlo : a < (a + t) / 2 := by linarith
      have hmidhi : (a + t) / 2 < t := by linarith
      refine ⟨(a + t) / 2, ?_, hmidlo, ?_⟩
      · exact Or.inr (lt_of_lt_of_le hmidhi (min_le_right b 1))
      · exact lt_of_lt_of_le hmidhi (min_le_left b 1)
    · obtain ⟨x, hx, hlo, hhi⟩ := h a b (not_lt.1 ha) hab
      exact ⟨x, Or.inl hx, hlo, hhi⟩
  have hd' : Dense (((↑) : Slope → ℝ) ⁻¹' (s ∪ Set.Iio (1 : ℝ))) :=
    hd.preimage (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).isOpenMap_subtype_val
  apply hd'.mono
  intro α hα
  change (α : ℝ) ∈ s ∪ Set.Iio (1 : ℝ) at hα
  rcases hα with hs | hl
  · exact hs
  · have hα1 : (1 : ℝ) < α := α.property
    exact (not_lt_of_ge hα1.le hl).elim

theorem lowerNearRel_dense (ε : ℕ → ℝ) (hε : ∀ p, 0 < ε p) (N : ℕ) :
    Dense (lowerNearRel ε N) :=
  dense_restriction_of_between (fun _ _ ha hab => lowerNear_meets_interval ε hε N ha hab)

/-- A dense Gδ of irrational good slopes lying just outside infinitely many
prime windows at any prescribed positive scale. -/
def goodNearSlopes (ε : ℕ → ℝ) : Set Slope :=
  irrationalGoodSlopesRel ∩ ⋂ N : ℕ, lowerNearRel ε N

theorem goodNearSlopes_isGδ (ε : ℕ → ℝ) : IsGδ (goodNearSlopes ε) := by
  exact irrationalGoodSlopesRel_isGδ.inter (IsGδ.iInter_of_isOpen (lowerNearRel_isOpen ε))

theorem goodNearSlopes_dense (ε : ℕ → ℝ) (hε : ∀ p, 0 < ε p) :
    Dense (goodNearSlopes ε) := by
  let : BaireSpace Slope := (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).baireSpace
  have hi : IsGδ (⋂ N : ℕ, lowerNearRel ε N) :=
    IsGδ.iInter_of_isOpen (lowerNearRel_isOpen ε)
  have hd : Dense (⋂ N : ℕ, lowerNearRel ε N) :=
    dense_iInter_of_isOpen_nat (lowerNearRel_isOpen ε) (lowerNearRel_dense ε hε)
  exact (irrationalGoodSlopesRel_dense primeRatioDense).inter_of_Gδ
    irrationalGoodSlopesRel_isGδ hi hd

/-- A slope just to the left of a prime-window lower endpoint has an even
composite output at that same large prime input. -/
theorem lowerNear_nontransfer {α ε : ℝ} (hα : 1 < α) (hε : ε ≤ 1)
    {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hq : q.Prime)
    (hlo : (q : ℝ) / p - ε / p < α) (hhi : α < (q : ℝ) / p) :
    p ∉ primeSet α := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlow' : ((q : ℝ) - ε) / (p : ℝ) < α := by
    convert hlo using 1; ring
  have hprodlo : (q : ℝ) - ε < α * (p : ℝ) := (div_lt_iff₀ hp0).1 hlow'
  have hprodhi : α * (p : ℝ) < (q : ℝ) := (lt_div_iff₀ hp0).1 hhi
  have hpqR : (p : ℝ) < q := by nlinarith
  have hpq : p < q := by exact_mod_cast hpqR
  have hq1 : 1 ≤ q := by omega
  have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq1, Nat.cast_one]
  have hfloor : ⌊α * (p : ℝ)⌋₊ = q - 1 := by
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ α * (p : ℝ))).2
    rw [hcast]
    constructor <;> linarith
  have hqodd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by omega)
  intro hmem
  have hqpred : (q - 1).Prime := by simpa only [hfloor] using hmem.2
  rcases hqpred.eq_two_or_odd with htwo | hodd <;> omega

/-- Density lets us choose an irrational, infinitely-good slope inside the
adjacent prime window, at the same prescribed scale. -/
theorem lowerNear_exists_good_witness {α ε : ℝ} (hα : 1 < α)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlo : (q : ℝ) / p - ε / p < α) (hhi : α < (q : ℝ) / p) :
    ∃ β : ℝ, 1 < β ∧ Irrational β ∧ (primeSet β).Infinite ∧
      p ∈ primeSet β ∧ |β - α| < ε / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  let r : ℝ := (q : ℝ) / (p : ℝ)
  let s : ℝ := min (((q : ℝ) + 1) / (p : ℝ)) (α + ε / (p : ℝ))
  have hrs : r < s := by
    dsimp [s, r]
    apply lt_min
    · exact div_lt_div_of_pos_right (by linarith) hp0
    · linarith
  have hr1 : 1 < r := hα.trans hhi
  let U : Set Slope := ((↑) : Slope → ℝ) ⁻¹' Set.Ioo r s
  have hUopen : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  have hmid1 : 1 < (r + s) / 2 := by linarith
  have hmidlo : r < (r + s) / 2 := by linarith
  have hmidhi : (r + s) / 2 < s := by linarith
  have hUne : U.Nonempty := ⟨⟨(r + s) / 2, hmid1⟩, hmidlo, hmidhi⟩
  obtain ⟨β, hβU, hβgood⟩ :=
    (irrationalGoodSlopesRel_dense primeRatioDense).inter_open_nonempty U hUopen hUne
  change r < (β : ℝ) ∧ (β : ℝ) < s at hβU
  have hβright : (β : ℝ) < ((q : ℝ) + 1) / (p : ℝ) :=
    hβU.2.trans_le (min_le_left _ _)
  have hβα : α < (β : ℝ) := hhi.trans hβU.1
  have hβclose : (β : ℝ) < α + ε / (p : ℝ) :=
    hβU.2.trans_le (min_le_right _ _)
  refine ⟨β, β.property, hβgood.1, hβgood.2,
    prime_of_window hp hq hβU.1 hβright, ?_⟩
  rw [abs_of_pos (sub_pos.mpr hβα)]
  linarith

/-- Every member of the dense Gδ `goodNearSlopes ε` has arbitrarily large
actual prime inputs that witness nearby irrational good slopes but **not**
the member itself.  The error is coupled to that same prime input. -/
theorem goodNearSlopes_has_nontransfer (ε : ℕ → ℝ)
    (hεle : ∀ p, ε p ≤ 1) {α : Slope} (hα : α ∈ goodNearSlopes ε) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p ∉ primeSet (α : ℝ) ∧
      ∃ β : ℝ, 1 < β ∧ Irrational β ∧ (primeSet β).Infinite ∧
        p ∈ primeSet β ∧ |β - (α : ℝ)| < ε p / p := by
  have hn : α ∈ lowerNearRel ε (max N 5) := (Set.mem_iInter.mp hα.2) _
  change (α : ℝ) ∈ lowerNear ε (max N 5) at hn
  obtain ⟨p, q, hp, hpN, hq, hlo, hhi⟩ := (mem_lowerNear_iff ε _ _).1 hn
  have hpN' : N < p := (le_max_left N 5).trans_lt hpN
  have hp5 : 5 < p := (le_max_right N 5).trans_lt hpN
  have hfail := lowerNear_nontransfer α.property (hεle p) hp hp5 hq hlo hhi
  obtain ⟨β, hβ1, hβirr, hβgood, hβp, hβclose⟩ :=
    lowerNear_exists_good_witness α.property hp hq hlo hhi
  exact ⟨p, hpN', hp, hfail, β, hβ1, hβirr, hβgood, hβp, hβclose⟩

/-- For a fixed irrational target, a prime input is a target witness if and
only if the target output is odd and there is a good nearby slope with that
same prime witness.  The tolerance may be any positive value at most `1/p`. -/
theorem target_witness_iff_odd_good_approx {α : ℝ} (hα : 1 < α)
    (hirr : Irrational α) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ 1) :
    p ∈ primeSet α ↔ ⌊α * (p : ℝ)⌋₊ % 2 = 1 ∧
      ∃ β : ℝ, 1 < β ∧ Irrational β ∧ (primeSet β).Infinite ∧
        p ∈ primeSet β ∧ |β - α| < δ / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  constructor
  · intro hmem
    let q : ℕ := ⌊α * (p : ℝ)⌋₊
    have hqprime : q.Prime := hmem.2
    have hpq : p ≤ q := by
      apply Nat.le_floor
      nlinarith
    have hqodd : q % 2 = 1 := hqprime.eq_two_or_odd.resolve_left (by omega)
    have hαprod : 0 ≤ α * (p : ℝ) := by positivity
    have hf := (Nat.floor_eq_iff hαprod).1 (rfl : ⌊α * (p : ℝ)⌋₊ = q)
    have hne : α * (p : ℝ) ≠ (q : ℝ) := (hirr.mul_natCast hp.ne_zero).ne_nat q
    have hstrict : (q : ℝ) < α * (p : ℝ) := lt_of_le_of_ne hf.1 hne.symm
    let r : ℝ := (q : ℝ) / (p : ℝ)
    let s : ℝ := ((q : ℝ) + 1) / (p : ℝ)
    have hrα : r < α := (div_lt_iff₀ hp0).2 hstrict
    have hαs : α < s := (lt_div_iff₀ hp0).2 hf.2
    have hδp : 0 < δ / (p : ℝ) := div_pos hδ hp0
    let lo : ℝ := max r (α - δ / (p : ℝ))
    let hi : ℝ := min s (α + δ / (p : ℝ))
    have hlo : lo < α := by dsimp [lo]; exact max_lt hrα (by linarith)
    have hhi : α < hi := by dsimp [hi]; exact lt_min hαs (by linarith)
    let U : Set Slope := ((↑) : Slope → ℝ) ⁻¹' Set.Ioo lo hi
    have hUopen : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
    have hUne : U.Nonempty := ⟨⟨α, hα⟩, hlo, hhi⟩
    obtain ⟨β, hβU, hβgood⟩ :=
      (irrationalGoodSlopesRel_dense primeRatioDense).inter_open_nonempty U hUopen hUne
    change lo < (β : ℝ) ∧ (β : ℝ) < hi at hβU
    have hβlo : r < (β : ℝ) := (le_max_left _ _).trans_lt hβU.1
    have hβhi : (β : ℝ) < s := hβU.2.trans_le (min_le_left _ _)
    have hβnearLo : α - δ / (p : ℝ) < (β : ℝ) :=
      (le_max_right _ _).trans_lt hβU.1
    have hβnearHi : (β : ℝ) < α + δ / (p : ℝ) :=
      hβU.2.trans_le (min_le_right _ _)
    have hβnear : |(β : ℝ) - α| < δ / (p : ℝ) := by
      apply abs_lt.2
      constructor <;> linarith
    refine ⟨hqodd, β, β.property, hβgood.1, hβgood.2, ?_, hβnear⟩
    exact prime_of_window hp hqprime hβlo hβhi
  · rintro ⟨hodd, β, hβ, _, _, hβp, hβnear⟩
    have hnear : |β - α| < 1 / (p : ℝ) :=
      hβnear.trans_le (div_le_div_of_nonneg_right hδle hp0.le)
    exact Erdos972.WitnessScaleRigidity.nearby_odd_output_transfer
      hα hβ hp hp5 hnear hodd hβp

/-- Quantified version of the exact fixed-slope obstruction. -/
theorem infinite_iff_odd_good_approximants {α : ℝ} (hα : 1 < α)
    (hirr : Irrational α) (ε : ℕ → ℝ) (hεpos : ∀ p, 0 < ε p)
    (hεle : ∀ p, ε p ≤ 1) :
    (primeSet α).Infinite ↔ ∀ N : ℕ, ∃ p : ℕ,
      N < p ∧ 5 ≤ p ∧ p.Prime ∧ ⌊α * (p : ℝ)⌋₊ % 2 = 1 ∧
      ∃ β : ℝ, 1 < β ∧ Irrational β ∧ (primeSet β).Infinite ∧
        p ∈ primeSet β ∧ |β - α| < ε p / p := by
  constructor
  · intro hinf N
    obtain ⟨p, hmem, hpN⟩ := (Set.infinite_iff_exists_gt.1 hinf) (max N 5)
    have hp5 : 5 ≤ p := (le_max_right N 5).trans (le_of_lt hpN)
    have hpN' : N < p := (le_max_left N 5).trans_lt hpN
    obtain ⟨hodd, β, hβ, hβirr, hβgood, hβp, hnear⟩ :=
      (target_witness_iff_odd_good_approx hα hirr hmem.1 hp5
        (hεpos p) (hεle p)).1 hmem
    exact ⟨p, hpN', hp5, hmem.1, hodd, β, hβ, hβirr, hβgood, hβp, hnear⟩
  · intro h
    apply Set.infinite_iff_exists_gt.2
    intro N
    obtain ⟨p, hpN, hp5, hp, hodd, β, hβ, hβirr, hβgood, hβp, hnear⟩ := h N
    have hmem : p ∈ primeSet α :=
      (target_witness_iff_odd_good_approx hα hirr hp hp5 (hεpos p) (hεle p)).2
        ⟨hodd, β, hβ, hβirr, hβgood, hβp, hnear⟩
    exact ⟨p, hmem, hpN⟩

/-- The unconditionally dense Gδ set is made entirely of irrational good
slopes, but each has arbitrarily accurate non-transferring prime witnesses. -/
theorem dense_Gδ_good_with_nontransfers (ε : ℕ → ℝ)
    (hεpos : ∀ p, 0 < ε p) (hεle : ∀ p, ε p ≤ 1) :
    ∃ S : Set Slope, IsGδ S ∧ Dense S ∧
      ∀ α ∈ S, Irrational (α : ℝ) ∧ (primeSet (α : ℝ)).Infinite ∧
        ∀ N, ∃ p : ℕ, N < p ∧ p.Prime ∧ p ∉ primeSet (α : ℝ) ∧
          ∃ β : ℝ, 1 < β ∧ Irrational β ∧ (primeSet β).Infinite ∧
            p ∈ primeSet β ∧ |β - (α : ℝ)| < ε p / p := by
  refine ⟨goodNearSlopes ε, goodNearSlopes_isGδ ε, goodNearSlopes_dense ε hεpos, ?_⟩
  intro α hα
  exact ⟨hα.1.1, hα.1.2, fun N => goodNearSlopes_has_nontransfer ε hεle hα N⟩

/-- One can choose actual sequences of nearby good slopes and prime witnesses;
the witnesses tend to infinity while the slopes converge to the same target. -/
theorem nontransfer_sequence (ε : ℕ → ℝ) (hεle : ∀ p, ε p ≤ 1)
    {α : Slope} (hα : α ∈ goodNearSlopes ε) :
    ∃ (p : ℕ → ℕ) (β : ℕ → ℝ),
      Filter.Tendsto β Filter.atTop (nhds (α : ℝ)) ∧
      ∀ n, n < p n ∧ (p n).Prime ∧ p n ∉ primeSet (α : ℝ) ∧
        1 < β n ∧ Irrational (β n) ∧ (primeSet (β n)).Infinite ∧
        p n ∈ primeSet (β n) ∧ |β n - (α : ℝ)| < ε (p n) / (p n) := by
  have h := fun n => goodNearSlopes_has_nontransfer ε hεle hα n
  choose p hpN hpPrime hpFail β hβ1 hβIrr hβInf hβp hβclose using h
  have hbound : ∀ n, |β n - (α : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have hp0 : (0 : ℝ) < p n := by exact_mod_cast (hpPrime n).pos
    have hnp : (n : ℝ) + 1 ≤ p n := by exact_mod_cast (Nat.succ_le_iff.2 (hpN n))
    calc
      |β n - (α : ℝ)| ≤ ε (p n) / (p n) := (hβclose n).le
      _ ≤ 1 / (p n : ℝ) := div_le_div_of_nonneg_right (hεle (p n)) hp0.le
      _ ≤ 1 / ((n : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity) hnp
  have hzero : Filter.Tendsto (fun n : ℕ => |β n - (α : ℝ)|)
      Filter.atTop (nhds 0) := by
    exact squeeze_zero (fun n => abs_nonneg _) hbound
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht : Filter.Tendsto β Filter.atTop (nhds (α : ℝ)) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simpa only [Real.dist_eq] using hzero
  exact ⟨p, β, ht, fun n => ⟨hpN n, hpPrime n, hpFail n, hβ1 n, hβIrr n,
    hβInf n, hβp n, hβclose n⟩⟩

#print axioms target_witness_iff_odd_good_approx
#print axioms infinite_iff_odd_good_approximants
#print axioms dense_Gδ_good_with_nontransfers
#print axioms nontransfer_sequence
#print axioms lowerNearRel_dense
#print axioms goodNearSlopes_isGδ
#print axioms goodNearSlopes_dense
#print axioms lowerNear_nontransfer
#print axioms lowerNear_exists_good_witness
#print axioms goodNearSlopes_has_nontransfer

end Erdos972.WitnessNearMiss

assert_no_sorry Erdos972.WitnessNearMiss.lowerNearRel_dense
assert_no_sorry Erdos972.WitnessNearMiss.goodNearSlopes_isGδ
assert_no_sorry Erdos972.WitnessNearMiss.goodNearSlopes_dense
assert_no_sorry Erdos972.WitnessNearMiss.lowerNear_nontransfer
assert_no_sorry Erdos972.WitnessNearMiss.lowerNear_exists_good_witness
assert_no_sorry Erdos972.WitnessNearMiss.goodNearSlopes_has_nontransfer
assert_no_sorry Erdos972.WitnessNearMiss.target_witness_iff_odd_good_approx
assert_no_sorry Erdos972.WitnessNearMiss.infinite_iff_odd_good_approximants
assert_no_sorry Erdos972.WitnessNearMiss.dense_Gδ_good_with_nontransfers
assert_no_sorry Erdos972.WitnessNearMiss.nontransfer_sequence
