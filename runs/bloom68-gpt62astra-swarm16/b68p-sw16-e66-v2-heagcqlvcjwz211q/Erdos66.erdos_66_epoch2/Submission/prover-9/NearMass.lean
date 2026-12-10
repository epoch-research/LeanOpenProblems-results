import Submission.PeriodWeight
import Submission.Arcsine

/-! # Central part of the expected representation function

On an almost complete union of magnitude-pair intervals, combine the periodic
multiplicity and mesh estimates with the exact convolution weight from `Arcsine`.
-/

namespace Erdos66.NearMass

open Finset Erdos66.PeriodWeight Erdos66.Density Filter
open scoped Topology

lemma arcsineLaw : Piece.DensityLaw arcsine where
  nn := fun i ↦ (arcsine_pos i).le
  anti := arcsine_antitone
  mul_mono := nat_mul_arcsine_mono
  decay i := by
    have h := arcsine_le i
    have hi : 0 < Real.sqrt ((i:ℝ)+1) := by positivity
    calc arcsine i*Real.sqrt i ≤ arcsine i*Real.sqrt ((i:ℝ)+1) :=
           mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (arcsine_pos i).le
         _ ≤ 1 := (le_div_iff₀ hi).mp h

/-- The interval of first summands whose two ordinates exceed the cutoff `t`. -/
def middle (n t : ℕ) := (range (n+1)).filter (fun i ↦ t < i ∧ t < n-i)

noncomputable def G (n : ℕ) (s : Finset ℕ) : ℝ := ∑ i∈s, weight i * weight (n-i)

lemma G_range (n : ℕ) : G n (range (n+1)) = conv n := by
  simpa [G,conv] using (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ weight i*weight j) n).symm

lemma G_mono (n : ℕ) : Monotone (G n) := fun _s _t hst ↦ sum_le_sum_of_subset_of_nonneg hst
  (fun i _ _ ↦ mul_nonneg (weight_nonneg i) (weight_nonneg (n-i)))

private lemma log_nat_nn (n : ℕ) : 0≤Real.log n := by
  cases n with
  | zero => simp
  | succ n => exact Real.log_nonneg (by exact_mod_cast n.succ_pos)

private lemma log_nat_mono : Monotone (fun i : ℕ ↦ Real.log i) := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simpa using log_nat_nn b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

private lemma point_maj {i j n : ℕ} (hi : i≤n) (hj : j≤n) :
    weight i*weight j ≤ arcsine i*arcsine j*Real.log n := by
  have H := mul_le_mul (Real.sqrt_le_sqrt (log_nat_mono hi)) (Real.sqrt_le_sqrt (log_nat_mono hj))
    (Real.sqrt_nonneg (Real.log j)) (Real.sqrt_nonneg (Real.log n))
  rw [Real.mul_self_sqrt (log_nat_nn n)] at H
  dsimp [weight]
  nlinarith [mul_le_mul_of_nonneg_left H (mul_nonneg (arcsine_pos i).le (arcsine_pos j).le)]

/-- The mass of the omitted two tails, weighted already (rather than just
with `arcsine`). Gives a uniform error on an arbitrary superset of the middle. -/
theorem missing_mass_le {k n : ℕ} (hk : 2≤k) (hn : k≤n) (s : Finset ℕ)
    (hcov : middle n (n/k) ⊆ s) : conv n-G n s ≤ 8 / Real.sqrt k * Real.log n := by
  suffices H : conv n-G n (middle n (n/k)) ≤ 8 / Real.sqrt k * Real.log n from
    (sub_le_sub_left (G_mono n hcov) _).trans H
  let R := Finset.HasAntidiagonal.antidiagonal n
  let tail (i j : ℕ) : ℝ := if i≤n/k then arcsine i*arcsine j*Real.log n else 0
  have hT : ∑ p∈R, tail p.1 p.2 = leftMass n k * Real.log n := by
    rw [leftMass,sum_mul]
    apply sum_congr rfl; intro p _; by_cases h : p.1≤n/k <;> simp [tail,h]
  have hT' : ∑ p∈R, tail p.2 p.1 = leftMass n k * Real.log n := by
    rw [← hT, ← Finset.Nat.sum_antidiagonal_swap (f:=fun p ↦ tail p.2 p.1) (n:=n)]
    rfl
  let cn (i j : ℕ) : ℝ := if n/k < i ∧ n/k < j then weight i*weight j else 0
  have hG : G n (middle n (n/k)) = ∑ p∈R, cn p.1 p.2 := by
    unfold middle G
    rw [sum_filter, show R=Finset.HasAntidiagonal.antidiagonal n by rfl, Finset.Nat.sum_antidiagonal_eq_sum_range_succ cn n]
  have hdom (i j : ℕ) (hij : i+j=n) : weight i*weight j ≤ cn i j+tail i j+tail j i := by
    have P := point_maj (n:=n) (i:=i) (j:=j) (by omega) (by omega)
    have P' := point_maj (n:=n) (i:=j) (j:=i) (by omega) (by omega)
    have P0 := mul_nonneg (mul_nonneg (arcsine_pos i).le (arcsine_pos j).le) (log_nat_nn n)
    have P1 := mul_nonneg (weight_nonneg i) (weight_nonneg j)
    dsimp only [cn,tail]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> first | exfalso; omega | nlinarith
  have H := sum_le_sum (s:=R) (fun p hp ↦ hdom p.1 p.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hp))
  simp only [sum_add_distrib, ← hG, hT, hT'] at H
  change conv n ≤ _ at H
  rw [show (8:ℝ)/Real.sqrt k=2*(4/Real.sqrt k) by ring]
  nlinarith [mul_le_mul_of_nonneg_right (leftMass_le hk hn) (log_nat_nn n)]

/-- Packaging an arbitrary near-pair partition. `almost_covers` permits small
operand intervals to be omitted outright or due to rounding a top digit. -/
structure Cover {ι : Type*} (P : ι → Piece) (s : Finset ι) (n k : ℕ) : Prop where
  disjoint : (s:Set ι).PairwiseDisjoint (fun t ↦ (P t).intervalOf)
  valid : ∀ t∈s, (P t).intervalOf ⊆ range (n+1)
  almost_covers : ∀ i∈middle n (n/k), ∃ t∈s, i∈(P t).intervalOf

private lemma cover_sum {ι : Type*} {P : ι → Piece} {s : Finset ι} {n k : ℕ}
    (h : Cover P s n k) : (∑ t∈s, (P t).target arcsine n) = G n (s.biUnion (fun t ↦ (P t).intervalOf)) := by
  rw [G, sum_biUnion h.disjoint]
  rfl

theorem target_le {ι : Type*} {P : ι → Piece} {s : Finset ι} {n k : ℕ}
    (h : Cover P s n k) : (∑ t∈s, (P t).target arcsine n) ≤ Real.log n := by
  rw [cover_sum h]
  exact ((G_mono n (biUnion_subset.mpr h.valid)).trans_eq (G_range n)).trans (conv_le n)

theorem target_ge {ι : Type*} {P : ι → Piece} {s : Finset ι} {n k : ℕ}
    (h : Cover P s n k) (hk : 2≤k) (hn : k≤n) :
    conv n-(∑ t∈s, (P t).target arcsine n) ≤ 8/Real.sqrt k*Real.log n := by
  rw [cover_sum h]
  exact missing_mass_le hk hn _ (fun i hi ↦ mem_biUnion.mpr (h.almost_covers i hi))

/-- Direct finite estimate of the normalized near-pair expected count. -/
theorem near_comparison {ι : Type*} (s : Finset ι) (P : ι → Piece)
    {n k A : ℕ} (hk : 2≤k) (hn : k≤n) (hA : 3≤A) {z d : ℝ}
    (hz₀ : 0≤z) (hz : z≤1) (hd : 0≤d) (hd' : d≤1) (hcov : Cover P s n k)
    (hL : ∀ j∈s, (P j).Located n A z)
    (hP : ∀ j∈s, |(∑ i∈range (P j).q, (P j).U i)-((P j).q:ℝ)| ≤ d*(P j).q) :
    |(∑ j∈s, (P j).model arcsine n) / Real.log n - 1| ≤
      |conv n/Real.log n - 1| + 8/Real.sqrt k + d+16*z+s.card*(18*z) := by
  have hlog := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast (by omega : 1<n))
  let M := ∑ j∈s, (P j).model arcsine n
  let T := ∑ j∈s, (P j).target arcsine n
  have HC : |M-T| ≤ (d+16*z)*T+s.card*(18*z*Real.log n) := sum_models s P arcsineLaw hA hz hd hd' hL hP
  have h₁ : |M/Real.log n-T/Real.log n| ≤ d+16*z+s.card*(18*z) := by
    rw [← sub_div, abs_div, abs_of_pos hlog, div_le_iff₀ hlog]
    have := mul_le_mul_of_nonneg_left (target_le hcov) (by positivity : 0≤d+16*z)
    change _*T ≤ _ at this
    linarith
  have hsub : s.biUnion (fun j ↦ (P j).intervalOf) ⊆ range (n+1) := biUnion_subset.mpr hcov.valid
  have htc : T ≤ conv n := by
    dsimp only [T]; rw [cover_sum hcov, ← G_range n]; exact G_mono n hsub
  have hgc : conv n - T ≤ 8/Real.sqrt k*Real.log n := target_ge hcov hk hn
  have h₂ : |T/Real.log n-conv n/Real.log n| ≤ 8/Real.sqrt k := by
    rw [← sub_div, abs_div, abs_of_pos hlog, abs_of_nonpos (sub_nonpos.mpr htc), neg_sub, div_le_iff₀ hlog]; exact hgc
  change |M/Real.log n-1| ≤ _
  rw [show M/Real.log n -1 = ((M/Real.log n-T/Real.log n)+(T/Real.log n-conv n/Real.log n))+(conv n/Real.log n-1) by ring]
  refine (abs_add_le ..).trans ?_
  have HH := (abs_add_le (M/Real.log n-T/Real.log n) (T/Real.log n-conv n/Real.log n)).trans (add_le_add h₁ h₂)
  linarith

/-- One-sided near expected mass, needed for the very rare nonsingleton edge
contributions. In particular the volume factor `η` survives truncation and summing. -/
theorem rare_upper {ι : Type*} (s : Finset ι) (P : ι → Piece)
    {n k A : ℕ} (hA : 3≤A) {z η : ℝ} (hη : 0<η)
    (hz₀ : 0≤z) (hz : z≤1) (hcov : Cover P s n k)
    (hL : ∀ j∈s, (P j).Located n A z)
    (hP : ∀ j∈s, (∑ i∈range (P j).q, (P j).U i) ≤ η*(P j).q) :
    (∑ j∈s, (P j).model arcsine n) ≤ η*(2+16*z+s.card*(18*z))*Real.log n := by
  have H := sum_le_sum (fun j hj ↦ (P j).model_upper arcsineLaw hA hz hη (hL j hj) (hP j hj))
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at H
  apply H.trans
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (target_le hcov) (by positivity : 0≤2+16*z)) hη.le]


/-- A band of operand sizes; endpoints may include cuts rounded to whole top tiles. -/
structure Band where
  lo : ℕ
  hi : ℕ
  period : ℕ

def Band.support (I : Band) := Ico I.lo I.hi

/-- Normalized cyclic pair table, on precisely the interval where the operands
belong to `I` and `J`. The table only needs to be specified on `[0,q)`. -/
noncomputable def pair (n : ℕ) (I J : Band) (rho : ℕ → ℝ) : Piece where
  a := max I.lo (n+1-J.hi)
  b := min I.hi (n+1-J.lo)
  p₁ := I.period
  p₂ := J.period
  q := max I.period J.period
  U i := rho (i % max I.period J.period)

lemma mem_pair (n x : ℕ) (I J : Band) (rho : ℕ → ℝ) :
    x ∈ (pair n I J rho).intervalOf ↔ x≤n ∧ x∈I.support ∧ n-x∈J.support := by
  simp only [pair,Piece.intervalOf,Band.support,mem_Ico]
  omega

section Pieces
variable {ι : Type*}
variable (n : ℕ) (L : Finset ι) (I : ι → Band) (ρ : ι → ι → ℕ → ℝ)

/-- The pair list ignores band pairs with empty intersection at the target sum. -/
noncomputable def pairIndex : Finset (ι×ι) :=
  (L ×ˢ L).filter (fun (b,c) ↦ 0 < (pair n (I b) (I c) (ρ b c)).intervalOf.card)

noncomputable def pc (bc : ι × ι) := pair n (I bc.1) (I bc.2) (ρ bc.1 bc.2)

lemma mem_pairIndex (st : ι×ι) : st∈pairIndex n L I ρ ↔ st.1 ∈ L ∧ st.2 ∈ L ∧
    ∃ x ≤ n, x∈(I st.1).support ∧ n-x∈(I st.2).support := by
  simp only [pairIndex, mem_filter, mem_product, Finset.card_pos, Finset.Nonempty, mem_pair]
  tauto

lemma pair_cover {k : ℕ}
    (hdis : (L:Set ι).PairwiseDisjoint (fun j ↦ (I j).support))
    (hcov : ∀ x≤n, n/k < x → n/k < n-x → ∃j∈L,x∈(I j).support) :
    Cover (pc n I ρ) (pairIndex n L I ρ) n k := by
  constructor
  · intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨han,hbn,hax⟩ := (mem_pairIndex n L I ρ a).mp ha
    obtain ⟨hcn,hdn,hbx⟩ := (mem_pairIndex n L I ρ b).mp hb
    obtain ⟨hin,hia,hib⟩ := (mem_pair ..).mp hi
    obtain ⟨_,hic,hid⟩ := (mem_pair ..).mp hj
    apply hne
    apply Prod.ext
    · by_contra h
      exact (Finset.disjoint_left.mp (hdis han hcn h)) hia hic
    · by_contra h
      exact (Finset.disjoint_left.mp (hdis hbn hdn h)) hib hid
  · intro t ht i hi
    exact mem_range.mpr (Nat.lt_succ_of_le ((mem_pair ..).mp hi).1)
  · intro i hi
    obtain ⟨hin,hiL,hiR⟩ := mem_filter.mp hi
    have hl : i≤n := Nat.le_of_lt_succ (mem_range.mp hin)
    obtain ⟨b,hb,hbi⟩ := hcov i hl hiL hiR
    have hz : n-(n-i)=i := Nat.sub_sub_self hl
    obtain ⟨c,hc,hci⟩ := hcov (n-i) (Nat.sub_le ..) hiR (by rwa [hz])
    exact ⟨(b,c), (mem_pairIndex n L I ρ (b,c)).mpr ⟨hb,hc,i,hl,hbi,hci⟩, (mem_pair ..).mpr ⟨hl,hbi,hci⟩⟩

/-- Uniform bounds on the tile mesh and the minimum operand size in the
active bands. The periods need not be equal or divide one another here; the
choice of `max` is appropriate in applications with nested radix periods. -/
structure Scales (A Q : ℕ) (z : ℝ) : Prop where
  nonzero : ∀ j∈L, 0<(I j).period
  bounded : ∀ j∈L, (I j).period ≤ Q
  away : ∀ j∈L, A+Q ≤ (I j).lo
  short : (Q:ℝ) ≤ z*A

lemma pair_located {A Q : ℕ} {z : ℝ} (hS : Scales L I A Q z)
    (bc : ι×ι) (hbc : bc∈pairIndex n L I ρ)
    (hρ : ∀t < max (I bc.1).period (I bc.2).period, 0≤ρ bc.1 bc.2 t) :
    (pc n I ρ bc).Located n A z := by
  obtain ⟨hb,hc,_⟩ := (mem_pairIndex n L I ρ bc).mp hbc
  have hq : max (I bc.1).period (I bc.2).period ≤ Q := max_le (hS.bounded _ hb) (hS.bounded _ hc)
  have hpos := (hS.nonzero _ hb).trans_le (le_max_left _ (I bc.2).period)
  constructor
  · exact hS.nonzero _ hb
  · exact hS.nonzero _ hc
  · exact le_max_left ..
  · exact le_max_right ..
  · intro i hi
    obtain ⟨_,hi',hj'⟩ := (mem_pair ..).mp hi
    exact ⟨(Nat.add_le_add_left hq A).trans ((hS.away _ hb).trans (mem_Ico.mp hi').1),
      (Nat.add_le_add_left hq A).trans ((hS.away _ hc).trans (mem_Ico.mp hj').1)⟩
  · exact (Nat.cast_le.mpr hq).trans hS.short
  · intro i; exact hρ _ (Nat.mod_lt _ hpos)
  · intro i; dsimp only [pair,pc]; rw [Nat.add_mod_right]

lemma pair_sum_rows (bc : ι×ι) :
    (∑ t ∈ range (pc n I ρ bc).q, (pc n I ρ bc).U t) =
      ∑ t∈range (max (I bc.1).period (I bc.2).period), ρ bc.1 bc.2 t := by
  apply sum_congr rfl
  intro t ht; exact congrArg (ρ bc.1 bc.2) (Nat.mod_eq_of_lt (mem_range.mp ht))

/-- Near estimate for an era partition, with the table normalization supplied
by a complete cyclic count for each band pair. -/
theorem band_comparison {A Q k : ℕ} (hk : 2≤k) (hn : k≤n) (hA : 3≤A) {z d : ℝ}
    (hz₀ : 0≤z) (hz : z≤1) (hd : 0≤d) (hd' : d≤1) (hS : Scales L I A Q z)
    (hdis : (L:Set ι).PairwiseDisjoint (fun j ↦ (I j).support))
    (hcov : ∀ x≤n, n/k < x → n/k < n-x → ∃j∈L,x∈(I j).support)
    (hρ : ∀bc∈pairIndex n L I ρ, ∀ t < max (I bc.1).period (I bc.2).period, 0≤ρ bc.1 bc.2 t)
    (hP : ∀bc∈pairIndex n L I ρ, let q := max (I bc.1).period (I bc.2).period; |(∑ t∈range q, ρ bc.1 bc.2 t)-(q:ℝ)|≤d*q) :
    |(∑ j∈pairIndex n L I ρ, (pc n I ρ j).model arcsine n)/Real.log n-1| ≤
      |conv n/Real.log n-1|+8/Real.sqrt k+d+16*z+(L.card:ℝ)^2*(18*z) := by
  have H := near_comparison (pairIndex n L I ρ) (pc n I ρ) hk hn hA hz₀ hz hd hd'
    (pair_cover n L I ρ hdis hcov) (fun bc h ↦ pair_located n L I ρ hS bc h (hρ bc h))
    (fun bc h ↦ by rw [pair_sum_rows]; exact (hP bc h))
  apply H.trans
  gcongr
  norm_cast
  have hle := card_le_card (filter_subset (s:=L×ˢL) (fun (b,c) ↦ 0 < (pair n (I b) (I c) (ρ b c)).intervalOf.card))
  simpa only [pairIndex,card_product,pow_two] using hle

lemma pair_disjoint (hdis : (L:Set ι).PairwiseDisjoint (fun j ↦ (I j).support)) :
    (pairIndex n L I ρ : Set (ι×ι)).PairwiseDisjoint (fun bc ↦ (pc n I ρ bc).intervalOf) := by
  have H : Cover (pc n I ρ) (pairIndex n L I ρ) n 1 := pair_cover n L I ρ hdis
    (fun i hi h _ ↦ False.elim (by simp at h; omega))
  exact H.disjoint

/-- Recover the expectation indexed by literal near operands `x` from its
magnitude-pair decomposition. The independent-pair local probability formula
is only required at the actual indices, not outside the band. -/
theorem sum_models_eq {B : ℕ → ℝ} (f : ℕ → ℝ)
    (hdis : (L:Set ι).PairwiseDisjoint (fun j ↦ (I j).support))
    (hfit : ∀ b ∈ L, ∀ c ∈ L, ∀ x ≤ n, x∈(I b).support → n-x∈(I c).support →
      f x = ρ b c (x % max (I b).period (I c).period) *
        (shape B (x / (I b).period * (I b).period) *
          shape B ((n-x) / (I c).period * (I c).period))) :
    (∑ j∈pairIndex n L I ρ, (pc n I ρ j).model B n) =
      ∑ x∈(range (n+1)).filter (fun x ↦ (∃ b∈L, x∈(I b).support) ∧ (∃ c∈L, n-x∈(I c).support)), f x := by
  classical
  let S := pairIndex n L I ρ
  have eqmem : S.biUnion (fun j ↦ (pc n I ρ j).intervalOf) = (range (n+1)).filter
      (fun x ↦ (∃ b∈L, x∈(I b).support) ∧ (∃ c∈L, n-x∈(I c).support)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨bc,hbc,hx⟩ := mem_biUnion.mp hx
      obtain ⟨hb,hc,_⟩ := (mem_pairIndex n L I ρ bc).mp hbc
      obtain ⟨hxn,hxb,hxc⟩ := (mem_pair ..).mp hx
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),⟨bc.1,hb,hxb⟩,⟨bc.2,hc,hxc⟩⟩
    · intro hx
      obtain ⟨hn,⟨b,hb,hxb⟩,⟨c,hc,hxc⟩⟩ := mem_filter.mp hx
      have hxn := Nat.le_of_lt_succ (mem_range.mp hn)
      exact mem_biUnion.mpr ⟨(b,c), (mem_pairIndex ..).mpr ⟨hb,hc,x,hxn,hxb,hxc⟩,
        (mem_pair ..).mpr ⟨hxn,hxb,hxc⟩⟩
  rw [← eqmem, sum_biUnion (pair_disjoint n L I ρ hdis)]
  refine sum_congr rfl (fun bc hbc ↦ ?_)
  obtain ⟨hb,hc,_⟩ := (mem_pairIndex n L I ρ bc).mp hbc
  refine sum_congr rfl (fun x hx ↦ ?_)
  obtain ⟨hxn,hxb,hxc⟩ := (mem_pair ..).mp hx
  exact (hfit bc.1 hb bc.2 hc x hxn hxb hxc).symm

/-- The heavy (very rare double-representation) version for the full partition. -/
theorem band_rare {A Q k : ℕ} (hA : 3≤A) {z η : ℝ}
    (hη : 0<η) (hz₀ : 0≤z) (hz : z≤1) (hS : Scales L I A Q z)
    (hdis : (L:Set ι).PairwiseDisjoint (fun j ↦ (I j).support))
    (hcov : ∀ x≤n, n/k < x → n/k < n-x → ∃j∈L,x∈(I j).support)
    (hρ : ∀bc∈pairIndex n L I ρ, ∀ t < max (I bc.1).period (I bc.2).period, 0≤ρ bc.1 bc.2 t)
    (hP : ∀bc∈pairIndex n L I ρ, let q := max (I bc.1).period (I bc.2).period; (∑ t∈range q, ρ bc.1 bc.2 t) ≤ η*q) :
    (∑ j∈pairIndex n L I ρ, (pc n I ρ j).model arcsine n) ≤ η*(2+16*z+(L.card:ℝ)^2*(18*z))*Real.log n := by
  have H := rare_upper (pairIndex n L I ρ) (pc n I ρ) hA hη hz₀ hz
    (pair_cover n L I ρ hdis hcov) (fun bc h ↦ pair_located n L I ρ hS bc h (hρ bc h))
    (fun bc h ↦ by rw [pair_sum_rows]; exact (hP bc h))
  have hle := card_le_card (filter_subset (s:=L×ˢL) (fun (b,c) ↦ 0 < (pair n (I b) (I c) (ρ b c)).intervalOf.card))
  have hcard : ((pairIndex n L I ρ).card:ℝ) ≤ (L.card:ℝ)^2 := by
    exact_mod_cast (by simpa only [pairIndex,card_product,pow_two] using hle : (pairIndex n L I ρ).card ≤ L.card^2)
  apply H.trans
  gcongr

end Pieces
end Erdos66.NearMass
