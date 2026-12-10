import Submission.LiftCore773
import Submission.Finish773

/-!
# Asymptotic lifting of the two signed atomic replacements

The index of the ultrafilter is arbitrary; even the finite space on which the vectors live
may vary with that index. No common exponent for all test families, no uniform dimension
bound, and no countable intersection of eventual sets are used.

* `tiny_negTrial_of_atomic` is the general lift with a given modulus.
* `exists_sliceBounds_of_sequential` supplies that modulus and the slice bounds from
  a mixed inverse on unit-box families plus two unit-box entry caps.
* `countLower_of_atomic` and `countLower_of_sequential_atomic` are the signed-interval
  specializations for `Finish773.CountLower`.
-/

namespace Erdos773.Native
noncomputable section
open Filter Scales773

variable {α : Type*} {U : Ultrafilter α} {X K d : α → ℝ} {Ω : α → ℝ → ℝ}

/-- The integer selector in `exists_subpow_denom` gives the slightly stronger lower bound
`1 ≤ J` *everywhere*. Merely rounding up a real witness would use monotonicity outside `[0,1]`. -/
private theorem exists_one_le_subpow_denom (hX : Tendsto X U atTop) {A : α → ℝ}
    (hA : Subpow U X A) (hpos : ∀ᶠ i in U, 0 < A i) (hΩ : UnitModulus U X Ω) :
    ∃ J : α → ℝ, (∀ i, 1 ≤ J i) ∧ Subpow U X J ∧ ∀ᶠ i in U, Ω i (1 / J i) ≤ 1 / A i :=
  ⟨fun i => (denom Ω A i : ℝ), fun i => by
      change (1 : ℝ) ≤ (denom Ω A i : ℝ)
      exact_mod_cast (show 1 ≤ denom Ω A i from denom_pos Ω A i),
    hΩ.subpow_denom hX hA hpos, (hΩ.eventually_denom_feasible hX hA hpos).mono fun _ hi => hi.2⟩

/-- Select the two masses in their dependency order. The first reciprocal target is
`16 K²/d³`; the second, selected after `J` is fixed, is `128 K² J⁶/d³`. -/
theorem replacement_thresholds (hX : Tendsto X U atTop) (hK : Subpow U X K)
    (hKpos : ∀ᶠ i in U, 0 < K i) (hd : ∀ᶠ i in U, 0 < d i)
    (hi : Subpow U X (fun i => 1 / d i)) (hΩ : UnitModulus U X Ω) :
    ∃ J R : α → ℝ, (∀ i, 1 ≤ J i) ∧ (∀ i, 1 ≤ R i) ∧ Subpow U X J ∧ Subpow U X R ∧
      ∀ᶠ i in U,
        (K i / d i) * Ω i (1 / J i) ≤ d i * (d i / (16 * K i)) ∧
        ((K i * J i ^ 2) / (d i / 2) * J i ^ 2) * Ω i (1 / R i) ≤
          (d i / 2) * ((d i / 2) / (16 * (K i * J i ^ 2))) := by
  let A (i : α) := 16 * K i ^ 2 * (1 / d i) ^ 3
  have hA : Subpow U X A := ((Subpow.const hX 16).mul (hK.pow 2 hX) hX).mul (hi.pow 3 hX) hX
  have hApos : ∀ᶠ i in U, 0 < A i := by
    filter_upwards [hKpos, hd] with i hk hd'; dsimp [A]; positivity
  obtain ⟨J, hJ, hJs, hj⟩ := exists_one_le_subpow_denom hX hA hApos hΩ
  have hJpos (i : α) : 0 < J i := zero_lt_one.trans_le (hJ i)
  let B (i : α) := 8 * A i * J i ^ 6
  have hB : Subpow U X B := ((Subpow.const hX 8).mul hA hX).mul (hJs.pow 6 hX) hX
  have hBpos : ∀ᶠ i in U, 0 < B i := by
    filter_upwards [hApos] with i hai
    exact mul_pos (mul_pos (by norm_num) hai) (pow_pos (hJpos i) _)
  obtain ⟨R, hR, hRs, hr⟩ := exists_one_le_subpow_denom hX hB hBpos hΩ
  refine ⟨J, R, hJ, hR, hJs, hRs, ?_⟩
  filter_upwards [hKpos, hd, hj, hr] with i hk hd' hj' hr'
  have hji := hJpos i
  constructor
  · calc
      _ ≤ (K i / d i) * (1 / A i) := mul_le_mul_of_nonneg_left hj' (by positivity)
      _ = _ := by dsimp [A]; field_simp [hk.ne', hd'.ne']
  · calc
      _ ≤ ((K i * J i ^ 2) / (d i / 2) * J i ^ 2) * (1 / B i) :=
        mul_le_mul_of_nonneg_left hr' (by positivity)
      _ = _ := by dsimp [B, A]; field_simp [hk.ne', hd'.ne', hji.ne']; ring

private theorem not_tiny_min_one {F : α → ℝ} (hX : Tendsto X U atTop) (hn : ∀ i, 0 ≤ F i)
    (h : ¬ Tiny U X F) : ¬ Tiny U X (fun i => min 1 (F i)) := by
  apply not_tiny_iff.mpr
  intro a ha
  filter_upwards [not_tiny_iff.mp h a ha, not_tiny_iff.mp (not_tiny_one hX) a ha] with i hf h1
  simpa only [abs_of_nonneg (le_min zero_le_one (hn i))] using
    lt_min (by simpa only [abs_one] using h1) (by simpa only [abs_of_nonneg (hn i)] using hf)

/-- The one-sided error; the order of arguments is the order of the two replaced vectors. -/
def negTrial {β : Type*} [Fintype β] (D : Slices β) (x z : β → ℝ) : ℝ :=
  max 0 (-bil (D.left z) x x)

variable {ι : α → Type*} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
variable {D : (i : α) → Slices (ι i)} {H : (i : α) → Set (ι i → ℝ)}

/-- A signed atomic vector at each index, with a *single* subpower mass function.
The witnesses constructed by the lift are atomic everywhere, not merely eventually. -/
def SubpowMass (U : Ultrafilter α) (X : α → ℝ) (H : (i : α) → Set (ι i → ℝ))
    (p : (i : α) → ι i → ℝ) : Prop :=
  ∃ J : α → ℝ, (∀ i, 1 ≤ J i) ∧ Subpow U X J ∧ ∀ i, AtMass (H i) (J i) (p i)

/-- The input positivity estimate is needed only on pairs of subpower signed atomic tests. -/
def AtomicNegTiny (U : Ultrafilter α) (X : α → ℝ) (D : (i : α) → Slices (ι i))
    (H : (i : α) → Set (ι i → ℝ)) : Prop :=
  ∀ p q : (i : α) → ι i → ℝ, SubpowMass U X H p → SubpowMass U X H q →
    Tiny U X (fun i => negTrial (D i) (p i) (q i))

/-- A non-tiny negative trial extracts two subpower atomic families. The quantitative
quarter of the clipped severity is retained on one eventual set. Outside that set any
representative of the dictionary (scaled to the selected mass) suffices. -/
theorem exists_atomic_of_not_tiny (hX : Tendsto X U atTop) (hH : ∀ i, Dict (H i))
    (hK₁ : ∀ᶠ i in U, 1 ≤ K i) (hK : Subpow U X K) (hΩ : UnitModulus U X Ω)
    (hB : ∀ᶠ i in U, SliceBounds (D i) (H i) (K i) (Ω i))
    {x z : (i : α) → ι i → ℝ} (hx : ∀ᶠ i in U, Box (x i) 1) (hz : ∀ᶠ i in U, Box (z i) 1)
    (hbad : ¬ Tiny U X (fun i => negTrial (D i) (x i) (z i))) :
    ∃ p q : (i : α) → ι i → ℝ, SubpowMass U X H p ∧ SubpowMass U X H q ∧
      (∀ᶠ i in U, bil ((D i).left (q i)) (p i) (p i) ≤ -(min 1 (negTrial (D i) (x i) (z i)) / 4)) ∧
      ¬ Tiny U X (fun i => negTrial (D i) (p i) (q i)) := by
  classical
  let d (i : α) := min 1 (negTrial (D i) (x i) (z i))
  have dn (i : α) : 0 ≤ d i := le_min zero_le_one (le_max_left ..)
  have dnt : ¬ Tiny U X d := not_tiny_min_one hX (fun _ => le_max_left ..) hbad
  obtain ⟨hd, hinv⟩ := pos_inv_of_not_tiny hX (Eventually.of_forall dn) dnt
  obtain ⟨J, R, hJ, hR, hJs, hRs, hcut⟩ := replacement_thresholds hX hK
    (hK₁.mono fun _ h => zero_lt_one.trans_le h) hd hinv hΩ
  let Good (i : α) := ∃ p q, AtMass (H i) (J i) p ∧ AtMass (H i) (R i) q ∧
    bil ((D i).left q) p p ≤ -(d i / 4)
  have he : ∀ᶠ i in U, Good i := by
    filter_upwards [hK₁, hd, hB, hx, hz, hcut] with i hk hd' hb hxi hzi hc
    apply two_replacements (hH i) hk hd' (min_le_left ..) (hJ i) (hR i) hb hc.1 hc.2 hxi hzi
    have hle : d i ≤ max 0 (-bil ((D i).left (z i)) (x i) (x i)) := min_le_right ..
    have hn := (lt_max_iff.mp (hd'.trans_le hle)).resolve_left (lt_irrefl 0)
    rw [max_eq_right hn.le] at hle
    linarith
  have hall (i : α) : ∃ p q, AtMass (H i) (J i) p ∧ AtMass (H i) (R i) q ∧
      (Good i → bil ((D i).left q) p p ≤ -(d i / 4)) := by
    by_cases hg : Good i
    · obtain ⟨p, q, hp, hq, h⟩ := hg
      exact ⟨p, q, hp, hq, fun _ => h⟩
    · obtain ⟨v, hv⟩ := (hH i).nonempty
      exact ⟨J i • v, R i • v, ⟨v, hv, rfl⟩, ⟨v, hv, rfl⟩, fun h => (hg h).elim⟩
  choose p q hp hq h using hall
  have he' := he.mono fun i hi => h i hi
  refine ⟨p, q, ⟨J, hJ, hJs, hp⟩, ⟨R, hR, hRs, hq⟩, he', fun ht => dnt ?_⟩
  apply (ht.mul_subpow (Subpow.const hX 4) hX).of_eventually_le
  filter_upwards [he'] with i hi
  rw [abs_of_nonneg (dn i)]
  refine le_trans ?_ (le_abs_self _)
  have hn : -bil ((D i).left (q i)) (p i) (p i) ≤ negTrial (D i) (p i) (q i) := le_max_right ..
  linarith

/-- Main asymptotic lift from subpower atomic tests to arbitrary unit-box tests. The
pointwise bounds on the latter are only needed eventually. -/
theorem tiny_negTrial_of_atomic (hX : Tendsto X U atTop) (hH : ∀ i, Dict (H i))
    (hK₁ : ∀ᶠ i in U, 1 ≤ K i) (hK : Subpow U X K) (hΩ : UnitModulus U X Ω)
    (hB : ∀ᶠ i in U, SliceBounds (D i) (H i) (K i) (Ω i))
    (hAtomic : AtomicNegTiny U X D H) {x z : (i : α) → ι i → ℝ}
    (hx : ∀ᶠ i in U, Box (x i) 1) (hz : ∀ᶠ i in U, Box (z i) 1) :
    Tiny U X (fun i => negTrial (D i) (x i) (z i)) := by
  by_contra hbad
  obtain ⟨p, q, hp, hq, _, h⟩ := exists_atomic_of_not_tiny hX hH hK₁ hK hΩ hB hx hz hbad
  exact h (hAtomic p q hp hq)

/- ## From unit-box mixed estimates to scalable slice bounds -/

section FiniteKernel
variable {β : Type*} [Fintype β] [Nonempty β]

/-- Interchange the two openings of a slice pair. -/
def Slices.swap (S : Slices β) : Slices β where
  left := S.right
  right := S.left
  left_symm := S.right_symm
  right_symm := S.left_symm
  switch x z := (S.switch z x).symm

/-- Homogeneity in the repeated argument is already forced by `Slices.switch` and
symmetry. In particular it need not be supplied again for a concrete counting kernel. -/
theorem Slices.bil_left_smul (S : Slices β) (s : ℝ) (z x y : β → ℝ) :
    bil (S.left (s • z)) x y = s ^ 2 * bil (S.left z) x y := by
  have diag (w : β → ℝ) : bil (S.left (s • z)) w w = s ^ 2 * bil (S.left z) w w := by
    rw [S.switch, S.switch]
    simp only [bil, act_smul, ip_smul_left, ip_smul_right]
    ring
  have pol {k : β → β → ℝ} (hs : ∀ i j, k i j = k j i) :
      bil k (x-y) (x-y) = bil k x x - 2 * bil k x y + bil k y y := by
    have h := bil_comm hs y x
    simp only [bil, act_sub, ip_sub_left, ip_sub_right] at h ⊢
    linarith
  have h := diag (x-y)
  rw [pol (S.left_symm _), pol (S.left_symm _), diag x, diag y] at h
  linarith only [h]

/-- Entrywise version, by testing with normalized point masses at the two indices. -/
theorem Slices.left_smul_entry (S : Slices β) (s : ℝ) (z : β → ℝ) (i j : β) :
    S.left (s • z) i j = s ^ 2 * S.left z i j := by
  classical
  let e (u v : β) : ℝ := if v = u then Fintype.card β else 0
  have entry (k : β → β → ℝ) : bil k (e i) (e j) = k i j := by
    simp [bil, ip, act, av, e, mul_ite, ite_mul, Fintype.card_ne_zero]
  simpa only [entry] using S.bil_left_smul s z (e i) (e j)

omit [Fintype β] [Nonempty β] in
private theorem box_normalize {z : β → ℝ} {Z : ℝ} (hz : Box z Z) (hZ : 0 < Z) :
    Box (Z⁻¹ • z) 1 := by
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hZ)]
  exact (mul_le_mul_of_nonneg_left (hz i) (inv_nonneg.mpr hZ.le)).trans_eq (inv_mul_cancel₀ hZ.ne')

/-- Only the two entry caps on the *unit* box are independent degree estimates. -/
structure UnitCaps (S : Slices β) (K : ℝ) : Prop where
  capL : ∀ z, Box z 1 → ∀ i j, |S.left z i j| ≤ K
  capR : ∀ z, Box z 1 → ∀ i j, |S.right z i j| ≤ K

private theorem cap_of_unit (S : Slices β) {k : ℝ}
    (hc : ∀ z, Box z 1 → ∀ i j, |S.left z i j| ≤ k) (z : β → ℝ) (Z : ℝ)
    (hZ : 1 ≤ Z) (hz : Box z Z) (i j : β) : |S.left z i j| ≤ k * Z ^ 2 := by
  have hZ' := zero_lt_one.trans_le hZ
  have he := S.left_smul_entry Z (Z⁻¹ • z) i j
  rw [smul_inv_smul₀ hZ'.ne'] at he
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg Z), mul_comm k]
  exact mul_le_mul_of_nonneg_left (hc _ (box_normalize hz hZ') i j) (sq_nonneg _)

private theorem mixed_le_of_unit (S : Slices β) {y : β → ℝ} {M : ℝ}
    (h : ∀ g z, Box g 1 → Box z 1 → |bil (S.left z) y g| ≤ M)
    {g z : β → ℝ} {G Z : ℝ} (hG : 0 < G) (hg : Box g G) (hZ : 0 < Z) (hz : Box z Z) :
    |bil (S.left z) y g| ≤ (G * Z ^ 2) * M := by
  let u := G⁻¹ • g
  let v := Z⁻¹ • z
  have hu : G • u = g := smul_inv_smul₀ hG.ne' _
  have hv : Z • v = z := smul_inv_smul₀ hZ.ne' _
  calc
    |bil (S.left z) y g| = |bil (S.left (Z • v)) y (G • u)| := by rw [hu, hv]
    _ = (G * Z ^ 2) * |bil (S.left v) y u| := by
      rw [S.bil_left_smul]
      simp only [bil, act_smul, ip_smul_right, abs_mul, abs_of_nonneg (sq_nonneg Z), abs_of_pos hG]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h u v (box_normalize hg hG) (box_normalize hz hZ)) (by positivity)

/-- Combine the two directions without asking for uniformity in the slot or the vectors. -/
def Slices.mixedCut (S : Slices β) (y g z : β → ℝ) : ℝ :=
  max |bil (S.left z) y g| |bil (S.right z) y g|

private def unitCutValues (S : Slices β) (H : Set (β → ℝ)) (t : ℝ) : Set ℝ :=
  {r | ∃ y g z : β → ℝ, Box y 1 ∧ Box g 1 ∧ Box z 1 ∧ BiasLe H y t ∧ r = S.mixedCut y g z}

/-- Pointwise envelope: a supremum over only unit-box tests with the indicated bias cut. -/
def Slices.cutModulus (S : Slices β) (H : Set (β → ℝ)) (t : ℝ) : ℝ :=
  sSup (unitCutValues S H t)

omit [Nonempty β] in
private lemma unitCutValues_nonempty (S : Slices β) (H : Set (β → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    (unitCutValues S H t).Nonempty := by
  have h0 : Box (0 : β → ℝ) 1 := fun _ => by simp
  refine ⟨_, 0, 0, 0, h0, h0, h0, ?_, rfl⟩
  intro v _; simpa [ip, av] using ht

private lemma abs_bil_unit {k : β → β → ℝ} {M : ℝ} (hk : ∀ i j, |k i j| ≤ M)
    {y g : β → ℝ} (hy : Box y 1) (hg : Box g 1) : |bil k y g| ≤ M := by
  obtain ⟨i⟩ := ‹Nonempty β›
  have hM := (abs_nonneg _).trans (hk i i)
  exact (abs_bil k hk y g).trans ((mul_le_of_le_one_right (mul_nonneg hM (L1_nonneg y))
    (L1_le_of_box hg)).trans (mul_le_of_le_one_right hM (L1_le_of_box hy)))

private lemma unitCutValues_bddAbove {S : Slices β} {H : Set (β → ℝ)} {k t : ℝ}
    (hc : UnitCaps S k) : BddAbove (unitCutValues S H t) := by
  refine ⟨k, ?_⟩
  rintro _ ⟨y, g, z, hy, hg, hz, _, rfl⟩
  exact max_le (abs_bil_unit (hc.capL z hz) hy hg) (abs_bil_unit (hc.capR z hz) hy hg)

private theorem cutModulus_mono {S : Slices β} {H : Set (β → ℝ)} {k : ℝ} (hc : UnitCaps S k) :
    MonotoneOn (S.cutModulus H) (Set.Icc 0 1) := by
  intro t ht t' _ htt
  apply csSup_le_csSup (unitCutValues_bddAbove hc) (unitCutValues_nonempty S H ht.1)
  rintro _ ⟨y, g, z, hy, hg, hz, hb, rfl⟩
  exact ⟨y, g, z, hy, hg, hz, fun v hv => (hb v hv).trans htt, rfl⟩

omit [Nonempty β] in
/-- No compactness is needed to recover a test within a factor two of the unit cut.
Nonemptiness (the zero test) also handles a zero supremum. -/
private theorem exists_half_cut (S : Slices β) (H : Set (β → ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    ∃ y g z : β → ℝ, Box y 1 ∧ Box g 1 ∧ Box z 1 ∧ BiasLe H y t ∧
      S.cutModulus H t ≤ 2 * S.mixedCut y g z := by
  have hne := unitCutValues_nonempty S H ht
  by_cases hp : 0 < S.cutModulus H t
  · obtain ⟨_, ⟨y, g, z, hy, hg, hz, hb, rfl⟩, h⟩ := exists_lt_of_lt_csSup hne (half_lt_self hp)
    change S.cutModulus H t / 2 < S.mixedCut y g z at h
    exact ⟨y, g, z, hy, hg, hz, hb, by linarith only [h]⟩
  · obtain ⟨_, y, g, z, hy, hg, hz, hb, rfl⟩ := hne
    exact ⟨y, g, z, hy, hg, hz, hb, (le_of_not_gt hp).trans (mul_nonneg (by norm_num)
      ((abs_nonneg _).trans (le_max_left ..)))⟩

/-- The pointwise envelope controls both scalable mixed slots. Only unit entry caps are
assumed. All other powers of box sizes follow from the slice identities. -/
theorem sliceBounds_cutModulus {S : Slices β} {H : Set (β → ℝ)} {k : ℝ} (hc : UnitCaps S k) :
    SliceBounds S H k (S.cutModulus H) := by
  have hu {t : ℝ} {y g z : β → ℝ} (hy : Box y 1) (hg : Box g 1) (hz : Box z 1) (hb : BiasLe H y t) :
      S.mixedCut y g z ≤ S.cutModulus H t :=
    le_csSup (unitCutValues_bddAbove hc) ⟨y, g, z, hy, hg, hz, hb, rfl⟩
  refine ⟨cap_of_unit S hc.capL, cap_of_unit S.swap hc.capR, ?_, ?_⟩
  · intro t y g z G Z _ _ hy hb hG hg hZ hz
    exact mixed_le_of_unit S (fun _ _ hu' hv' => (le_max_left ..).trans (hu hy hu' hv' hb)) hG hg hZ hz
  · intro t y g z G Z _ _ hy hb hG hg hZ hz
    exact mixed_le_of_unit S.swap (fun _ _ hu' hv' => (le_max_right ..).trans (hu hy hu' hv' hb)) hG hg hZ hz

/-- The canonical scalar bias when the inverse is formulated directly with the dictionary. -/
def dictBias (H : Set (β → ℝ)) (y : β → ℝ) : ℝ := sSup ((fun v => |ip y v|) '' H)

omit [Nonempty β] in
/-- The pointwise cut for the canonical `Γ = dictBias` costs no normalization factor.
The bias cut itself bounds the supremum, so only nonemptiness of the dictionary is needed. -/
theorem abs_dictBias_le {H : Set (β → ℝ)} (hne : H.Nonempty) {y : β → ℝ} {t : ℝ}
    (hb : BiasLe H y t) : |dictBias H y| ≤ t := by
  have hu : ∀ r ∈ (fun v => |ip y v|) '' H, r ≤ t := fun _ ⟨v, hv, e⟩ => e ▸ hb v hv
  obtain ⟨v, hv⟩ := hne
  have h0 : 0 ≤ dictBias H y := le_csSup_of_le ⟨t, hu⟩ (Set.mem_image_of_mem _ hv) (abs_nonneg _)
  rw [abs_of_nonneg h0]
  exact csSup_le ⟨_, Set.mem_image_of_mem _ hv⟩ hu

end FiniteKernel

/-- A mixed inverse for *families*, not a modulus. A tiny bias means an eventual common
power bound for all probes of the tested vector at each index. The tiny exponents for
the two counts may depend on the entire family. Only globally unit-box vectors are tested. -/
def SequentialMixedInv (U : Ultrafilter α) (X : α → ℝ) (D : (i : α) → Slices (ι i))
    (H : (i : α) → Set (ι i → ℝ)) : Prop :=
  ∀ y g z : (i : α) → ι i → ℝ,
    (∀ i, Box (y i) 1) → (∀ i, Box (g i) 1) → (∀ i, Box (z i) 1) →
    (∃ a : ℝ, 0 < a ∧ ∀ᶠ i in U, BiasLe (H i) (y i) (X i ^ (-a))) →
    Tiny U X (fun i => bil ((D i).left (z i)) (y i) (g i)) ∧
    Tiny U X (fun i => bil ((D i).right (z i)) (y i) (g i))

omit [∀ i, Nonempty (ι i)] in
/-- Adapter for a kernel with its own scalar test `Γ`: the analytic input says
`Tiny Γ → Tiny count` on unit boxes. Comparison with the dictionary cut can lose any
subpower factor `L` (take `L = 1` and use `abs_dictBias_le` for the literal dictionary bias). -/
theorem sequentialMixedInv_of_gamma {Γ : (i : α) → (ι i → ℝ) → ℝ} {L : α → ℝ}
    (hX : Tendsto X U atTop) (hL : Subpow U X L)
    (hcut : ∀ᶠ i in U, ∀ (y : ι i → ℝ) (t : ℝ), Box y 1 → 0 < t → t ≤ 1 →
      BiasLe (H i) y t → |Γ i y| ≤ L i * t)
    (hseq : ∀ y g z : (i : α) → ι i → ℝ,
      (∀ i, Box (y i) 1) → (∀ i, Box (g i) 1) → (∀ i, Box (z i) 1) →
      Tiny U X (fun i => Γ i (y i)) →
      Tiny U X (fun i => bil ((D i).left (z i)) (y i) (g i)) ∧
      Tiny U X (fun i => bil ((D i).right (z i)) (y i) (g i))) :
    SequentialMixedInv U X D H := by
  rintro y g z hy hg hz ⟨a, ha, hb⟩
  apply hseq y g z hy hg hz
  have ht : Tiny U X (fun i => X i ^ (-a)) :=
    ⟨a, ha, (hX.eventually_ge_atTop 0).mono fun i hi => (abs_of_nonneg (Real.rpow_nonneg hi _)).le⟩
  apply (hL.mul_tiny ht hX).of_eventually_le
  filter_upwards [hcut, hb, hX.eventually_ge_atTop 1] with i hc hi hx
  exact (hc (y i) _ (hy i) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _)
    (Real.rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr ha.le)) hi).trans (le_abs_self _)

/-- For each input exponent choose one family of half-supremizers, *before* asking for
its output exponents. Thus the sequential mixed inverse gives a genuine `UnitModulus`,
without a uniform exponent assumption or an attained supremum. -/
theorem unitModulus_of_sequential (hX : Tendsto X U atTop)
    (hc : ∀ᶠ i in U, UnitCaps (D i) (K i)) (hInv : SequentialMixedInv U X D H) :
    UnitModulus U X (fun i => (D i).cutModulus (H i)) := by
  classical
  refine ⟨hc.mono fun _ hi => cutModulus_mono hi, ?_⟩
  intro a ha
  -- Use an everywhere nonnegative cut to get everywhere unit-box vectors, even off `U`.
  choose y g z hy hg hz hb hh using fun i => exists_half_cut (D i) (H i) (abs_nonneg (X i ^ (-a)))
  have he : ∀ᶠ i in U, |X i ^ (-a)| = X i ^ (-a) :=
    (hX.eventually_ge_atTop 0).mono fun _ hi => abs_of_nonneg (Real.rpow_nonneg hi _)
  obtain ⟨hL, hR⟩ := hInv y g z hy hg hz ⟨a, ha, he.mono fun i hi => by simpa only [hi] using hb i⟩
  have ht : Tiny U X (fun i => (D i).mixedCut (y i) (g i) (z i)) := hL.abs.max hR.abs hX
  obtain ⟨b, hb', hs⟩ := (Subpow.const hX 2).mul_tiny ht hX
  refine ⟨b, hb', ?_⟩
  filter_upwards [hs, he] with i hi hxi
  have h := hh i
  rw [hxi] at h
  exact h.trans ((le_abs_self _).trans hi)

/-- Ready-to-use hypotheses for `tiny_negTrial_of_atomic`, constructed from the unit degree
caps and the mixed inverse for unit-box families. No scaling law or modulus is an input. -/
theorem exists_sliceBounds_of_sequential (hX : Tendsto X U atTop)
    (hc : ∀ᶠ i in U, UnitCaps (D i) (K i)) (hInv : SequentialMixedInv U X D H) :
    ∃ Ω : α → ℝ → ℝ, UnitModulus U X Ω ∧ ∀ᶠ i in U, SliceBounds (D i) (H i) (K i) (Ω i) :=
  ⟨_, unitModulus_of_sequential hX hc hInv, hc.mono fun _ hi => sliceBounds_cutModulus hi⟩

/- ## Interface to the signed collision count -/

section Finish
open Finish773
variable {N : α → ℕ} {C : (i : α) → Count (N i)} {c : ℝ}
variable {S : (i : α) → Slices (I (N i))} {A : (i : α) → Set (I (N i) → ℝ)}

/-- Extract `Finish773.CountLower` on the actual signed interval. It is enough for the
centred diagonal slice to be a *lower bound* for `C - c * avg⁴`; an exact identity is not
needed. The error is the negative part on the particular test family, as allowed by `CountLower`. -/
theorem countLower_of_atomic (hN : Tendsto N U atTop) (hA : ∀ i, Dict (A i))
    (hK₁ : ∀ᶠ i in U, 1 ≤ K i) (hK : Subpow U (fun i => (N i : ℝ)) K)
    (hΩ : UnitModulus U (fun i => (N i : ℝ)) Ω)
    (hB : ∀ᶠ i in U, SliceBounds (S i) (A i) (K i) (Ω i))
    (hAtomic : AtomicNegTiny U (fun i => (N i : ℝ)) S A)
    (hdiag : ∀ᶠ i in U, ∀ f : I (N i) → ℝ, (∀ j, f j ∈ Set.Icc 0 1) →
      bil ((S i).left f) f f ≤ C i f - c * avg f ^ 4) : Finish773.CountLower U N C c := by
  intro f hf
  have hbox : ∀ᶠ i in U, Box (f i) 1 := Eventually.of_forall fun i j => by
    rw [abs_of_nonneg (hf i j).1]; exact (hf i j).2
  have ht := tiny_negTrial_of_atomic (tendsto_natCast_atTop_atTop.comp hN) hA hK₁ hK hΩ hB hAtomic hbox hbox
  refine ⟨_, ht, ?_⟩
  filter_upwards [hdiag] with i hi
  have h := hi (f i) (hf i)
  have h' : -bil ((S i).left (f i)) (f i) (f i) ≤ negTrial (S i) (f i) (f i) := le_max_right ..
  linarith

/-- End-to-end version when the concrete kernel supplies sequential mixed INV instead of
`Ω`. In particular this conclusion feeds directly into `Finish773.eventual_saving_of_counts`. -/
theorem countLower_of_sequential_atomic (hN : Tendsto N U atTop) (hA : ∀ i, Dict (A i))
    (hK₁ : ∀ᶠ i in U, 1 ≤ K i) (hK : Subpow U (fun i => (N i : ℝ)) K)
    (hcaps : ∀ᶠ i in U, UnitCaps (S i) (K i))
    (hInv : SequentialMixedInv U (fun i => (N i : ℝ)) S A)
    (hAtomic : AtomicNegTiny U (fun i => (N i : ℝ)) S A)
    (hdiag : ∀ᶠ i in U, ∀ f : I (N i) → ℝ, (∀ j, f j ∈ Set.Icc 0 1) →
      bil ((S i).left f) f f ≤ C i f - c * avg f ^ 4) : Finish773.CountLower U N C c := by
  obtain ⟨Ω, hΩ, hB⟩ := exists_sliceBounds_of_sequential (tendsto_natCast_atTop_atTop.comp hN) hcaps hInv
  exact countLower_of_atomic hN hA hK₁ hK hΩ hB hAtomic hdiag

end Finish
end
end Erdos773.Native
