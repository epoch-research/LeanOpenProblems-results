import Mathlib

/-!
# Counting signed cofactors on a rational graph

At prime slope `P`, `x a b P` is the canonical representative of `a/b` modulo `P`.
An integral ordinate `(m*P+a)/b` in the specified window determines a unique admissible
natural index. Its tests at *all* small moduli, including primes dividing `b`, are exactly
the integer divisibility tests with modulus `b*p`. This lets us count successful pairs
`(m,P)` by marked indices at each slope, without counting mark witnesses.
-/

namespace Erdos970.GraphPair1

open scoped BigOperators

/-- The representative of `a/b` in `[0,P)` at prime slope `P`. Writing division as
multiplication by the `ZMod` inverse makes `x` independent of a primality proof. -/
def x (a : ℤ) (b P : ℕ) : ℕ := ((a : ZMod P) * (b : ZMod P)⁻¹).val

/-- The actual natural ordinate at graph index `j`. -/
def site (a : ℤ) (b P j : ℕ) : ℕ := x a b P + P * j

/-- Signed Euclidean quotient; we use its exact value when `b ∣ m*P+a`. -/
def ordinate (a : ℤ) (b P : ℕ) (m : ℤ) : ℤ := (m * P + a) / b

/-- Index chosen without a witness or a sign assumption on `m`. -/
def index (a : ℤ) (b P : ℕ) (m : ℤ) : ℕ := (ordinate a b P m / P).toNat

/-- Guards on the terminal prime in the dyadic interval. -/
def Slope (b : ℕ) (R : ℝ) (P : ℕ) : Prop :=
  P.Prime ∧ b < P ∧ R ≤ (P : ℝ) ∧ (P : ℝ) ≤ 2 * R

/-- The half-open source window on the *signed* product `m*P`. -/
def InWindow (a : ℤ) (b : ℕ) (R Q : ℝ) (m : ℤ) (P : ℕ) : Prop :=
  b * R * Q / 4 - a < (m : ℝ) * P ∧ (m : ℝ) * P ≤ b * R * Q / 2 - a

/-- A cofactor hits the given label. In particular the modulus is `b*p`, not `p`. -/
def hits (a : ℤ) (b : ℕ) (c : ℕ → ℕ) (m : ℤ) (P p : ℕ) : Prop :=
  (b : ℤ) * p ∣ a + m * P - (b : ℤ) * c p

variable {a m m₁ m₂ n : ℤ} {b P p j : ℕ} {R Q : ℝ} {c : ℕ → ℕ}

theorem x_eq_val_div [Fact P.Prime] : x a b P = ((a : ZMod P) / b).val := by
  rw [x, div_eq_mul_inv]

theorem x_lt (hP : 0 < P) : x a b P < P := by
  let : NeZero P := ⟨hP.ne'⟩
  exact ZMod.val_lt _

theorem modEq_x_iff (hb : 0 < b) (hP : P.Prime) (hbP : b < P) :
    n ≡ (x a b P : ℤ) [ZMOD (P : ℤ)] ↔ (b : ℤ) * n ≡ a [ZMOD (P : ℤ)] := by
  let : NeZero P := ⟨hP.ne_zero⟩
  have hu := ZMod.coe_mul_inv_eq_one b
    (hP.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hb hbP)).symm
  rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_natCast, Int.cast_mul, x, ZMod.natCast_zmod_val]
  constructor
  · intro h
    rw [h, mul_left_comm, hu, mul_one]
  · intro h
    rw [← h, mul_right_comm, hu, one_mul]

theorem x_solves (hb : 0 < b) (hP : P.Prime) (hbP : b < P) :
    (b : ℤ) * x a b P ≡ a [ZMOD (P : ℤ)] :=
  (modEq_x_iff hb hP hbP).mp (Int.ModEq.refl _)

theorem x_unique {y : ℕ} (hb : 0 < b) (hP : P.Prime) (hbP : b < P) (hy : y < P)
    (h : (b : ℤ) * y ≡ a [ZMOD (P : ℤ)]) : y = x a b P :=
  (Int.natCast_modEq_iff.mp ((modEq_x_iff hb hP hbP).mpr h)).eq_of_lt_of_lt hy (x_lt hP.pos)

theorem mul_ordinate_eq (hd : (b : ℤ) ∣ m * P + a) :
    (b : ℤ) * ordinate a b P m = m * P + a := Int.mul_ediv_cancel' hd

theorem ordinate_modEq_x (hb : 0 < b) (hP : P.Prime) (hbP : b < P)
    (hd : (b : ℤ) ∣ m * P + a) : ordinate a b P m ≡ (x a b P : ℤ) [ZMOD (P : ℤ)] := by
  apply (modEq_x_iff hb hP hbP).mpr
  rw [mul_ordinate_eq hd, Int.modEq_iff_dvd]
  exact ⟨-m, by ring⟩

/-- Reconstruction by the canonical index, including ordinate zero. -/
theorem ordinate_eq_site_index (hb : 0 < b) (hP : P.Prime) (hbP : b < P)
    (hd : (b : ℤ) ∣ m * P + a) (hn : 0 ≤ ordinate a b P m) :
    ordinate a b P m = (site a b P (index a b P m) : ℤ) := by
  have hrem : ordinate a b P m % P = (x a b P : ℤ) :=
    calc
      _ = (x a b P : ℤ) % P := ordinate_modEq_x hb hP hbP hd
      _ = _ := Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (x_lt hP.pos))
  simp only [site, Nat.cast_add, Nat.cast_mul, index,
    Int.toNat_of_nonneg (Int.ediv_nonneg hn (Int.natCast_nonneg P)), ← hrem]
  exact (Int.emod_add_mul_ediv _ _).symm

theorem site_injective (hP : 0 < P) : Function.Injective (site a b P) :=
  fun _ _ h ↦ Nat.mul_left_cancel hP (Nat.add_left_cancel h)

/-- The split window and the original window on the quotient are interchangeable. -/
theorem inWindow_iff_ordinate (hb : 0 < b) (hd : (b : ℤ) ∣ m * P + a) :
    InWindow a b R Q m P ↔
      R * Q / 4 < (ordinate a b P m : ℝ) ∧ (ordinate a b P m : ℝ) ≤ R * Q / 2 := by
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have he : (b : ℝ) * (ordinate a b P m : ℝ) = (m : ℝ) * P + a := by
    exact_mod_cast mul_ordinate_eq hd
  unfold InWindow
  rw [← mul_lt_mul_iff_right₀ hb' (b := R * Q / 4),
    ← mul_le_mul_iff_right₀ hb' (b := (ordinate a b P m : ℝ)), he]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]

/-- Window bounds for any represented index; no assumption on how the index was found. -/
theorem mem_Icc_of_site_window (hR : 1 ≤ R) (hQ : 16 ≤ Q) (hP : Slope b R P)
    (hlo : R * Q / 4 < (site a b P j : ℝ)) (hhi : (site a b P j : ℝ) ≤ R * Q / 2) :
    j ∈ Finset.Icc 1 (⌊Q⌋₊ - 2) := by
  obtain ⟨hp, _, hRP, hPR⟩ := hP
  have hR₀ : 0 ≤ R := by linarith only [hR]
  have hQ₀ : 0 ≤ Q := by linarith only [hQ]
  have hP₀ : 0 < (P : ℝ) := Nat.cast_pos.mpr hp.pos
  refine Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ?_, ?_⟩
  · rintro rfl
    simp only [site, Nat.mul_zero, Nat.add_zero] at hlo
    have hx : (x a b P : ℝ) < P := by exact_mod_cast x_lt hp.pos
    linarith only [hlo, hx, hPR, mul_le_mul_of_nonneg_left hQ hR₀, hR₀]
  · have hj : (j : ℝ) ≤ Q / 2 := (mul_le_mul_iff_right₀ hP₀).mp (by
      simp only [site, Nat.cast_add, Nat.cast_mul] at hhi
      linarith only [hhi, Nat.cast_nonneg (α := ℝ) (x a b P),
        mul_le_mul_of_nonneg_right hRP hQ₀])
    have hf : j + 2 ≤ ⌊Q⌋₊ := Nat.le_floor (by push_cast; linarith only [hj, hQ])
    omega

/-- Explicit natural index and its range, directly from a bound on the quotient. -/
theorem index_spec (hb : 0 < b) (hR : 1 ≤ R) (hQ : 16 ≤ Q) (hP : Slope b R P)
    (hd : (b : ℤ) ∣ m * P + a) (hlo : R * Q / 4 < (ordinate a b P m : ℝ))
    (hhi : (ordinate a b P m : ℝ) ≤ R * Q / 2) :
    index a b P m ∈ Finset.Icc 1 (⌊Q⌋₊ - 2) ∧
      ordinate a b P m = (site a b P (index a b P m) : ℤ) := by
  have hR₀ : 0 ≤ R := by linarith only [hR]
  have hQ₀ : 0 ≤ Q := by linarith only [hQ]
  have hn : 0 ≤ (ordinate a b P m : ℝ) := (by positivity : 0 ≤ R * Q / 4).trans hlo.le
  have he := ordinate_eq_site_index hb hP.1 hP.2.1 hd (by exact_mod_cast hn)
  have he' : (ordinate a b P m : ℝ) = (site a b P (index a b P m) : ℝ) := by exact_mod_cast he
  exact ⟨mem_Icc_of_site_window hR hQ hP (he' ▸ hlo) (he' ▸ hhi), he⟩

/-- Split-window version of `index_spec`, requiring no divisions or casts of a quotient
in the hypotheses. -/
theorem index_spec_of_inWindow (hb : 0 < b) (hR : 1 ≤ R) (hQ : 16 ≤ Q) (hP : Slope b R P)
    (hd : (b : ℤ) ∣ m * P + a) (hw : InWindow a b R Q m P) :
    index a b P m ∈ Finset.Icc 1 (⌊Q⌋₊ - 2) ∧
      ordinate a b P m = (site a b P (index a b P m) : ℤ) := by
  obtain ⟨hlo, hhi⟩ := (inWindow_iff_ordinate hb hd).mp hw
  exact index_spec hb hR hQ hP hd hlo hhi

/-- Unique natural index; in particular boundary sites are not counted twice. -/
theorem existsUnique_index (hb : 0 < b) (hR : 1 ≤ R) (hQ : 16 ≤ Q) (hP : Slope b R P)
    (hd : (b : ℤ) ∣ m * P + a) (hlo : R * Q / 4 < (ordinate a b P m : ℝ))
    (hhi : (ordinate a b P m : ℝ) ≤ R * Q / 2) :
    ∃! j : ℕ, j ∈ Finset.Icc 1 (⌊Q⌋₊ - 2) ∧ ordinate a b P m = (site a b P j : ℤ) := by
  obtain ⟨hj, he⟩ := index_spec hb hR hQ hP hd hlo hhi
  exact ⟨_, ⟨hj, he⟩, fun j hj' ↦ site_injective hP.1.pos (Int.ofNat_inj.mp (hj'.2.symm.trans he))⟩

/-- Congruence form of the lifted cylinder on the source side. -/
theorem hits_iff_modEq : hits a b c m P p ↔
    (b : ℤ) * c p ≡ a + m * P [ZMOD (b : ℤ) * p] := Int.modEq_iff_dvd.symm

/-- The modulus `b*p` gives the exact ordinate test, also when `p ∣ b`. -/
theorem ordinate_modEq_iff_hits (hb : 0 < b) (hd : (b : ℤ) ∣ m * P + a) :
    ordinate a b P m ≡ (c p : ℤ) [ZMOD (p : ℤ)] ↔ hits a b c m P p := by
  have he : a + m * P - (b : ℤ) * c p = (b : ℤ) * (ordinate a b P m - c p) := by
    rw [mul_sub, mul_ordinate_eq hd, add_comm]
  rw [Int.modEq_comm, Int.modEq_iff_dvd, hits, he, mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hb.ne')]

theorem site_modEq_iff_hits (hb : 0 < b) (hd : (b : ℤ) ∣ m * P + a)
    (hj : ordinate a b P m = (site a b P j : ℤ)) :
    (site a b P j : ℤ) ≡ (c p : ℤ) [ZMOD (p : ℤ)] ↔ hits a b c m P p :=
  hj ▸ ordinate_modEq_iff_hits hb hd

theorem site_natModEq_iff_hits (hb : 0 < b) (hd : (b : ℤ) ∣ m * P + a)
    (hj : ordinate a b P m = (site a b P j : ℤ)) :
    site a b P j ≡ c p [MOD p] ↔ hits a b c m P p :=
  Int.natCast_modEq_iff.symm.trans (site_modEq_iff_hits hb hd hj)

/-- At an aligned test prime away from `b` and `P`, the test simplifies to `p ∣ m`.
Use `hits` itself, not this simplification, at a prime dividing the denominator. -/
theorem hits_iff_dvd_cofactor_of_aligned (hb : 0 < b) (hd : (b : ℤ) ∣ m * P + a)
    (hp : p.Prime) (hpb : ¬ p ∣ b) (hpP : ¬ p ∣ P)
    (ha : (b : ℤ) * c p ≡ a [ZMOD (p : ℤ)]) : hits a b c m P p ↔ (p : ℤ) ∣ m := by
  have hprime := Nat.prime_iff_prime_int.mp hp
  have hpb' : ¬ (p : ℤ) ∣ b := fun h ↦ hpb (Int.natCast_dvd_natCast.mp h)
  have hpP' : ¬ (p : ℤ) ∣ P := fun h ↦ hpP (Int.natCast_dvd_natCast.mp h)
  calc
    hits a b c m P p ↔ (p : ℤ) ∣ ordinate a b P m - c p :=
      (ordinate_modEq_iff_hits hb hd).symm.trans (Int.modEq_comm.trans Int.modEq_iff_dvd)
    _ ↔ (p : ℤ) ∣ (b : ℤ) * (ordinate a b P m - c p) := by rw [hprime.dvd_mul, or_iff_right hpb']
    _ ↔ (p : ℤ) ∣ (a - (b : ℤ) * c p) + m * P := by rw [mul_sub, mul_ordinate_eq hd]; ring_nf
    _ ↔ (p : ℤ) ∣ m := by rw [dvd_add_right (Int.modEq_iff_dvd.mp ha), hprime.dvd_mul, or_iff_left hpP']

/-- At a fixed slope a represented site determines the signed cofactor, not just its
residue class. -/
theorem cofactor_eq_of_site_eq (hP : 0 < P) (hd₁ : (b : ℤ) ∣ m₁ * P + a)
    (hd₂ : (b : ℤ) ∣ m₂ * P + a) (he : ordinate a b P m₁ = ordinate a b P m₂) : m₁ = m₂ := by
  apply (mul_left_inj' (Int.natCast_ne_zero.mpr hP.ne')).mp
  apply add_right_cancel (b := a)
  rw [← mul_ordinate_eq hd₁, ← mul_ordinate_eq hd₂, he]

theorem eq_of_index_eq (hb : 0 < b) (hP : P.Prime) (hbP : b < P)
    (hd₁ : (b : ℤ) ∣ m₁ * P + a) (hd₂ : (b : ℤ) ∣ m₂ * P + a)
    (hn₁ : 0 ≤ ordinate a b P m₁) (hn₂ : 0 ≤ ordinate a b P m₂)
    (h : index a b P m₁ = index a b P m₂) : m₁ = m₂ := by
  apply cofactor_eq_of_site_eq hP.pos hd₁ hd₂
  rw [ordinate_eq_site_index hb hP hbP hd₁ hn₁, h, ← ordinate_eq_site_index hb hP hbP hd₂ hn₂]

/-- Source conditions for one pair. Any further aligned-cofactor restrictions may be
imposed by thinning this relation; see `double_count_of_subset`. -/
def Success (a : ℤ) (b : ℕ) (R Q : ℝ) (c : ℕ → ℕ) (F E : Finset ℕ) (m : ℤ) (P : ℕ) : Prop :=
  Slope b R P ∧ (b : ℤ) ∣ m * P + a ∧ InWindow a b R Q m P ∧
    (∀ p ∈ F, ¬ hits a b c m P p) ∧ ∃ p ∈ E, hits a b c m P p

/-- Slopes counted for one signed cofactor. -/
noncomputable def successfulPrimes (a : ℤ) (b : ℕ) (R Q : ℝ) (c : ℕ → ℕ)
    (F E S : Finset ℕ) (m : ℤ) : Finset ℕ := by
  classical
  exact S.filter (Success a b R Q c F E m)

/-- Natural indices that really miss every label from `F` and hit a label from `E`.
No witness from `E` is part of the counted object. -/
noncomputable def markedIndices (a : ℤ) (b : ℕ) (Q : ℝ) (c : ℕ → ℕ)
    (F E : Finset ℕ) (P : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (⌊Q⌋₊ - 2)).filter fun j ↦
    (∀ p ∈ F, ¬ site a b P j ≡ c p [MOD p]) ∧ ∃ p ∈ E, site a b P j ≡ c p [MOD p]

variable {F E S : Finset ℕ}

@[simp] theorem mem_successfulPrimes : P ∈ successfulPrimes a b R Q c F E S m ↔
    P ∈ S ∧ Success a b R Q c F E m P := by
  classical
  exact Finset.mem_filter

@[simp] theorem mem_markedIndices : j ∈ markedIndices a b Q c F E P ↔
    j ∈ Finset.Icc 1 (⌊Q⌋₊ - 2) ∧
    (∀ p ∈ F, ¬ site a b P j ≡ c p [MOD p]) ∧ ∃ p ∈ E, site a b P j ≡ c p [MOD p] :=
  Finset.mem_filter

/-- Turn a successful cofactor pair into a marked natural index and recover the exact
integer ordinate there. -/
theorem Success.index_marked (h : Success a b R Q c F E m P) (hb : 0 < b)
    (hR : 1 ≤ R) (hQ : 16 ≤ Q) : index a b P m ∈ markedIndices a b Q c F E P ∧
    ordinate a b P m = (site a b P (index a b P m) : ℤ) := by
  obtain ⟨hP, hd, hw, hF, p, hp, hE⟩ := h
  obtain ⟨hj, he⟩ := index_spec_of_inWindow hb hR hQ hP hd hw
  refine ⟨mem_markedIndices.mpr ⟨hj, fun q hq hh ↦ ?_, p, hp, ?_⟩, he⟩
  · exact hF q hq ((site_natModEq_iff_hits hb hd he).mp hh)
  · exact (site_natModEq_iff_hits hb hd he).mpr hE

/-- Fiber injection at a fixed slope, on all integral cofactors in the window
(regardless of marks or any other thinning). -/
theorem index_injOn (hb : 0 < b) (hR : 1 ≤ R) (hQ : 16 ≤ Q) (hP : Slope b R P) :
    Set.InjOn (index a b P) {m | (b : ℤ) ∣ m * P + a ∧ InWindow a b R Q m P} := by
  rintro m₁ ⟨hd₁, hw₁⟩ m₂ ⟨hd₂, hw₂⟩ h
  apply cofactor_eq_of_site_eq hP.1.pos hd₁ hd₂
  rw [(index_spec_of_inWindow hb hR hQ hP hd₁ hw₁).2, h,
    ← (index_spec_of_inWindow hb hR hQ hP hd₂ hw₂).2]

/-- Count each successful pair once. Both input finsets are arbitrary: the prime and
range guards on the left are inside `Success`. -/
theorem double_count (hb : 0 < b) (hR : 1 ≤ R) (hQ : 16 ≤ Q) (M : Finset ℤ) (S : Finset ℕ) :
    (∑ m ∈ M, (successfulPrimes a b R Q c F E S m).card) ≤
      ∑ P ∈ S, (markedIndices a b Q c F E P).card := by
  classical
  let r := Success a b R Q c F E
  calc
    _ = ∑ P ∈ S, (M.bipartiteBelow r P).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ _ := by
      refine Finset.sum_le_sum fun P _ ↦ Finset.card_le_card_of_injOn (index a b P) ?_ ?_
      · intro m hm
        have hs : Success a b R Q c F E m P := (Finset.mem_filter.mp hm).2
        exact (hs.index_marked hb hR hQ).1
      · intro m₁ h₁ m₂ h₂ he
        have hs₁ : Success a b R Q c F E m₁ P := (Finset.mem_filter.mp h₁).2
        have hs₂ : Success a b R Q c F E m₂ P := (Finset.mem_filter.mp h₂).2
        exact index_injOn hb hR hQ hs₁.1 ⟨hs₁.2.1, hs₁.2.2.1⟩ ⟨hs₂.2.1, hs₂.2.2.1⟩ he

/-- Caller adapter: extra source, alignment, or prime-cylinder requirements may depend
on both `m` and `P`. Only the inclusion on the cofactors in `M` is needed. -/
theorem double_count_of_subset (hb : 0 < b) (hR : 1 ≤ R) (hQ : 16 ≤ Q) (M : Finset ℤ)
    (S : Finset ℕ) (A : ℤ → Finset ℕ)
    (hA : ∀ m ∈ M, A m ⊆ successfulPrimes a b R Q c F E S m) :
    (∑ m ∈ M, (A m).card) ≤ ∑ P ∈ S, (markedIndices a b Q c F E P).card :=
  (Finset.sum_le_sum fun m hm ↦ Finset.card_le_card (hA m hm)).trans (double_count hb hR hQ M S)

end Erdos970.GraphPair1
