import Submission.QuadData

/-!
# Libraries of quadratic radius keys

We count occurrences in the increasing local index of each row. Over the integers,
or modulo a good prime, a quadratic with nonzero leading coefficient cannot take
one value at three distinct indices. This bounds key multiplicities on every block.
`modLib` enumerates residue coefficients after translation to the block origin;
`longLib` reconstructs the linear coefficient from the first two exact radii.
-/

namespace E138
open Finset

private theorem cast_quad {K : Type*} [Ring K] {v H j : ℕ} {a b : ℤ}
    (he : (v : ℤ) = H * (j : ℤ) ^ 2 + b * j + a) :
    (v : K) = H * (j : K) ^ 2 + (b : K) * j + a := by
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
    congrArg (fun x : ℤ => (x : K)) he

/-- Subtract two pairs of equal values; this does not require division by 2. -/
private theorem no_three {K : Type*} [CommRing K] [IsDomain K] {A B C u v w : K}
    (hA : A ≠ 0) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h₁ : A*u^2 + B*u + C = A*v^2 + B*v + C)
    (h₂ : A*u^2 + B*u + C = A*w^2 + B*w + C) : False := by
  have factor (x y : K) (hne : x ≠ y) (he : A*x^2 + B*x + C = A*y^2 + B*y + C) :
      A*(x+y) + B = 0 := by
    have h : (x-y)*(A*(x+y)+B) = 0 := by linear_combination he
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have h : A*(v-w) = 0 := by linear_combination factor u v huv h₁ - factor u w huw h₂
  exact sub_ne_zero.mpr hvw ((mul_eq_zero.mp h).resolve_left hA)

/-- Restrict a count supported on row `z` to that row's enumeration. -/
private theorem ct_on_row {Z : Type*} {k : ℕ} (w : Fin k → Z) (z : Z)
    (P : Fin k → Prop) (hz : ∀ t, P t → w t = z) :
    ct P = ct (fun j => P (idx w z j)) := by
  classical
  have hs : univ.filter P = (fiber w z).filter P := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_fiber]
    exact ⟨fun ht => ⟨hz t ht, ht⟩, And.right⟩
  have he := congrArg (fun s : Finset (Fin k) => (s.filter P).card)
    ((fiber w z).map_orderEmbOfFin_univ rfl)
  rw [filter_map, card_map] at he
  exact (congrArg Finset.card hs).trans he.symm

/-- A common incidence argument, with the radius and local index read in `K`. -/
private theorem ct_le_two_of_quad {Z K : Type*} [CommRing K] [IsDomain K]
    {k R H : ℕ} {w : Fin k → Z} {q : Fin k → Fin (R+1)} (hQ : QuadRows w q H)
    (z : Z) (y : K) (P : Fin k → Prop) (hz : ∀ t, P t → w t = z)
    (hy : ∀ t, P t → ((q t).val : K) = y) (hH : (H : K) ≠ 0)
    (hinj : Function.Injective (fun j : Fin (freq w z) => (j.val : K))) : ct P ≤ 2 := by
  classical
  by_contra! hct
  have hfreq : ct P ≤ freq w z := ct_mono hz
  obtain ⟨a, b, hrow⟩ := hQ z (by omega)
  rw [ct_on_row w z P hz] at hct
  have eval {j : Fin (freq w z)} (hj : j ∈ univ.filter (fun i => P (idx w z i))) :
      (H : K) * (j.val : K)^2 + (b : K) * j.val + a = y :=
    (cast_quad (hrow j)).symm.trans (hy _ (mem_filter.mp hj).2)
  obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := two_lt_card_iff.mp hct
  exact no_three hH (hinj.ne hij) (hinj.ne hil) (hinj.ne hjl)
    ((eval hi).trans (eval hj).symm) ((eval hi).trans (eval hl).symm)

/-- An exact key occurs at most twice in the entire word. -/
theorem ct_fullKey_le_two {Z : Type*} {k R H : ℕ} {w : Fin k → Z} {q : Fin k → Fin (R+1)}
    (hQ : QuadRows w q H) (hH : 0 < H) (x : Z × Fin (R+1)) :
    ct (fun t => fullKey w q t = x) ≤ 2 := by
  apply ct_le_two_of_quad hQ x.1 (x.2.val : ℤ) _
    (fun _ h => congrArg Prod.fst h) (fun _ h => congrArg (fun p => (p.2.val : ℤ)) h)
  · exact_mod_cast hH.ne'
  · intro i j he
    exact Fin.ext (Int.ofNat_inj.mp he)

/-- When `ell ≤ E`, storing the least residue in `Fin (E+1)` does not change it. -/
private theorem cast_residue {ell E : ℕ} (hp : 0 < ell) (hE : ell ≤ E) (v : ℕ) :
    ((residue E ell v).val : ZMod ell) = v := by
  let : NeZero ell := ⟨hp.ne'⟩
  change (((v % ell) % (E+1) : ℕ) : ZMod ell) = v
  rw [Nat.mod_eq_of_lt ((Nat.mod_lt v hp).trans (Nat.lt_succ_of_le hE)),
    ← ZMod.val_natCast, ZMod.natCast_zmod_val]

/-- Incidence at a modular key only needs the prime assumptions on *its own* row. -/
theorem ct_modKey_le_two {Z : Type*} {k R H E : ℕ} {w : Fin k → Z} {q : Fin k → Fin (R+1)}
    (hQ : QuadRows w q H) (ell : Z → ℕ) (x : Z × Fin (E+1)) (hp : (ell x.1).Prime)
    (hk : k < ell x.1) (hE : ell x.1 ≤ E) (hH : ¬ ell x.1 ∣ H) :
    ct (fun t => modKey E ell w q t = x) ≤ 2 := by
  let : Fact (ell x.1).Prime := ⟨hp⟩
  apply ct_le_two_of_quad hQ x.1 (x.2.val : ZMod (ell x.1)) _ (fun _ h => congrArg Prod.fst h)
  · intro t ht
    have hz : w t = x.1 := congrArg Prod.fst ht
    have he : residue E (ell (w t)) (q t).val = x.2 := congrArg Prod.snd ht
    rw [hz] at he
    rw [← he, cast_residue hp.pos hE]
  · exact fun he => hH ((ZMod.natCast_eq_zero_iff _ _).mp he)
  · have hf : freq w x.1 ≤ k := by simpa using (fiber w x.1).card_le_univ
    intro i j he
    exact Fin.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mp he).eq_of_lt_of_lt
      ((i.isLt.trans_le hf).trans hk) ((j.isLt.trans_le hf).trans hk))

/-- Singleton and absent rows need no arithmetic hypotheses. -/
theorem ct_modKey_le_two_of_repeated {Z : Type*} {k R H E : ℕ} {w : Fin k → Z}
    {q : Fin k → Fin (R+1)} (hQ : QuadRows w q H) (ell : Z → ℕ)
    (good : ∀ z, 2 ≤ freq w z → (ell z).Prime ∧ k < ell z ∧ ell z ≤ E ∧ ¬ ell z ∣ H)
    (x : Z × Fin (E+1)) : ct (fun t => modKey E ell w q t = x) ≤ 2 := by
  by_cases hr : 2 ≤ freq w x.1
  · obtain ⟨hp, hk, hE, hH⟩ := good x.1 hr
    exact ct_modKey_le_two hQ ell x hp hk hE hH
  · have hc : ct (fun t => modKey E ell w q t = x) ≤ freq w x.1 :=
      ct_mono (fun _ ht => congrArg Prod.fst ht)
    omega

/-- On an injectively indexed block, an incidence bound of two gives the lower
length bound for the set of keys. `P` can include a fixed row tag. -/
private theorem image_lengths {U : Type*} [DecidableEq U] {n k : ℕ} (f : Fin n → U)
    (i : Fin n → Fin k) (hi : Function.Injective i) (P : U → Fin k → Prop)
    (hf : ∀ j, P (f j) (i j)) (hP : ∀ x, ct (P x) ≤ 2) :
    n ≤ 2 * (univ.image f).card ∧ (univ.image f).card ≤ n := by
  classical
  have hle (x : U) : (univ.filter (fun j => f j = x)).card ≤ 2 := by
    refine le_trans ?_ (hP x)
    refine card_le_card_of_injOn i ?_ hi.injOn
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2 ▸ hf j⟩
  refine ⟨?_, card_image_le.trans (by simp)⟩
  simpa using card_le_mul_card_image (f := f) univ 2 (fun x _ => hle x)

/-- At most `⌊L/2⌋` keys can occur twice or more in a block. On a good
quadratic block these are exactly the keys that occur twice. -/
theorem card_repeated_keys_le_half {U : Type*} [DecidableEq U] {L : ℕ} (f : Fin L → U) :
    ((univ.image f).filter fun x => 2 ≤ ct (fun j => f j = x)).card ≤ L / 2 := by
  let dup := (univ.image f).filter fun x => 2 ≤ ct (fun j => f j = x)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  calc
    dup.card * 2 = ∑ _x ∈ dup, 2 := by simp
    _ ≤ ∑ x ∈ dup, ct (fun j => f j = x) := sum_le_sum fun x hx => (mem_filter.mp hx).2
    _ = (univ.filter fun j => f j ∈ dup).card := by
      rw [← sum_card_fiberwise_eq_card_filter univ dup f]
      exact sum_congr rfl fun x _ => congrArg Finset.card (filter_congr_decidable univ _ _)
    _ ≤ L := (card_filter_le ..).trans (by simp)

/-- Value set on `0, …, L-1`, with one residue representative per coefficient. -/
private def modValues (E ell L : ℕ) (c : Fin ell × Fin ell × Fin ell) : Finset (Fin (E+1)) :=
  univ.image fun j : Fin L => residue E ell (c.1.val * j.val^2 + c.2.1.val * j.val + c.2.2.val)

/-- All modular quadratic blocks whose key set has size between `L/2` and `L`
(the lower bound is rounded *up*). -/
def modLib (E ell L : ℕ) : Finset (Finset (Fin (E+1))) :=
  (univ.image (modValues E ell L)).filter fun s => L ≤ 2 * s.card ∧ s.card ≤ L

theorem modLib_card_le (E ell L : ℕ) : (modLib E ell L).card ≤ ell^3 := calc
  _ ≤ (univ.image (modValues E ell L)).card := card_filter_le ..
  _ ≤ (univ : Finset (Fin ell × Fin ell × Fin ell)).card := card_image_le
  _ = _ := by simp; ring

theorem modLib_lengths {E ell L : ℕ} {s : Finset (Fin (E+1))} (hs : s ∈ modLib E ell L) :
    L ≤ 2 * s.card ∧ s.card ≤ L := (mem_filter.mp hs).2

/-- Any shifted block in an actual quadratic row is in the modular library. -/
theorem blockKeys_mem_modLib {Z : Type*} {k R H E ell j0 L : ℕ} {w : Fin k → Z}
    {q : Fin k → Fin (R+1)} (hQ : QuadRows w q H) (z : Z) (hj : j0 + L ≤ freq w z)
    (hL : 2 ≤ L) (hp : ell.Prime) (hk : k < ell) (hE : ell ≤ E) (hH : ¬ ell ∣ H) :
    blockKeys w q z E ell j0 L hj ∈ modLib E ell L := by
  let : NeZero ell := ⟨hp.pos.ne'⟩
  let localIdx (j : Fin L) : Fin (freq w z) := ⟨j0 + j.val, by omega⟩
  let time (j : Fin L) := idx w z (localIdx j)
  let key (j : Fin L) := residue E ell (q (time j)).val
  change univ.image key ∈ modLib E ell L
  apply mem_filter.mpr
  constructor
  · obtain ⟨a, b, hrow⟩ := hQ z (by omega)
    let rep (v : ZMod ell) : Fin ell := ⟨v.val, v.val_lt⟩
    have hrep (v : ZMod ell) : ((rep v).val : ZMod ell) = v := ZMod.natCast_zmod_val v
    -- Q(j0+j) has these three coefficients as a polynomial in j.
    let A : ZMod ell := H
    let B : ZMod ell := 2 * A * j0 + b
    let C : ZMod ell := A * (j0 : ZMod ell)^2 + (b : ZMod ell) * j0 + a
    refine mem_image.mpr ⟨(rep A, rep B, rep C), mem_univ _, ?_⟩
    apply image_congr
    intro j _
    apply congrArg (Fin.ofNat (E+1))
    apply (ZMod.natCast_eq_natCast_iff' _ _ ell).mp
    change (((rep A).val * j.val^2 + (rep B).val * j.val + (rep C).val : ℕ) : ZMod ell) =
      ((q (time j)).val : ZMod ell)
    rw [cast_quad (K := ZMod ell) (hrow (localIdx j))]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hrep, localIdx, A, B, C]
    ring
  · refine image_lengths key time ?_ (fun u t => modKey E (fun _ => ell) w q t = (z, u))
      (fun j => ?_) (fun u => ct_modKey_le_two hQ (fun _ => ell) (z, u) hp hk hE hH)
    · intro i j hij
      exact Fin.ext (Nat.add_left_cancel (Fin.ext_iff.mp ((idx w z).injective hij)))
    · exact Prod.ext (idx_mem w z (localIdx j)) rfl

/-- Parameters are the row tag, `H - 1`, `Q(0)` and `Q(1)`. -/
private abbrev LongParam (Z : Type*) (R : ℕ) := Z × Fin R × Fin (R+1) × Fin (R+1)

private def longEval {Z : Type*} {R : ℕ} (p : LongParam Z R) (j : ℕ) : ℤ :=
  let (_, d, u, v) := p
  let h : ℤ := (d.val : ℤ) + 1
  h * (j : ℤ)^2 + ((v.val : ℤ) - h - u.val) * j + u.val

/-- Do not admit blocks that would need to wrap or truncate an out-of-range radius. -/
private def longParams (Z : Type*) [Fintype Z] (R T : ℕ) : Finset (LongParam Z R) :=
  univ.filter fun p => ∀ j : Fin T, 0 ≤ longEval p j.val ∧ longEval p j.val ≤ (R : ℤ)

private def longValues {Z : Type*} [DecidableEq Z] {R : ℕ} (T : ℕ) (p : LongParam Z R) :
    Finset (Z × Fin (R+1)) :=
  univ.image fun j : Fin T => (p.1, Fin.ofNat (R+1) (longEval p j.val).toNat)

/-- Initial value sets of in-range positive-height quadratics, tagged by their row. -/
def longLib (Z : Type*) [Fintype Z] [DecidableEq Z] (R T : ℕ) :
    Finset (Finset (Z × Fin (R+1))) :=
  ((longParams Z R T).image (longValues T)).filter fun s => T ≤ 2 * s.card ∧ s.card ≤ T

/-- The parameters cost just `R * (R+1)^2` possibilities per row. -/
theorem longLib_card_le_params (Z : Type*) [Fintype Z] [DecidableEq Z] (R T : ℕ) :
    (longLib Z R T).card ≤ Fintype.card Z * (R * (R+1)^2) := calc
  _ ≤ ((longParams Z R T).image (longValues T)).card := card_filter_le ..
  _ ≤ (longParams Z R T).card := card_image_le
  _ ≤ (univ : Finset (LongParam Z R)).card := card_filter_le ..
  _ = _ := by simp [LongParam, pow_two]

theorem longLib_card_le (Z : Type*) [Fintype Z] [DecidableEq Z] (R T : ℕ) :
    (longLib Z R T).card ≤ Fintype.card Z * (10*R+10)^4 := by
  refine (longLib_card_le_params Z R T).trans (Nat.mul_le_mul_left _ ?_)
  calc
    R * (R+1)^2 ≤ (10*R+10) * (10*R+10)^2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = (10*R+10)^3 := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem longLib_lengths {Z : Type*} [Fintype Z] [DecidableEq Z] {R T : ℕ}
    {s : Finset (Z × Fin (R+1))} (hs : s ∈ longLib Z R T) :
    T ≤ 2 * s.card ∧ s.card ≤ T := (mem_filter.mp hs).2

/-- A repeated row determines both sample radii even when its chosen prefix is shorter. -/
theorem longKeys_mem_longLib_of_repeated {Z : Type*} [Fintype Z] [DecidableEq Z] {k R H T : ℕ}
    {w : Fin k → Z} {q : Fin k → Fin (R+1)} (hQ : QuadRows w q H) (z : Z)
    (hj : T ≤ freq w z) (hr : 2 ≤ freq w z) (hH : 1 ≤ H) (hR : H ≤ R) :
    longKeys w q z T hj ∈ longLib Z R T := by
  let localIdx (j : Fin T) : Fin (freq w z) := ⟨j.val, j.isLt.trans_le hj⟩
  let time (j : Fin T) := idx w z (localIdx j)
  let key (j : Fin T) := (z, q (time j))
  change univ.image key ∈ longLib Z R T
  apply mem_filter.mpr
  constructor
  · obtain ⟨a, b, hrow⟩ := hQ z hr
    let j₀ : Fin (freq w z) := ⟨0, by omega⟩
    let j₁ : Fin (freq w z) := ⟨1, by omega⟩
    let u := q (idx w z j₀)
    let v := q (idx w z j₁)
    have hu : (u.val : ℤ) = a := by simpa [u, j₀] using hrow j₀
    have hv : (v.val : ℤ) = H + b + a := by simpa [v, j₁] using hrow j₁
    have hb : (v.val : ℤ) - H - u.val = b := by rw [hu, hv]; ring
    let d : Fin R := ⟨H-1, by omega⟩
    have hd : (d.val : ℤ) + 1 = H := by dsimp [d]; omega
    let p : LongParam Z R := (z, d, u, v)
    have he (j : Fin T) : longEval p j.val = ((q (time j)).val : ℤ) := by
      change ((d.val : ℤ) + 1) * (j.val : ℤ)^2 +
        ((v.val : ℤ) - (d.val + 1 : ℤ) - u.val) * j.val + u.val = _
      rw [hd, hb, hu]
      exact (hrow (localIdx j)).symm
    refine mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · intro j
      rw [he]
      exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ (q (time j)).isLt)⟩
    · apply image_congr
      intro j _
      change (z, Fin.ofNat (R+1) (longEval p j.val).toNat) = (z, q (time j))
      simp only [he, Int.toNat_natCast, Fin.ofNat_val_eq_self]
  · refine image_lengths key time ?_ (fun x t => fullKey w q t = x)
      (fun j => Prod.ext (idx_mem w z (localIdx j)) rfl) (ct_fullKey_le_two hQ hH)
    intro i j hij
    exact Fin.ext (congrArg (fun u : Fin (freq w z) => u.val) ((idx w z).injective hij))

/-- In particular, an initial block of length at least two certifies its own row is repeated. -/
theorem longKeys_mem_longLib {Z : Type*} [Fintype Z] [DecidableEq Z] {k R H T : ℕ}
    {w : Fin k → Z} {q : Fin k → Fin (R+1)} (hQ : QuadRows w q H) (z : Z)
    (hj : T ≤ freq w z) (hT : 2 ≤ T) (hH : 1 ≤ H) (hR : H ≤ R) :
    longKeys w q z T hj ∈ longLib Z R T :=
  longKeys_mem_longLib_of_repeated hQ z hj (hT.trans hj) hH hR

end E138
