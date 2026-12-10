import Mathlib

/-!
# Multiplicities of the physical gaps of the E773 chart

The three entries of a label are ordered as `(m,n,d)` (right-nested products).
Both square differences are differences in `ℤ`, not truncated natural differences.
`int_fiber_le` counts **arbitrary signed** axes and multipliers, and `fiber_le`
is its natural-axis interface. Neither assumes a box, primality, or order of axes.

In the sum-of-squares leg we count Gaussian divisors of `|h|` itself, not
separately of every possible `m²+n²`. The Gaussian associate-class cover and
elementary subpower divisor estimate are adapted from the E773 arithmetic guards
(provers 16/10); all declarations are local to this module's namespace.
-/

namespace E773.GapMult
open Finset Filter
noncomputable section

/-- The fourth spelling is the oriented square difference in `Fiber15.S`. -/
inductive Leg | prod | plus | minus | revMinus deriving DecidableEq, Repr

def value : Leg → ℤ → ℤ → ℤ → ℤ
  | .prod, m, n, d => 2*m*n*d
  | .plus, m, n, d => (m^2+n^2)*d
  | .minus, m, n, d => (m^2-n^2)*d
  | .revMinus, m, n, d => (n^2-m^2)*d

def zgap (k : Leg) (p : ℤ × ℤ × ℤ) : ℤ := value k p.1 p.2.1 p.2.2

def gap (k : Leg) (p : ℕ × ℕ × ℤ) : ℤ := value k p.1 p.2.1 p.2.2

def tau (h : ℤ) : ℕ := h.natAbs.divisors.card

/-- Any encoding of the axes suffices: the multiplier is uniquely determined
on a nonzero fiber. In particular we never divide in `ℤ` with a sign convention. -/
private theorem fiber_from_axes {α : Type*} (S : Finset (ℤ × ℤ × ℤ)) (T : Finset α)
    (b : ℤ → ℤ → ℤ) (code : ℤ → ℤ → α) {h : ℤ} (hh : h ≠ 0)
    (hs : ∀ m n d, b m n * d = h → code m n ∈ T)
    (hi : ∀ m n m' n', code m n = code m' n' → m = m' ∧ n = n') :
    (S.filter fun p => b p.1 p.2.1 * p.2.2 = h).card ≤ T.card := by
  apply card_le_card_of_injOn (fun p : ℤ × ℤ × ℤ => code p.1 p.2.1)
  · intro p hp
    exact hs _ _ _ (mem_filter.mp hp).2
  · rintro ⟨m,n,d⟩ hx ⟨m',n',d'⟩ hy he
    obtain ⟨rfl,rfl⟩ := hi m n m' n' he
    have hx' : b m n * d = h := (mem_filter.mp hx).2
    have hy' : b m n * d' = h := (mem_filter.mp hy).2
    have hb : b m n ≠ 0 := fun hz => hh (by simp [← hx', hz])
    rw [mul_left_cancel₀ hb (hx'.trans hy'.symm)]

private theorem two_factor_fiber (S : Finset (ℤ × ℤ × ℤ)) (a c b : ℤ → ℤ → ℤ)
    {h : ℤ} (hh : h ≠ 0) (hd : ∀ m n, a m n ∣ b m n ∧ c m n ∣ b m n)
    (hi : ∀ m n m' n', a m n = a m' n' → c m n = c m' n' → m = m' ∧ n = n') :
    (S.filter fun p => b p.1 p.2.1 * p.2.2 = h).card ≤ 4 * tau h ^ 2 := by
  calc
    _ ≤ (h.divisors ×ˢ h.divisors).card := by
      apply fiber_from_axes S _ b (fun m n => (a m n, c m n)) hh
      · intro m n d e
        rw [← e]
        have hn : b m n * d ≠ 0 := e ▸ hh
        exact mem_product.mpr ⟨Int.mem_divisors.mpr ⟨(hd m n).1.mul_right d, hn⟩,
          Int.mem_divisors.mpr ⟨(hd m n).2.mul_right d, hn⟩⟩
      · intro m n m' n' e
        exact hi _ _ _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)
    _ = 4 * tau h ^ 2 := by rw [card_product]; simp only [Int.divisors, card_disjUnion, card_map, tau]; ring

/-- A cover of the Gaussian divisors modulo units. -/
private def DivisorCover (z : GaussianInt) (k : ℕ) : Prop :=
  ∃ T : Finset (Associates GaussianInt), T.card ≤ k ∧
    ∀ d : GaussianInt, d ∣ z → Associates.mk d ∈ T

private lemma cover_mul {x y : GaussianInt} {a b : ℕ}
    (hx : DivisorCover x a) (hy : DivisorCover y b) : DivisorCover (x*y) (a*b) := by
  classical
  obtain ⟨S, hS, hx⟩ := hx
  obtain ⟨T, hT, hy⟩ := hy
  refine ⟨image₂ (· * ·) S T, (card_image₂_le ..).trans (Nat.mul_le_mul hS hT), ?_⟩
  intro d hd
  obtain ⟨f, g, hf, hg, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  rw [← Associates.mk_mul_mk]
  exact mem_image₂_of_mem (hx f hf) (hy g hg)

private lemma cover_prime_pow {z : GaussianInt} (hz : Prime z) (k : ℕ) :
    DivisorCover (z ^ k) (k + 1) := by
  classical
  refine ⟨(range (k+1)).image (fun j => Associates.mk (z^j)),
    card_image_le.trans_eq (card_range _), ?_⟩
  intro d hd
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hz k).mp hd
  exact mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi),
    (Associates.mk_eq_mk_iff_associated.mpr hassoc).symm⟩

private lemma gaussian_prime_of_norm_prime {z : GaussianInt} (hz : Prime z.norm) : Prime z := by
  apply irreducible_iff_prime.mp
  refine ⟨fun h => hz.not_isUnit ((Zsqrtd.isUnit_iff_norm_isUnit _).mp h), ?_⟩
  intro a b hab
  have h : z.norm = a.norm*b.norm := by rw [hab, Zsqrtd.norm_mul]
  exact (hz.irreducible.isUnit_or_isUnit h).imp (Zsqrtd.isUnit_iff_norm_isUnit _).mpr
    (Zsqrtd.isUnit_iff_norm_isUnit _).mpr

private lemma cover_nat : ∀ n : ℕ, n ≠ 0 → DivisorCover (n : GaussianInt) (n.divisors.card ^ 2) := by
  apply Nat.recOnPrimeCoprime
  · simp
  · intro p k hp _
    rw [Nat.divisors_prime_pow hp, card_map, card_range, Nat.cast_pow]
    by_cases hpi : Irreducible (p : GaussianInt)
    · obtain ⟨T, hT, hmem⟩ := cover_prime_pow hpi.prime k
      exact ⟨T, hT.trans (Nat.le_self_pow (by decide) _), hmem⟩
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, b, hab⟩ := GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible p hpi
      let z : GaussianInt := ⟨a,b⟩
      have hn : z.norm = p := by
        simpa [z, Zsqrtd.norm, sq] using congrArg (Nat.cast : ℕ → ℤ) hab
      have hz : Prime z.norm := hn ▸ Nat.prime_iff_prime_int.mp hp
      have hpz : (p : GaussianInt) = z * star z := by simpa [hn] using Zsqrtd.norm_eq_mul_conj z
      rw [hpz, mul_pow, sq]
      exact cover_mul (cover_prime_pow (gaussian_prime_of_norm_prime hz) k)
        (cover_prime_pow (gaussian_prime_of_norm_prime (by simpa using hz : Prime (star z).norm)) k)
  · intro a b ha hb hab hA hB _
    rw [Nat.cast_mul, hab.card_divisors_mul, mul_pow]
    exact cover_mul (hA (by omega)) (hB (by omega))

private def units4 : Finset GaussianInt := {⟨1,0⟩, ⟨-1,0⟩, ⟨0,1⟩, ⟨0,-1⟩}

private lemma mem_units4 {z : GaussianInt} (hz : IsUnit z) : z ∈ units4 := by
  rcases z with ⟨a,b⟩
  have hs := (Zsqrtd.norm_eq_one_iff' (by decide : (-1:ℤ) ≤ 0) _).mpr hz
  have he : a^2+b^2=1 := by simpa [Zsqrtd.norm, sq] using hs
  obtain ⟨ha,ha'⟩ : -1 ≤ a ∧ a ≤ 1 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg b]) (by decide)
  obtain ⟨hb,hb'⟩ : -1 ≤ b ∧ b ≤ 1 := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg a]) (by decide)
  interval_cases a <;> interval_cases b <;> norm_num at he <;> decide

/-- The entire (signed) Gaussian divisor set over `n`, not just the first quadrant. -/
private lemma gaussian_cover (n : ℕ) (hn : n ≠ 0) :
    ∃ T : Finset GaussianInt, T.card ≤ 4*n.divisors.card^2 ∧ ∀ z : GaussianInt, z ∣ n → z ∈ T := by
  classical
  obtain ⟨R,hR,hr⟩ := cover_nat n hn
  choose rep hrep using (Associates.mk_surjective : ∀ a : Associates GaussianInt,
    ∃ z : GaussianInt, Associates.mk z = a)
  refine ⟨image₂ (fun u a => u * rep a) units4 R, ?_, ?_⟩
  · exact (card_image₂_le ..).trans (Nat.mul_le_mul (by decide : units4.card ≤ 4) hR)
  · intro z hz
    obtain ⟨u,hu⟩ := Associates.mk_eq_mk_iff_associated.mp (hrep (Associates.mk z))
    exact mem_image₂.mpr ⟨_,mem_units4 u.isUnit,_,hr z hz,(mul_comm ..).trans hu⟩

private lemma plus_fiber (S : Finset (ℤ × ℤ × ℤ)) {h : ℤ} (hh : h ≠ 0) :
    (S.filter fun p => zgap .plus p = h).card ≤ 4*tau h^2 := by
  obtain ⟨T,hT,cover⟩ := gaussian_cover h.natAbs (Int.natAbs_ne_zero.mpr hh)
  refine le_trans ?_ hT
  apply fiber_from_axes S T (fun m n => m^2+n^2) (fun m n => (⟨m,n⟩ : GaussianInt)) hh
  · intro m n d hd
    let z : GaussianInt := ⟨m,n⟩
    have hnorm : z.norm = m^2+n^2 := by simp [z, Zsqrtd.norm, sq]
    have hdvd : z.norm ∣ (h.natAbs : ℤ) := Int.dvd_natAbs.mpr ⟨d, by rw [hnorm,hd]⟩
    apply cover
    apply dvd_trans (show z ∣ (z.norm : GaussianInt) from ⟨star z, Zsqrtd.norm_eq_mul_conj z⟩)
    simpa only [Int.cast_natCast] using Int.cast_dvd_cast (α := GaussianInt) _ _ hdvd
  · intro _ _ _ _ e
    exact ⟨congrArg Zsqrtd.re e, congrArg Zsqrtd.im e⟩

/-- All signed axes, either difference orientation, and signed `d`, in any finite
subdomain. The coefficient four includes all Gaussian units or both independent signs. -/
theorem int_fiber_le (k : Leg) (S : Finset (ℤ × ℤ × ℤ)) {h : ℤ} (hh : h ≠ 0) :
    (S.filter fun p => zgap k p = h).card ≤ 4*tau h^2 := by
  cases k with
  | prod =>
    apply two_factor_fiber S (fun m _ => m) (fun _ n => n) (fun m n => 2*m*n) hh
    · intro m n
      exact ⟨(dvd_mul_left m 2).mul_right n, dvd_mul_left n _⟩
    · exact fun _ _ _ _ hm hn => ⟨hm,hn⟩
  | plus => exact plus_fiber S hh
  | minus =>
    apply two_factor_fiber S (· - ·) (· + ·) (fun m n => m^2-n^2) hh
    · intro m n
      rw [show m^2-n^2=(m-n)*(m+n) by ring]
      exact ⟨dvd_mul_right ..,dvd_mul_left ..⟩
    · intro m n m' n' ha hb
      omega
  | revMinus =>
    apply two_factor_fiber S (fun m n => n-m) (fun m n => n+m) (fun m n => n^2-m^2) hh
    · intro m n
      rw [show n^2-m^2=(n-m)*(n+m) by ring]
      exact ⟨dvd_mul_right ..,dvd_mul_left ..⟩
    · intro m n m' n' ha hb
      omega

private def natAxes : (ℕ × ℕ × ℤ) ↪ (ℤ × ℤ × ℤ) :=
  Nat.castEmbedding.prodMap (Nat.castEmbedding.prodMap (.refl ℤ))

/-- Natural (ordered) axes; no oddness, distinctness, lower/upper bound needed. -/
theorem fiber_le (k : Leg) (S : Finset (ℕ × ℕ × ℤ)) {h : ℤ} (hh : h ≠ 0) :
    (S.filter fun p => gap k p = h).card ≤ 4*tau h^2 := by
  have he (p : ℕ × ℕ × ℤ) : zgap k (natAxes p) = gap k p := rfl
  simpa only [filter_map, card_map, Function.comp_def, he] using int_fiber_le k (S.map natAxes) hh

/-- The mixed-type signed row `(r,n,d)` with a natural second axis. -/
def rowGap (p : ℤ × ℕ × ℤ) : ℤ := 2 * p.1 * p.2.1 * p.2.2

private def rowAxes : (ℤ × ℕ × ℤ) ↪ (ℤ × ℤ × ℤ) :=
  (Function.Embedding.refl ℤ).prodMap (Nat.castEmbedding.prodMap (.refl ℤ))

theorem row_fiber_le (S : Finset (ℤ × ℕ × ℤ)) {h : ℤ} (hh : h ≠ 0) :
    (S.filter fun p => rowGap p = h).card ≤ 4*tau h^2 := by
  have he (p : ℤ × ℕ × ℤ) : zgap .prod (rowAxes p) = rowGap p := rfl
  simpa only [filter_map, card_map, Function.comp_def, he] using int_fiber_le .prod (S.map rowAxes) hh

/-- The two square-difference orientations are exchanged by swapping the axes. -/
def Leg.swap : Leg → Leg
  | .prod => .prod | .plus => .plus | .minus => .revMinus | .revMinus => .minus

theorem value_swap (k : Leg) (m n d : ℤ) : value k n m d = value k.swap m n d := by
  cases k <;> simp only [Leg.swap, value] <;> ring

theorem value_neg_d (k : Leg) (m n d : ℤ) : value k m n (-d) = -value k m n d := by
  cases k <;> simp [value]

theorem value_revMinus (m n d : ℤ) : value .revMinus m n d = -value .minus m n d := by
  simp [value]; ring

theorem value_eq_coeff_mul (k : Leg) (m n d : ℤ) : value k m n d = value k m n 1 * d := by
  cases k <;> simp [value]

/-- The absolute chart coefficient is among the **positive** divisors of `|h|`. -/
theorem coeff_mem_divisors {k : Leg} {m n d h : ℤ} (hh : h ≠ 0) (e : value k m n d = h) :
    (value k m n 1).natAbs ∈ h.natAbs.divisors := by
  apply Nat.mem_divisors.mpr
  exact ⟨Int.natAbs_dvd_natAbs.mpr ⟨d, e.symm.trans (value_eq_coeff_mul ..)⟩, Int.natAbs_ne_zero.mpr hh⟩

/-- At a fixed nonzero `h`, count even the union of all coefficient fibers
`b ∣ h` (not just one prescribed `b`). In particular taking `b=h` bounds
ordered signed representations by a sum or a difference of two squares. -/
theorem int_axes_dvd_le (k : Leg) (A : Finset (ℤ × ℤ)) {h : ℤ} (hh : h ≠ 0) :
    (A.filter fun a => value k a.1 a.2 1 ∣ h).card ≤ 4*tau h^2 := by
  let lift (a : ℤ × ℤ) : ℤ × ℤ × ℤ := (a.1,a.2,h / value k a.1 a.2 1)
  refine le_trans (card_le_card_of_injOn lift ?_ ?_) (int_fiber_le k (A.image lift) hh)
  · intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_image_of_mem lift ha, ?_⟩
    exact (value_eq_coeff_mul ..).trans (Int.mul_ediv_cancel' hb)
  · intro a _ b _ e
    exact Prod.ext (congrArg (fun t : ℤ × ℤ × ℤ => t.1) e) (congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) e)

theorem axes_dvd_le (k : Leg) (A : Finset (ℕ × ℕ)) {h : ℤ} (hh : h ≠ 0) :
    (A.filter fun a => value k a.1 a.2 1 ∣ h).card ≤ 4*tau h^2 := by
  let toZ : (ℕ × ℕ) ↪ (ℤ × ℤ) := Nat.castEmbedding.prodMap Nat.castEmbedding
  have e (a : ℕ × ℕ) : value k (toZ a).1 (toZ a).2 1 = value k a.1 a.2 1 := rfl
  simpa only [filter_map,card_map,Function.comp_def,e] using int_axes_dvd_le k (A.map toZ) hh

private theorem abs_fiber_aux {α : Type*} (S : Finset α) (f : α → ℤ) {H : ℕ} (hH : H ≠ 0)
    (hf : ∀ h : ℤ, h ≠ 0 → (S.filter fun p => f p = h).card ≤ 4*tau h^2) :
    (S.filter fun p => (f p).natAbs = H).card ≤ 8*H.divisors.card^2 := by
  classical
  have hb : (H : ℤ) ≠ 0 := by exact_mod_cast hH
  have he : (S.filter fun p => (f p).natAbs = H) =
      (S.filter fun p => f p = H) ∪ (S.filter fun p => f p = -(H:ℤ)) := by
    ext p
    simp [Int.natAbs_eq_iff, and_or_left]
  rw [he]
  apply (card_union_le ..).trans
  have h₁ := hf _ hb
  have h₂ := hf _ (neg_ne_zero.mpr hb)
  simp only [tau,Int.natAbs_neg,Int.natAbs_natCast] at h₁ h₂
  omega

/-- Counting by absolute gap costs at most a factor two, even with signed axes. -/
theorem int_abs_fiber_le (k : Leg) (S : Finset (ℤ × ℤ × ℤ)) {H : ℕ} (hH : H ≠ 0) :
    (S.filter fun p => (zgap k p).natAbs = H).card ≤ 8*H.divisors.card^2 :=
  abs_fiber_aux S _ hH (fun _ => int_fiber_le k S)

theorem abs_fiber_le (k : Leg) (S : Finset (ℕ × ℕ × ℤ)) {H : ℕ} (hH : H ≠ 0) :
    (S.filter fun p => (gap k p).natAbs = H).card ≤ 8*H.divisors.card^2 :=
  abs_fiber_aux S _ hH (fun _ => fiber_le k S)

/-- A label-dependent choice of orientation (hence also any fixed overall sign).
This does not silently identify two ordered labels whose axes are swapped. -/
theorem oriented_fiber_le (k : Leg) (S : Finset (ℕ × ℕ × ℤ)) (g : (ℕ × ℕ × ℤ) → ℤ)
    (hg : ∀ p ∈ S, (g p).natAbs = (gap k p).natAbs) {h : ℤ} (hh : h ≠ 0) :
    (S.filter fun p => g p = h).card ≤ 8*tau h^2 := by
  refine le_trans (card_le_card ?_) (abs_fiber_le k S (Int.natAbs_ne_zero.mpr hh))
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,(hg p hp).symm.trans (congrArg Int.natAbs he)⟩

/-! ## Chart boxes and the size of a physical gap -/

-- These four normalizations are definitionally those of `Submission.E773.Base`.
def rootN (Y : ℕ) : ℕ := Y^100
def gapH (Y : ℕ) : ℕ := Y^98
def intBox (k : ℕ) : Finset ℤ := Icc (-(k : ℤ)) (k : ℤ)
def palette (Y : ℕ) : Finset ℕ := (Icc 0 Y).filter (fun p => p.Prime ∧ Y ≤ 2*p)

def zbox (Y : ℕ) : Finset (ℤ × ℤ × ℤ) := intBox Y ×ˢ (intBox Y ×ˢ intBox (8*gapH Y))
def box (Y : ℕ) : Finset (ℕ × ℕ × ℤ) := Icc 0 Y ×ˢ (Icc 0 Y ×ˢ intBox (8*gapH Y))
def rowBox (Y : ℕ) : Finset (ℤ × ℕ × ℤ) := intBox Y ×ˢ (Icc 0 Y ×ˢ intBox (8*gapH Y))

/-- Inclusive window, all distinct ordered palette pairs, and both signs of `d`.
Oddness can be imposed by any further filter; it plays no role in the bound. -/
def labels (Y : ℕ) : Finset (ℕ × ℕ × ℤ) :=
  (palette Y ×ˢ (palette Y ×ˢ intBox (8*gapH Y))).filter (fun p => p.1 ≠ p.2.1 ∧ p.2.2 ≠ 0)

theorem mem_labels {Y m n : ℕ} {d : ℤ} : (m,n,d) ∈ labels Y ↔
    m ∈ palette Y ∧ n ∈ palette Y ∧ d ∈ intBox (8*gapH Y) ∧ m ≠ n ∧ d ≠ 0 := by
  simp [labels, and_assoc]

theorem labels_subset_box (Y : ℕ) : labels Y ⊆ box Y := by
  rintro ⟨m,n,d⟩ hp
  obtain ⟨hm,hn,hd,-,-⟩ := mem_labels.mp hp
  exact mem_product.mpr ⟨(mem_filter.mp hm).1,mem_product.mpr ⟨(mem_filter.mp hn).1,hd⟩⟩

theorem gap_ne_zero_of_mem_labels (k : Leg) {Y : ℕ} {p : ℕ × ℕ × ℤ} (hp : p ∈ labels Y) :
    gap k p ≠ 0 := by
  rcases p with ⟨m,n,d⟩
  obtain ⟨hm,hn,-,hmn,hd⟩ := mem_labels.mp hp
  have hm' : 0 < (m:ℤ) := by exact_mod_cast ((mem_filter.mp hm).2.1 : m.Prime).pos
  have hn' : 0 < (n:ℤ) := by exact_mod_cast ((mem_filter.mp hn).2.1 : n.Prime).pos
  have hne : (m:ℤ)^2 ≠ (n:ℤ)^2 := fun e => hmn (Int.ofNat_inj.mp ((sq_eq_sq₀ hm'.le hn'.le).mp e))
  cases k <;> apply mul_ne_zero _ hd
  · exact mul_ne_zero (mul_ne_zero (by decide) hm'.ne') hn'.ne'
  · positivity
  · exact sub_ne_zero.mpr hne
  · exact sub_ne_zero.mpr hne.symm

theorem mem_intBox_iff {B : ℕ} {z : ℤ} : z ∈ intBox B ↔ z.natAbs ≤ B := by
  rw [intBox, mem_Icc, ← abs_le, ← Int.natCast_natAbs, Int.ofNat_le]

private theorem coeff_abs_le (k : Leg) {m n : ℤ} {Y : ℕ} (hm : |m| ≤ (Y:ℤ))
    (hn : |n| ≤ (Y:ℤ)) : |value k m n 1| ≤ 2*(Y:ℤ)^2 := by
  have h₁ : |m^2| ≤ (Y:ℤ)^2 := by rw [abs_pow]; gcongr
  have h₂ : |n^2| ≤ (Y:ℤ)^2 := by rw [abs_pow]; gcongr
  cases k with
  | prod =>
    simp only [value, mul_one, abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]
    rw [sq, ← mul_assoc]; gcongr
  | plus =>
    simp only [value, mul_one]
    linarith [abs_add_le (m^2) (n^2)]
  | minus =>
    simp only [value, mul_one]
    linarith [abs_sub (m^2) (n^2)]
  | revMinus =>
    simp only [value, mul_one]
    linarith [abs_sub (n^2) (m^2)]

/-- Every leg (including `r` in the role of the first axis) has `|h|≤16N`. -/
theorem zgap_mem (k : Leg) {Y : ℕ} {p : ℤ × ℤ × ℤ} (hp : p ∈ zbox Y) :
    zgap k p ∈ intBox (16*rootN Y) := by
  rcases p with ⟨m,n,d⟩
  obtain ⟨hm,hn,hd⟩ : m ∈ intBox Y ∧ n ∈ intBox Y ∧ d ∈ intBox (8*gapH Y) := by
    simpa only [zbox, mem_product] using hp
  apply mem_Icc.mpr ∘ abs_le.mp
  change |value k m n d| ≤ _
  rw [value_eq_coeff_mul,abs_mul]
  calc
    _ ≤ (2*(Y:ℤ)^2)*((8*gapH Y:ℕ):ℤ) :=
      mul_le_mul (coeff_abs_le k (abs_le.mpr (mem_Icc.mp hm)) (abs_le.mpr (mem_Icc.mp hn)))
        (abs_le.mpr (mem_Icc.mp hd)) (abs_nonneg _) (by positivity)
    _ = _ := by push_cast [gapH, rootN]; ring

private lemma nat_mem_intBox {m Y : ℕ} (h : m ∈ Icc 0 Y) : (m:ℤ) ∈ intBox Y :=
  mem_intBox_iff.mpr (by simpa using (mem_Icc.mp h).2)

theorem gap_mem (k : Leg) {Y : ℕ} {p : ℕ × ℕ × ℤ} (hp : p ∈ box Y) : gap k p ∈ intBox (16*rootN Y) := by
  apply zgap_mem (p := natAxes p) k
  obtain ⟨hm,hs⟩ := mem_product.mp hp
  obtain ⟨hn,hd⟩ := mem_product.mp hs
  exact mem_product.mpr ⟨nat_mem_intBox hm,mem_product.mpr ⟨nat_mem_intBox hn, hd⟩⟩

theorem rowGap_mem {Y : ℕ} {p : ℤ × ℕ × ℤ} (hp : p ∈ rowBox Y) : rowGap p ∈ intBox (16*rootN Y) := by
  apply zgap_mem (p := rowAxes p) .prod
  obtain ⟨hr,hs⟩ := mem_product.mp hp
  obtain ⟨hn,hd⟩ := mem_product.mp hs
  exact mem_product.mpr ⟨hr,mem_product.mpr ⟨nat_mem_intBox hn, hd⟩⟩

/-! ## Uniform (coefficient one) subpower bounds -/

/-- The elementary pointwise divisor bound, with one constant for every `n`. -/
theorem divisor_bound (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ e := by
  classical
  obtain ⟨K,hK⟩ := exists_nat_gt ((2:ℝ)^e⁻¹)
  let d : ℝ := min 1 ((2:ℝ)^e-1)
  have hd : 0 < d := lt_min zero_lt_one (sub_pos.mpr (Real.one_lt_rpow (by norm_num) he))
  have hd1 : d ≤ 1 := min_le_left _ _
  let w (p : ℕ) : ℝ := if p ∈ range K then d⁻¹ else 1
  have hlocal (p k : ℕ) (hp : p.Prime) : (k:ℝ)+1 ≤ w p*((p:ℝ)^e)^k := by
    by_cases h : p ∈ range K
    · have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hdsub : d ≤ (p:ℝ)^e-1 := (min_le_right _ _).trans
        (sub_le_sub_right (Real.rpow_le_rpow (by norm_num) hp2 he.le) _)
      have hbern := one_add_mul_sub_le_pow
        (show -(1:ℝ) ≤ (p:ℝ)^e by linarith [Real.rpow_nonneg (Nat.cast_nonneg p) e]) k
      simp only [w, if_pos h]
      rw [← div_eq_inv_mul, le_div_iff₀ hd]
      calc
        ((k:ℝ)+1)*d = (k:ℝ)*d+d := by ring
        _ ≤ k*((p:ℝ)^e-1)+1 := add_le_add (mul_le_mul_of_nonneg_left hdsub (Nat.cast_nonneg k)) hd1
        _ ≤ _ := by linarith only [hbern]
    · have hKp : K ≤ p := Nat.le_of_not_gt fun hlt => h (mem_range.mpr hlt)
      have hpbig : 2 ≤ (p:ℝ)^e :=
        (Real.rpow_inv_le_iff_of_pos (by norm_num) (Nat.cast_nonneg p) he).mp
          (hK.le.trans (Nat.cast_le.mpr hKp))
      simp only [w, if_neg h, one_mul]
      calc
        (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self : k < 2^k)
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hpbig k
  refine ⟨d⁻¹^K, pow_pos (inv_pos.mpr hd) _, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow he.ne']
  have hw : (∏ p ∈ n.primeFactors, w p) ≤ d⁻¹^K := by
    simp only [w, prod_ite_mem, prod_const]
    apply pow_le_pow_right₀ ((one_le_inv₀ hd).mpr hd1)
    exact (card_le_card inter_subset_right).trans_eq (card_range _)
  have hprod : (∏ p ∈ n.primeFactors, ((p:ℝ)^e)^n.factorization p) = (n:ℝ)^e := by
    calc
      _ = ∏ p ∈ n.primeFactors, ((p:ℝ)^n.factorization p)^e :=
        prod_congr rfl fun p _ => Real.rpow_pow_comm (Nat.cast_nonneg p) _ _
      _ = (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p)^e :=
        Real.finsetProd_rpow _ _ (fun _ _ => by positivity) _
      _ = _ := congrArg (fun x : ℝ => x^e) (by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm)
  calc
    (n.divisors.card:ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p:ℝ)+1) := by simp [Nat.card_divisors hn]
    _ ≤ ∏ p ∈ n.primeFactors, w p*((p:ℝ)^e)^n.factorization p :=
      prod_le_prod (fun _ _ => by positivity) fun p hp => hlocal p _ (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ n.primeFactors, w p)*(n:ℝ)^e := by rw [prod_mul_distrib,hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (Nat.cast_nonneg n) _)

/-- Simultaneously in every `n≤A*N`; the factor eight also pays for absolute gaps. -/
theorem eventually_tau (A : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ n : ℕ, n ≤ A*N → 8*(n.divisors.card:ℝ)^2 ≤ (N:ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := divisor_bound (ε/4) (by positivity)
  have hlarge := ((tendsto_rpow_atTop (half_pos hε)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (8*(C*(A:ℝ)^(ε/4))^2)
  filter_upwards [hlarge, eventually_ge_atTop 1] with N hN hN₁
  intro n hn
  have hn' : (n:ℝ) ≤ (A:ℝ)*N := by exact_mod_cast hn
  have hNp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN₁
  have hB := (hτ n).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg n) hn' (by positivity : 0 ≤ ε/4)) hC.le)
  calc
    8*(n.divisors.card:ℝ)^2 ≤ 8*(C*((A:ℝ)*N)^(ε/4))^2 := by gcongr
    _ = 8*(C*(A:ℝ)^(ε/4))^2 * ((N:ℝ)^(ε/4))^2 := by
      rw [Real.mul_rpow (Nat.cast_nonneg A) hNp.le]; ring
    _ = 8*(C*(A:ℝ)^(ε/4))^2 * (N:ℝ)^(ε/2) := by
      rw [← Real.rpow_mul_natCast hNp.le _ 2, show ε/4*((2:ℕ):ℝ)=ε/2 by push_cast; ring]
    _ ≤ (N:ℝ)^(ε/2)*(N:ℝ)^(ε/2) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by rw [← Real.rpow_add hNp, add_halves]

/-- Optional polynomial heights for other finite domains, including signed reciprocal rows. -/
theorem eventually_tau_poly (A b : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ n : ℕ, n ≤ A*N^b → 8*(n.divisors.card:ℝ)^2 ≤ (N:ℝ)^ε := by
  have hp : Tendsto (fun N : ℕ => N^(b+1)) atTop atTop := tendsto_pow_atTop (by omega)
  filter_upwards [hp.eventually (eventually_tau A (ε/(b+1:ℕ)) (by positivity)),
    eventually_ge_atTop 1] with N ht hN
  intro n hn
  have h := ht n (hn.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hN (Nat.le_succ _))))
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg N), mul_div_cancel₀ _ (by positivity)] at h
  exact h

/-- The uniform divisor budget on the whole chart gap interval. -/
theorem eventually_chart_tau (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ n : ℕ, n ≤ 16*rootN Y → 8*(n.divisors.card:ℝ)^2 ≤ (rootN Y:ℝ)^ε :=
  (show Tendsto rootN atTop atTop from tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
    (eventually_tau 16 ε hε)

private theorem uniform_abs_aux {α : Type*} (S : Finset α) (f : α → ℤ) {B : ℕ} {L : ℝ}
    (ht : ∀ n : ℕ, n ≤ B → 8*(n.divisors.card:ℝ)^2 ≤ L) (hL : 0 ≤ L)
    (hb : ∀ p ∈ S, (f p).natAbs ≤ B)
    (hc : ∀ H : ℕ, H ≠ 0 → (S.filter fun p => (f p).natAbs = H).card ≤ 8*H.divisors.card^2)
    {H : ℕ} (hH : H ≠ 0) : ((S.filter fun p => (f p).natAbs = H).card:ℝ) ≤ L := by
  by_cases he : H ≤ B
  · exact le_trans (by exact_mod_cast hc H hH) (ht H he)
  · have he' : (S.filter fun p => (f p).natAbs = H) = ∅ :=
      filter_eq_empty_iff.mpr fun p hp eq => he (eq ▸ hb p hp)
    simpa [he'] using hL

/-- Absolute fibers with fully signed axes; there is no height condition on the query `H`. -/
theorem eventually_int_abs_fiber (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ (k : Leg) (S : Finset (ℤ × ℤ × ℤ)), S ⊆ zbox Y → ∀ H : ℕ, H ≠ 0 →
      ((S.filter fun p => (zgap k p).natAbs = H).card:ℝ) ≤ (rootN Y:ℝ)^ε := by
  filter_upwards [eventually_chart_tau ε hε] with Y ht
  intro k S hS H hH
  exact uniform_abs_aux S _ ht (by positivity) (fun p hp => mem_intBox_iff.mp (zgap_mem k (hS hp)))
    (fun _ => int_abs_fiber_le k S) hH

theorem eventually_abs_fiber (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ (k : Leg) (S : Finset (ℕ × ℕ × ℤ)), S ⊆ box Y → ∀ H : ℕ, H ≠ 0 →
      ((S.filter fun p => (gap k p).natAbs = H).card:ℝ) ≤ (rootN Y:ℝ)^ε := by
  filter_upwards [eventually_chart_tau ε hε] with Y ht
  intro k S hS H hH
  exact uniform_abs_aux S _ ht (by positivity) (fun p hp => mem_intBox_iff.mp (gap_mem k (hS hp)))
    (fun _ => abs_fiber_le k S) hH

private theorem le_abs_card {α : Type*} (S : Finset α) {f g : α → ℤ}
    (hg : ∀ p ∈ S, (g p).natAbs = (f p).natAbs) (h : ℤ) :
    ((S.filter fun p => g p = h).card:ℝ) ≤ ((S.filter fun p => (f p).natAbs = h.natAbs).card:ℝ) := by
  apply Nat.cast_le.mpr ∘ card_le_card
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,(hg p hp).symm.trans (congrArg Int.natAbs he)⟩

/-- All four signed leg spellings, all ordered signed triples in any subset of `zbox`. -/
theorem eventually_int_fiber (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ (k : Leg) (S : Finset (ℤ × ℤ × ℤ)), S ⊆ zbox Y → ∀ h : ℤ, h ≠ 0 →
      ((S.filter fun p => zgap k p = h).card:ℝ) ≤ (rootN Y:ℝ)^ε := by
  filter_upwards [eventually_int_abs_fiber ε hε] with Y hf
  intro k S hS h hh
  exact (le_abs_card S (fun _ _ => rfl) h).trans (hf k S hS _ (Int.natAbs_ne_zero.mpr hh))

/-- The chart `ℕ×ℕ×ℤ` interface, without primality/order hypotheses. -/
theorem eventually_fiber (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ (k : Leg) (S : Finset (ℕ × ℕ × ℤ)), S ⊆ box Y → ∀ h : ℤ, h ≠ 0 →
      ((S.filter fun p => gap k p = h).card:ℝ) ≤ (rootN Y:ℝ)^ε := by
  filter_upwards [eventually_abs_fiber ε hε] with Y hf
  intro k S hS h hh
  exact (le_abs_card S (fun _ _ => rfl) h).trans (hf k S hS _ (Int.natAbs_ne_zero.mpr hh))

/-- The sign may even be chosen separately on each chart label. -/
theorem eventually_oriented_fiber (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ (k : Leg) (S : Finset (ℕ × ℕ × ℤ)), S ⊆ box Y → ∀ g : (ℕ × ℕ × ℤ) → ℤ,
      (∀ p ∈ S, (g p).natAbs = (gap k p).natAbs) → ∀ h : ℤ, h ≠ 0 →
        ((S.filter fun p => g p = h).card:ℝ) ≤ (rootN Y:ℝ)^ε := by
  filter_upwards [eventually_abs_fiber ε hε] with Y hf
  intro k S hS g hg h hh
  exact (le_abs_card S hg h).trans (hf k S hS _ (Int.natAbs_ne_zero.mpr hh))

/-- The palette with both orientations, including the query `h=0` (that fiber is empty). -/
theorem eventually_labels (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ (k : Leg) (S : Finset (ℕ × ℕ × ℤ)), S ⊆ labels Y → ∀ h : ℤ,
      ((S.filter fun p => gap k p = h).card:ℝ) ≤ (rootN Y:ℝ)^ε := by
  filter_upwards [eventually_fiber ε hε] with Y hf
  intro k S hS h
  obtain rfl | hh := eq_or_ne h 0
  · rw [filter_eq_empty_iff.mpr (fun _ hp => gap_ne_zero_of_mem_labels k (hS hp)), card_empty, Nat.cast_zero]
    positivity
  · exact hf k S (hS.trans (labels_subset_box Y)) h hh

/-- Signed `r,d`, natural `n`; `r` need not be prime or positive. -/
theorem eventually_row_fiber (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ S : Finset (ℤ × ℕ × ℤ), S ⊆ rowBox Y → ∀ h : ℤ, h ≠ 0 →
      ((S.filter fun p => rowGap p = h).card:ℝ) ≤ (rootN Y:ℝ)^ε := by
  filter_upwards [eventually_chart_tau ε hε] with Y ht
  intro S hS h hh
  refine (le_abs_card S (fun _ _ => rfl) h).trans ?_
  exact uniform_abs_aux S _ ht (by positivity) (fun _ hp => mem_intBox_iff.mp (rowGap_mem (hS hp)))
    (fun _ hn => abs_fiber_aux S _ hn (fun _ => row_fiber_le S)) (Int.natAbs_ne_zero.mpr hh)

/-- General polynomial heights: for a fixed target `h` there need not be any
bound whatsoever on the domain as long as `|h|≤A*N^b`. -/
theorem eventually_int_fiber_poly (A b : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∀ (k : Leg) (S : Finset (ℤ × ℤ × ℤ)) (h : ℤ), h ≠ 0 → h.natAbs ≤ A*N^b →
      ((S.filter fun p => zgap k p = h).card:ℝ) ≤ (N:ℝ)^ε := by
  filter_upwards [eventually_tau_poly A b ε hε] with N ht
  intro k S h hh hb
  exact (le_abs_card S (fun _ _ => rfl) h).trans <| le_trans
    (by exact_mod_cast int_abs_fiber_le k S (Int.natAbs_ne_zero.mpr hh)) (ht _ hb)

/-! ## Finite transfer: one maximizing record per gap, and high-energy discards

These lemmas are agnostic about the definition of energy. In particular there
is no monotonicity assumption on the energy, nor any ordering assumption on
rows or on the choice of a representative. -/

/-- An extra finite record field or a change of indexing can cost its true
number of choices, but need not cost the size of its entire ambient domain. -/
theorem card_comp_fiber_le {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset α) (code : α → β) (f : β → γ) (h : γ) (M : ℕ)
    (hM : ∀ b ∈ S.image code, (S.filter fun a => code a = b).card ≤ M) :
    (S.filter fun a => f (code a) = h).card ≤ M * ((S.image code).filter fun b => f b = h).card := by
  let R := S.filter fun a => f (code a) = h
  let T := (S.image code).filter fun b => f b = h
  have hT : ∀ a ∈ R, code a ∈ T := fun a ha =>
    mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  calc
    R.card = ∑ b ∈ T, (R.filter fun a => code a = b).card := card_eq_sum_card_fiberwise hT
    _ ≤ ∑ _b ∈ T, M := sum_le_sum fun b hb =>
      (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (hM b (mem_filter.mp hb).1)
    _ = _ := by simp [T,Nat.mul_comm]

/-- Multiplicity for chart records with at most `M` decorations per ordered triple. -/
theorem labeled_fiber_le {α : Type*} (S : Finset α) (code : α → (ℕ × ℕ × ℤ))
    (k : Leg) {h : ℤ} (hh : h ≠ 0) (M : ℕ)
    (hM : ∀ p ∈ S.image code, (S.filter fun a => code a = p).card ≤ M) :
    (S.filter fun a => gap k (code a) = h).card ≤ M * (4*tau h^2) :=
  (card_comp_fiber_le S code (gap k) h M hM).trans (Nat.mul_le_mul_left M (fiber_le k _ hh))

/-- The signed product case includes codes `(m-l,n,d)`; any extra choice
needed to recover the pair giving `m-l` is charged by `M`. -/
theorem int_labeled_fiber_le {α : Type*} (S : Finset α) (code : α → (ℤ × ℤ × ℤ))
    (k : Leg) {h : ℤ} (hh : h ≠ 0) (M : ℕ)
    (hM : ∀ p ∈ S.image code, (S.filter fun a => code a = p).card ≤ M) :
    (S.filter fun a => zgap k (code a) = h).card ≤ M * (4*tau h^2) :=
  (card_comp_fiber_le S code (zgap k) h M hM).trans (Nat.mul_le_mul_left M (int_fiber_le k _ hh))

/-- Transfer an arbitrary majorant to a sum over physical values. -/
theorem sum_le_of_fibers {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β)
    (T : Finset β) (w : α → ℝ) (W : β → ℝ) (D : ℝ)
    (hT : ∀ p ∈ S, f p ∈ T) (hW : ∀ h ∈ T, 0 ≤ W h) (hw : ∀ p ∈ S, w p ≤ W (f p))
    (hD : ∀ h ∈ T, ((S.filter fun p => f p = h).card:ℝ) ≤ D) :
    ∑ p ∈ S, w p ≤ D * ∑ h ∈ T, W h := by
  rw [← sum_fiberwise_of_maps_to hT w, mul_sum]
  apply sum_le_sum
  intro h hh
  calc
    _ ≤ ∑ _p ∈ S.filter (fun p => f p = h), W h := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      simpa only [he] using hw p hp
    _ = ((S.filter fun p => f p = h).card:ℝ)*W h := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hD h hh) (hW h hh)

/-- Choose actual maximizing original labels, exactly one indexed by each gap
in the image, and bound the full sum by the sum of those maxima. No positivity
is required outside the input set. Values of `pick` off the image are arbitrary. -/
theorem max_reps {α β : Type*} [Nonempty α] [DecidableEq β] (S : Finset α) (f : α → β)
    (w : α → ℝ) (D : ℝ) (hw : ∀ p ∈ S, 0 ≤ w p)
    (hD : ∀ h ∈ S.image f, ((S.filter fun p => f p = h).card:ℝ) ≤ D) :
    ∃ pick : β → α, (∀ h ∈ S.image f, pick h ∈ S ∧ f (pick h) = h) ∧
      (∀ p ∈ S, w p ≤ w (pick (f p))) ∧ ∑ p ∈ S, w p ≤ D * ∑ h ∈ S.image f, w (pick h) := by
  classical
  have hne (h : β) (hh : h ∈ S.image f) : (S.filter fun p => f p = h).Nonempty := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    exact ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  choose g hg hm using fun h (hh : h ∈ S.image f) => exists_max_image _ w (hne h hh)
  let pick (h : β) : α := if hh : h ∈ S.image f then g h hh else Classical.arbitrary α
  have hs (h : β) (hh : h ∈ S.image f) : pick h ∈ S ∧ f (pick h) = h := by
    simpa only [pick,dif_pos hh] using mem_filter.mp (hg h hh)
  have hmax (p : α) (hp : p ∈ S) : w p ≤ w (pick (f p)) := by
    have hh : f p ∈ S.image f := mem_image_of_mem _ hp
    simpa only [pick,dif_pos hh] using hm _ hh p (mem_filter.mpr ⟨hp,rfl⟩)
  exact ⟨pick,hs,hmax,sum_le_of_fibers S f _ w _ D (fun _ hp => mem_image_of_mem _ hp)
    (fun h hh => hw _ (hs h hh).1) hmax hD⟩

/-- Direct representative-per-gap reduction for the Cartesian estimates. -/
theorem eventually_max_reps (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ (k : Leg) (S : Finset (ℕ × ℕ × ℤ)), S ⊆ labels Y →
    ∀ w : (ℕ × ℕ × ℤ) → ℝ, (∀ p ∈ S, 0 ≤ w p) →
      ∃ pick : ℤ → (ℕ × ℕ × ℤ), (∀ h ∈ S.image (gap k), pick h ∈ S ∧ gap k (pick h) = h) ∧
        (∀ p ∈ S, w p ≤ w (pick (gap k p))) ∧
        ∑ p ∈ S, w p ≤ (rootN Y:ℝ)^ε * ∑ h ∈ S.image (gap k), w (pick h) := by
  filter_upwards [eventually_labels ε hε] with Y hf
  exact fun k S hS w hw => max_reps S _ w _ hw (fun h _ => hf k S hS h)

/-- Keep track of the number of distinct physical gaps even after arbitrary
restrictions of the chart labels. -/
theorem eventually_distinct_gaps (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ (k : Leg) (S : Finset (ℕ × ℕ × ℤ)), S ⊆ labels Y →
      (S.card:ℝ) ≤ (rootN Y:ℝ)^ε * ((S.image (gap k)).card:ℝ) := by
  filter_upwards [eventually_labels ε hε] with Y hf
  intro k S hS
  simpa using sum_le_of_fibers S (gap k) (S.image (gap k)) (fun _ => 1) (fun _ => 1) _
    (fun _ hp => mem_image_of_mem _ hp) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) (fun h _ => hf k S hS h)

/-- Nonzero physical gaps with high energy. No price for the possibly very
large zero fiber: those labels are explicitly excluded on the LHS. -/
theorem bad_card_le {α : Type*} (S : Finset α) (f : α → ℤ) (T : Finset ℤ)
    (E : ℤ → ℝ) (D K : ℝ) (hD : 0 ≤ D) (hT : ∀ p ∈ S, f p ∈ T) (hE : ∀ h ∈ T, 0 ≤ E h)
    (hf : ∀ h ∈ T, h ≠ 0 → ((S.filter fun p => f p = h).card:ℝ) ≤ D) :
    ((S.filter fun p => f p ≠ 0 ∧ K ≤ E (f p)).card:ℝ)*K ≤ D * ∑ h ∈ T, E h := by
  let P := S.filter fun p => f p ≠ 0 ∧ K ≤ E (f p)
  have hsub : P ⊆ S := filter_subset _ _
  have ht (h : ℤ) (hh : h ∈ T) : ((P.filter fun p => f p = h).card:ℝ) ≤ D := by
    rcases eq_or_ne h 0 with rfl | hn
    · have he : (P.filter fun p => f p = 0) = ∅ :=
        filter_eq_empty_iff.mpr fun p hp => (mem_filter.mp (show p ∈ P from hp)).2.1
      simpa [he] using hD
    · exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hsub))) (hf h hh hn)
  simpa [P] using sum_le_of_fibers P f T (fun _ => K) E D (fun p hp => hT p (hsub hp)) hE
    (fun p hp => (mem_filter.mp (show p ∈ P from hp)).2.2) ht

/-- Direct chart discard on any of the three legs (or the reversed difference).
May be followed by a finite or global total-energy bound. -/
theorem eventually_bad_card (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ (k : Leg) (S : Finset (ℕ × ℕ × ℤ)), S ⊆ box Y → ∀ (E : ℤ → ℝ) (K : ℝ),
      (∀ h ∈ intBox (16*rootN Y), 0 ≤ E h) →
      ((S.filter fun p => gap k p ≠ 0 ∧ K ≤ E (gap k p)).card:ℝ)*K ≤
        (rootN Y:ℝ)^ε * ∑ h ∈ intBox (16*rootN Y), E h := by
  filter_upwards [eventually_fiber ε hε] with Y hf
  exact fun k S hS E K hE => bad_card_le S _ _ E _ K (by positivity)
    (fun _ hp => gap_mem k (hS hp)) hE (fun h _ => hf k S hS h)

/-- Same high-energy discard with the literal signed reciprocal row coordinate. -/
theorem eventually_row_bad_card (ε : ℝ) (hε : 0 < ε) : ∀ᶠ Y : ℕ in atTop,
    ∀ S : Finset (ℤ × ℕ × ℤ), S ⊆ rowBox Y → ∀ (E : ℤ → ℝ) (K : ℝ),
      (∀ h ∈ intBox (16*rootN Y), 0 ≤ E h) →
      ((S.filter fun p => rowGap p ≠ 0 ∧ K ≤ E (rowGap p)).card:ℝ)*K ≤
        (rootN Y:ℝ)^ε * ∑ h ∈ intBox (16*rootN Y), E h := by
  filter_upwards [eventually_row_fiber ε hε] with Y hf
  exact fun S hS E K hE => bad_card_le S _ _ E _ K (by positivity)
    (fun _ hp => rowGap_mem (hS hp)) hE (fun h _ => hf S hS h)

end
end E773.GapMult
