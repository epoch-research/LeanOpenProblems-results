import Submission.Proof.SecantZoomScale
import Submission.Proof.FF.Order

/-! # Intrinsic discrete-valuation adapter (no Laurent expansion required)
At scale `d` choose an origin in each additive `π^d O`-coset. The actual
digit difference within that coset is `res((x-y)/π^d)`, with its sign. This
works without completeness and without a section of the residue *field*.
-/
namespace SecantZoom
noncomputable section
open scoped WithZero Classical
open IsLocalRing
variable {K : Type*} [Field K]

structure Clock (K : Type*) [Field K] where
  v : Valuation K ℤᵐ⁰
  π : K
  order_one : Audit104.Height.Valuation.ord v π = 1

namespace Clock
open Audit104.Height.Valuation
variable (C : Clock K)
abbrev ord := Audit104.Height.Valuation.ord C.v
abbrev O := C.v.valuationSubring
abbrev k := ResidueField C.O

theorem pi_ne : C.π ≠ 0 := by intro h; have e := C.order_one; simp [h] at e

def scaled (d : ℤ) (x : K) := x / C.π^d

theorem scaled_mem {x : K} {d : ℤ} (hx : x ≠ 0) : C.scaled d x ∈ C.O ↔ d ≤ C.ord x := by
  rw [mem_valuationSubring_iff_ord_nonneg,scaled,ord_div_zpow C.v hx C.pi_ne,C.order_one]; simp [ord]

theorem residue_zero {x : C.O} (hx : (x:K) ≠ 0) : residue C.O x = 0 ↔ 0 < C.ord (x:K) := by
  rw [residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff,valuation_eq_exp_neg_ord C.v hx,← WithZero.exp_zero,WithZero.exp_lt_exp]; simp [ord]

private abbrev H := C.O.toSubring.toAddSubgroup
private def coset (d : ℤ) (x : K) : K ⧸ C.H := QuotientAddGroup.mk (C.scaled d x)
private def integral (d : ℤ) (x : K) : C.O := ⟨C.scaled d x - (C.coset d x).out,
  QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq (C.coset d x)).symm⟩

def digit (d : ℤ) (x : K) : C.k := residue C.O (C.integral d x)

theorem normalized_diff {x y : K} {d : ℤ} (h : C.scaled d (x-y) ∈ C.O) :
    C.digit d x-C.digit d y = residue C.O ⟨C.scaled d (x-y),h⟩ := by
  have eq : C.coset d x = C.coset d y := QuotientAddGroup.eq_iff_sub_mem.mpr (by change C.scaled d x-C.scaled d y ∈ C.O; simpa [scaled,sub_div] using h)
  rw [digit,digit,← map_sub]; congr 1; apply Subtype.ext
  change C.scaled d x-(C.coset d x).out - (C.scaled d y-(C.coset d y).out) = _
  rw [eq]; simp only [scaled,sub_div]; ring

def digits : Digits K C.k where
  atLevel := C.digit
  ord x y := C.ord (x-y)
  below {x y d} h := by
    rcases eq_or_ne x y with rfl|hn
    · rfl
    have hx := sub_ne_zero.mpr hn
    apply sub_eq_zero.mp; rw [C.normalized_diff ((C.scaled_mem hx).mpr h.le)]
    apply (C.residue_zero (div_ne_zero hx (zpow_ne_zero _ C.pi_ne))).mpr
    change 0 < C.ord ((x-y)/C.π^d); rw [ord,ord_div_zpow _ hx C.pi_ne,C.order_one]; dsimp only [ord] at h; omega
  separates {x y} hn := by
    have hx := sub_ne_zero.mpr hn; apply sub_ne_zero.mp
    rw [C.normalized_diff ((C.scaled_mem hx).mpr le_rfl)]; intro eq
    have h := (C.residue_zero (div_ne_zero hx (zpow_ne_zero _ C.pi_ne))).mp eq
    change 0 < C.ord ((x-y)/C.π^(C.ord (x-y))) at h
    rw [ord,ord_div_zpow _ hx C.pi_ne,C.order_one] at h; simp at h

/-- Finite slope at a signed secant: the quotient belongs to the valuation
ring and has the stated residue. No invertibility of that residue is assumed. -/
def Slope (u v : K) (s : C.k) := ∃ h : v/u ∈ C.O, residue C.O ⟨v/u,h⟩ = s

theorem slope_zero {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) : C.Slope u v 0 ↔ C.ord u < C.ord v := by
  have eq := ord_div C.v hv hu
  constructor
  · rintro ⟨h,e⟩; have hp := (C.residue_zero (div_ne_zero hv hu)).mp e; change 0 < C.ord (v/u) at hp; dsimp [ord] at *; omega
  · intro lt; have hp : 0 < C.ord (v/u) := by dsimp [ord] at *; omega
    exact ⟨(mem_valuationSubring_iff_ord_nonneg C.v).mpr hp.le,(C.residue_zero (div_ne_zero hv hu)).mpr hp⟩

theorem slope_unit {u v : K} {s : C.k} (hu : u ≠ 0) (hv : v ≠ 0) (hs : s ≠ 0) (e : C.Slope u v s) : C.ord (v/u) = 0 := by
  obtain ⟨h,rfl⟩ := e; have le := (mem_valuationSubring_iff_ord_nonneg C.v).mp h
  exact le_antisymm (le_of_not_gt (mt (C.residue_zero (x:=⟨v/u,h⟩) (div_ne_zero hv hu)).mpr hs)) le

theorem slope_read {x x' y y' : K} {s : C.k} (hx : x ≠ x') (hy : y ≠ y') (sl : C.Slope (x-x') (y-y') s) :
    let d := min (C.ord (x-x')) (C.ord (y-y'))
    C.digit d y-C.digit d y' = s * (C.digit d x-C.digit d x') := by
  obtain ⟨hr,rfl⟩ := sl
  have hx' := sub_ne_zero.mpr hx; have hy' := sub_ne_zero.mpr hy
  have e := (mem_valuationSubring_iff_ord_nonneg C.v).mp hr; rw [ord_div _ hy' hx'] at e
  have h : C.ord (x-x') ≤ C.ord (y-y') := sub_nonneg.mp e
  dsimp only; rw [min_eq_left h,C.normalized_diff ((C.scaled_mem hy').mpr h),C.normalized_diff ((C.scaled_mem hx').mpr le_rfl),← map_mul]
  congr 1; apply Subtype.ext; change _ = ((y-y')/(x-x'))*C.scaled _ (x-x'); dsimp only [scaled]; field_simp

/-- Direct client entry for any normalized discretely valued field. The
ordinary complex plane of `T` is independent of the valued coordinates. -/
def exact (T : Table) (x y : ℂ → K) (s t : ℂ → C.k)
    (hx : Set.InjOn x T.sites) (hy : Set.InjOn y T.sites)
    (diff : ∀ h ∈ T.sites, s (T.w h 0) ≠ t (T.w h 1))
    (a : ∀ h ∈ T.sites, ∀ g ∈ T.sites, h ≠ g → T.w h 0 = T.w g 0 → C.Slope (x h-x g) (y h-y g) (s (T.w h 0)))
    (b : ∀ h ∈ T.sites, ∀ g ∈ T.sites, h ≠ g → T.w h 1 = T.w g 1 → C.Slope (x h-x g) (y h-y g) (t (T.w h 1)))
    (v : ∀ h ∈ T.sites, ∀ g ∈ T.sites, h ≠ g → T.w h 2 = T.w g 2 → C.ord (y h-y g) < C.ord (x h-x g)) : Exact C.digits T where
  x := x; y := y; x_inj := hx; y_inj := hy; s := s; t := t; different := diff; vertical := v
  finiteSlope h hh g hg hn i he := by
    fin_cases i
    · exact C.slope_read (hx.ne hh hg hn) (hy.ne hh hg hn) (a h hh g hg hn he)
    · exact C.slope_read (hx.ne hh hg hn) (hy.ne hh hg hn) (b h hh g hg hn he)
end Clock
end
end SecantZoom
