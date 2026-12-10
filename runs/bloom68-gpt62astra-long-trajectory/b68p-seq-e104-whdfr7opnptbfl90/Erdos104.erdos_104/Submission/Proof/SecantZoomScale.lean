import Submission.Proof.SecantZoomBase
import Mathlib.RingTheory.LaurentSeries

/-! # A common-scale split; Laurent series specialization
The coefficient at the minimum first-disagreement level is a normalized
residue (a common translation of all readings is immaterial). Only finitely
many coefficients, across *all* subsequent restrictions, need be embedded.
-/
namespace SecantZoom
noncomputable section
open Finset
open scoped Classical
variable {K k : Type*} [Field k]

structure Digits (K k : Type*) where
  atLevel : ℤ → K → k
  ord : K → K → ℤ
  below : ∀ {x y : K} {d}, d < ord x y → atLevel d x = atLevel d y
  separates : ∀ {x y : K}, x ≠ y → atLevel (ord x y) x ≠ atLevel (ord x y) y

/-- The leading signed secant relation, including slope zero. The relation
is required on **every pair** in a pin fiber in its assigned slot. -/
structure Exact (D : Digits K k) (T : Table) where
  x : ℂ → K
  y : ℂ → K
  x_inj : Set.InjOn x T.sites
  y_inj : Set.InjOn y T.sites
  s : ℂ → k
  t : ℂ → k
  different : ∀ h ∈ T.sites, s (T.w h 0) ≠ t (T.w h 1)
  finiteSlope : ∀ h ∈ T.sites, ∀ g ∈ T.sites, h ≠ g → ∀ i : Fin 2,
    T.w h i.castSucc = T.w g i.castSucc →
    let d := min (D.ord (x h) (x g)) (D.ord (y h) (y g))
    D.atLevel d (y h) - D.atLevel d (y g) =
      (if i = 0 then s (T.w h 0) else t (T.w h 1)) * (D.atLevel d (x h) - D.atLevel d (x g))
  vertical : ∀ h ∈ T.sites, ∀ g ∈ T.sites, h ≠ g → T.w h 2 = T.w g 2 →
    D.ord (y h) (y g) < D.ord (x h) (x g)

namespace Exact
variable {T : Table} {D : Digits K k} (E : Exact D T)
def level (hg : Pt) := min (D.ord (E.x hg.1) (E.x hg.2)) (D.ord (E.y hg.1) (E.y hg.2))
def levels := T.sites.offDiag.image E.level
def generators : Finset k := (role T T.sites 0).image E.s ∪ (role T T.sites 1).image E.t ∪
  E.levels.biUnion (fun d => T.sites.image (fun h => D.atLevel d (E.x h)) ∪
    T.sites.image (fun h => D.atLevel d (E.y h)))
abbrev part := Subfield.closure (E.generators : Set k)

/-- A total extension of the selected embedding; all uses in the proof are
on the indicated subfield. No embedding of the ambient residue field. -/
def read (φ : E.part →+* ℂ) (v : k) := if h : v ∈ E.part then φ ⟨v,h⟩ else 0

theorem read_eq (φ : E.part →+* ℂ) {v : k} (hv : v ∈ E.part) : E.read φ v = φ ⟨v,hv⟩ := dif_pos hv

theorem s_mem {h : ℂ} (hh : h ∈ T.sites) : E.s (T.w h 0) ∈ E.part :=
  Subfield.subset_closure (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (role_mem _ hh 0))))
theorem t_mem {h : ℂ} (hh : h ∈ T.sites) : E.t (T.w h 1) ∈ E.part :=
  Subfield.subset_closure (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (role_mem _ hh 1))))
theorem coeff_mem {h : ℂ} (hh : h ∈ T.sites) {d : ℤ} (hd : d ∈ E.levels) :
    D.atLevel d (E.x h) ∈ E.part ∧ D.atLevel d (E.y h) ∈ E.part := by
  constructor <;> apply Subfield.subset_closure <;> apply mem_union_right <;> apply mem_biUnion.mpr
  · exact ⟨d,hd,mem_union_left _ (mem_image_of_mem _ hh)⟩
  · exact ⟨d,hd,mem_union_right _ (mem_image_of_mem _ hh)⟩

def slopes (φ : E.part →+* ℂ) : Slopes := ⟨E.read φ ∘ E.s,E.read φ ∘ E.t⟩

private theorem intercept {S : Finset ℂ} {pin f : ℂ → ℂ}
    (h : ∀ a ∈ S, ∀ b ∈ S, pin a = pin b → f a = f b) : ∃ i : ℂ → ℂ, ∀ a ∈ S, f a = i (pin a) := by
  let i p := if hp : ∃ a ∈ S, pin a = p then f hp.choose else 0
  refine ⟨i,fun a ha => ?_⟩
  have hp : ∃ b ∈ S, pin b = pin a := ⟨a,ha,rfl⟩
  dsimp only [i]; rw [dif_pos hp]; exact h a ha _ hp.choose_spec.1 hp.choose_spec.2.symm

theorem normalize (φ : E.part →+* ℂ) {S : Finset ℂ} (hs : S ⊆ T.sites) (hm : 1 < S.card) :
    ∃ F z, Reads T S (E.slopes φ) F z ∧ 1 < (S.image z).card := by
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp hm
  obtain ⟨p,hp,hmin⟩ := exists_min_image S.offDiag E.level ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,hn⟩⟩
  let d := E.level p
  obtain ⟨hp1,hp2,hne⟩ := mem_offDiag.mp hp
  have hd : d ∈ E.levels := mem_image_of_mem _ (mem_offDiag.mpr ⟨hs hp1,hs hp2,hne⟩)
  let X := fun h => E.read φ (D.atLevel d (E.x h))
  let Y := fun h => E.read φ (D.atLevel d (E.y h))
  let z := fun h => (X h,Y h)
  have inj {u v : k} (hu : u ∈ E.part) (hv : v ∈ E.part) : E.read φ u = E.read φ v → u = v := by
    rw [E.read_eq φ hu,E.read_eq φ hv]; exact fun e => congrArg Subtype.val (φ.injective e)
  have ne : z p.1 ≠ z p.2 := by
    intro eq
    have e1 := inj (E.coeff_mem (hs hp1) hd).1 (E.coeff_mem (hs hp2) hd).1 (congrArg Prod.fst eq)
    have e2 := inj (E.coeff_mem (hs hp1) hd).2 (E.coeff_mem (hs hp2) hd).2 (congrArg Prod.snd eq)
    dsimp [d,level] at e1 e2
    rcases le_total (D.ord (E.x p.1) (E.x p.2)) (D.ord (E.y p.1) (E.y p.2)) with h|h
    · rw [min_eq_left h] at e1; exact D.separates (E.x_inj.ne (hs hp1) (hs hp2) hne) e1
    · rw [min_eq_right h] at e2; exact D.separates (E.y_inj.ne (hs hp1) (hs hp2) hne) e2
  have slope (i : Fin 2) (h : ℂ) (hh : h ∈ S) (g : ℂ) (hg : g ∈ S) (he : T.w h i.castSucc = T.w g i.castSucc) :
      Y h - Y g = E.read φ (if i = 0 then E.s (T.w h 0) else E.t (T.w h 1)) * (X h-X g) := by
    by_cases eq : h = g
    · simp [eq]
    have hle := hmin (h,g) (mem_offDiag.mpr ⟨hh,hg,eq⟩)
    change d ≤ E.level (h,g) at hle
    rcases lt_or_eq_of_le hle with lt | eqd
    · have ex := D.below (lt_of_lt_of_le lt (min_le_left ..)); have ey := D.below (lt_of_lt_of_le lt (min_le_right ..))
      simp [X,Y,ex,ey]
    have h0 := E.finiteSlope h (hs hh) g (hs hg) eq i he
    change D.atLevel (E.level (h,g)) _ - _ = _ at h0
    dsimp [level] at eqd; dsimp [level] at h0; rw [← eqd] at h0
    have mems : (if i = 0 then E.s (T.w h 0) else E.t (T.w h 1)) ∈ E.part := by split <;> first | exact E.s_mem (hs hh) | exact E.t_mem (hs hh)
    obtain ⟨hx,hy⟩ := E.coeff_mem (hs hh) hd; obtain ⟨gx,gy⟩ := E.coeff_mem (hs hg) hd
    dsimp [X,Y]; rw [E.read_eq _ hx,E.read_eq _ hy,E.read_eq _ gx,E.read_eq _ gy,E.read_eq _ mems,← map_sub,← map_sub,← map_mul]
    exact congrArg φ (Subtype.ext h0)
  have vert (h : ℂ) (hh : h ∈ S) (g : ℂ) (hg : g ∈ S) (he : T.w h 2 = T.w g 2) : X h = X g := by
    rcases eq_or_ne h g with rfl|hn
    · rfl
    have le := hmin (h,g) (mem_offDiag.mpr ⟨hh,hg,hn⟩)
    exact congrArg (E.read φ) (D.below (lt_of_le_of_lt (le.trans (min_le_right ..)) (E.vertical h (hs hh) g (hs hg) hn he)))
  obtain ⟨I,hI⟩ := intercept (S:=S) (pin:=fun h => T.w h 0) (f:=fun h => Y h - (E.slopes φ).s (T.w h 0)*X h) (by
    intro h hh g hg he; have e := slope 0 h hh g hg he; simp [slopes] at e ⊢; rw [← he]; linear_combination e)
  obtain ⟨J,hJ⟩ := intercept (S:=S) (pin:=fun h => T.w h 1) (f:=fun h => Y h - (E.slopes φ).t (T.w h 1)*X h) (by
    intro h hh g hg he; have e := slope 1 h hh g hg he; simp [slopes] at e ⊢; rw [← he]; linear_combination e)
  obtain ⟨V,hV⟩ := intercept vert
  exact ⟨⟨I,J,V⟩,z,fun h hh => ⟨by dsimp [z,Slopes.A]; linear_combination hI h hh,by dsimp [z,Slopes.B]; linear_combination hJ h hh,hV h hh⟩,
    one_lt_card.mpr ⟨_,mem_image_of_mem _ hp1,_,mem_image_of_mem _ hp2,ne⟩⟩

def zoom (φ : E.part →+* ℂ) : Zoom where
  T := T
  l := E.slopes φ
  transverse h hh := by
    dsimp [slopes]; rw [E.read_eq _ (E.s_mem hh),E.read_eq _ (E.t_mem hh)]
    exact fun he => E.different h hh (congrArg Subtype.val (φ.injective he))
  split _ := E.normalize φ
end Exact

/-- Actual Laurent coefficient normalization, with signed differences. -/
def laurent (k : Type*) [Field k] : Digits (LaurentSeries k) k where
  atLevel d f := f.coeff d
  ord f g := (f-g).order
  below h := sub_eq_zero.mp (HahnSeries.coeff_sub.symm.trans (HahnSeries.coeff_eq_zero_of_lt_order h))
  separates h e := sub_ne_zero.mpr h (HahnSeries.coeff_order_eq_zero.mp (HahnSeries.coeff_sub.trans (sub_eq_zero.mpr e)))

/-- For nonzero signed differences, either a strictly flatter order (slope 0)
or a unit quotient with the prescribed leading coefficient. -/
def LaurentSlope (u v : LaurentSeries k) (s : k) :=
  (s = 0 ∧ u.order < v.order) ∨ ((v/u).order = 0 ∧ (v/u).leadingCoeff = s)

theorem LaurentSlope.read {u v : LaurentSeries k} {s : k} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : LaurentSlope u v s) : v.coeff (min u.order v.order) = s*u.coeff (min u.order v.order) := by
  rcases h with ⟨rfl,h⟩ | ⟨ho,hc⟩
  · simp [min_eq_left h.le,HahnSeries.coeff_eq_zero_of_lt_order h]
  have he := div_mul_cancel₀ v hu
  have heo := congrArg HahnSeries.order he
  rw [HahnSeries.order_mul (div_ne_zero hv hu) hu,ho,zero_add] at heo
  have hel := congrArg HahnSeries.leadingCoeff he
  rw [HahnSeries.leadingCoeff_mul,hc,HahnSeries.leadingCoeff_eq,HahnSeries.leadingCoeff_eq] at hel
  simpa [min_eq_left heo.le,heo] using hel.symm

def ofLaurent (T : Table) (x y : ℂ → LaurentSeries k) (s t : ℂ → k)
    (hx : Set.InjOn x T.sites) (hy : Set.InjOn y T.sites)
    (hne : ∀ h ∈ T.sites, s (T.w h 0) ≠ t (T.w h 1))
    (hf : ∀ h ∈ T.sites, ∀ g ∈ T.sites, h ≠ g → ∀ i : Fin 2, T.w h i.castSucc = T.w g i.castSucc →
      LaurentSlope (x h-x g) (y h-y g) (if i = 0 then s (T.w h 0) else t (T.w h 1)))
    (hv : ∀ h ∈ T.sites, ∀ g ∈ T.sites, h ≠ g → T.w h 2 = T.w g 2 → (y h-y g).order < (x h-x g).order) : Exact (laurent k) T where
  x := x; y := y; x_inj := hx; y_inj := hy; s := s; t := t; different := hne
  vertical := hv
  finiteSlope h hh g hg hn i he := by
    simpa only [laurent,HahnSeries.coeff_sub] using (hf h hh g hg hn i he).read (sub_ne_zero.mpr (hx.ne hh hg hn)) (sub_ne_zero.mpr (hy.ne hh hg hn))
end
end SecantZoom
