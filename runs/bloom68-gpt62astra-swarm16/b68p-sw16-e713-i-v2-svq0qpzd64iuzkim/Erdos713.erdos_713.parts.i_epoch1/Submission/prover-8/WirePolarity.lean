import FormalConjecturesUtil

/-! Affine-polarity flag transport along stars for the characteristic-two wire construction. -/

namespace Erdos713.WirePolarity

variable {K : Type*} [Field K]

/-- Affine polarity incidence, with loops allowed; symmetry lets the same coordinates be
used on either side of a bipartite pattern in the ordinary host. -/
def Flag (u v : K × K) : Prop := u.2 + v.2 = u.1 * v.1

theorem flag_comm (u v : K × K) : Flag u v ↔ Flag v u := by simp [Flag, add_comm, mul_comm]

theorem eq_of_flag_of_fst {c u v : K × K} (hu : Flag c u) (hv : Flag c v) (h : u.1 = v.1) :
    u = v := by
  apply Prod.ext h
  exact add_left_cancel (hu.trans ((congrArg (c.1 * ·) h).trans hv.symm))

theorem flag_iff_product {u v x y : K × K} (hx : Flag u x) (hy : Flag v y) :
    Flag x y ↔ (x.1-v.1)*(y.1-u.1) = u.1*v.1-u.2-v.2 := by
  change u.2 + x.2 = _ at hx
  change v.2 + y.2 = _ at hy
  constructor
  · intro h; unfold Flag at h
    linear_combination hx + hy - h
  · intro h; unfold Flag
    linear_combination hx + hy - h

/-- A center and a marked zero leaf, plus a family of other leaves. -/
structure Star (K : Type*) [Field K] (ι : Type*) where
  center : K × K
  basePt : K × K
  pt : ι → K × K
  base_flag : Flag center basePt
  star_flag : ∀ i, Flag center (pt i)
  distinct : Function.Injective pt
  nonbase : ∀ i, pt i ≠ basePt

variable {ι κ : Type*}

namespace Star

def coord (S : Star K ι) (i : ι) : K := ((S.pt i).1 - S.basePt.1)⁻¹

theorem fst_inj (S : Star K ι) : Function.Injective fun i => (S.pt i).1 := by
  exact fun i j h => S.distinct (eq_of_flag_of_fst (S.star_flag i) (S.star_flag j) h)

theorem fst_ne (S : Star K ι) (i : ι) : (S.pt i).1 ≠ S.basePt.1 := by
  exact fun h => S.nonbase i (eq_of_flag_of_fst (S.star_flag i) S.base_flag h)

theorem coord_inj (S : Star K ι) : Function.Injective S.coord := by
  intro i j h
  exact S.fst_inj <| sub_left_inj.1 <| inv_injective h

/-- The zero flag and any two nonzero flags suffice to define an invertible affine transport on
marked coordinates, characterizing *all* the other crossing flags (not only required ones). -/
theorem transition {S : Star K ι} {T : Star K κ}
    {i j : ι} {a b : κ} (hij : i ≠ j) (hab : a ≠ b) (h₀ : Flag S.basePt T.basePt)
    (h₁ : Flag (S.pt i) (T.pt a)) (h₂ : Flag (S.pt j) (T.pt b)) :
    ∃ m c : K, m ≠ 0 ∧ ∀ (x : ι) (y : κ),
      (Flag (S.pt x) (T.pt y) ↔ T.coord y = m * S.coord x + c) := by
  let U := S.basePt.1 - T.center.1
  let V := T.basePt.1 - S.center.1
  have H₀ := (flag_iff_product S.base_flag T.base_flag).mp h₀
  have H₁ := (flag_iff_product (S.star_flag i) (T.star_flag a)).mp h₁
  have H₂ := (flag_iff_product (S.star_flag j) (T.star_flag b)).mp h₂
  have Hnz : U*V ≠ 0 := by
    intro h
    change (S.basePt.1 - T.center.1) * (T.basePt.1 - S.center.1) = 0 at h
    have eq₁ := H₁.trans (H₀.symm.trans h)
    have eq₂ := H₂.trans (H₀.symm.trans h)
    by_cases H : U = 0
    · have h := sub_eq_zero.1 H
      have ha := (mul_eq_zero.mp eq₁).resolve_left (sub_ne_zero.mpr (h ▸ S.fst_ne i))
      have hb := (mul_eq_zero.mp eq₂).resolve_left (sub_ne_zero.mpr (h ▸ S.fst_ne j))
      exact hab (T.fst_inj ((sub_eq_zero.1 ha).trans (sub_eq_zero.1 hb).symm))
    · have hV := (mul_eq_zero.mp h).resolve_left H
      have h := sub_eq_zero.1 hV
      have ha := (mul_eq_zero.mp eq₁).resolve_right (sub_ne_zero.mpr (h ▸ T.fst_ne a))
      have hb := (mul_eq_zero.mp eq₂).resolve_right (sub_ne_zero.mpr (h ▸ T.fst_ne b))
      exact hij (S.fst_inj ((sub_eq_zero.1 ha).trans (sub_eq_zero.1 hb).symm))
  have hU : U ≠ 0 := fun h => Hnz (by rw [h,zero_mul])
  have hV : V ≠ 0 := fun h => Hnz (by rw [h,mul_zero])
  refine ⟨-U/V,-1/V,div_ne_zero (neg_ne_zero.mpr hU) hV,?_⟩
  intro x y
  rw [flag_iff_product (S.star_flag x) (T.star_flag y), ← H₀]
  have hx := sub_ne_zero.mpr (S.fst_ne x)
  have hy := sub_ne_zero.mpr (T.fst_ne y)
  unfold coord
  constructor
  · intro h
    field_simp [hx,hy,hV]
    dsimp only [U,V]
    linear_combination h
  · intro h
    field_simp [hx,hy,hV] at h
    dsimp only [U,V] at h
    linear_combination h

end Star


/-- Twice oriented area. -/
def area (p q r : K × K) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)

def Col (p q r : K × K) : Prop := area p q r = 0

lemma col_transfer {a b c d p : K × K} (hab : a.1 ≠ b.1) (hcd : c.1 ≠ d.1)
    (hc : Col a b c) (hd : Col a b d) : Col c d p ↔ Col a b p := by
  change area a b c = 0 at hc
  change area a b d = 0 at hd
  have H : (b.1-a.1) * area c d p = (d.1-c.1)*area a b p := by
    unfold area at *
    linear_combination (p.1-d.1)*hc + (c.1-p.1)*hd
  constructor <;> intro h
  · have hz : (d.1-c.1)*area a b p = 0 := H.symm.trans <| mul_eq_zero_of_right _ h
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hcd.symm)
  · have hz : (b.1-a.1)*area c d p = 0 := H.trans <| mul_eq_zero_of_right _ h
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab.symm)

/-- Homogeneous normalization in an affine frame; unlike division by a determinant, this
is meaningful even in the singular case. -/
def fromFrame (a b c p : K × K) : K × K := (area a p c, area a b p)

theorem area_fromFrame (a b c p q r : K × K) :
    area (fromFrame a b c p) (fromFrame a b c q) (fromFrame a b c r) = area a b c * area p q r := by
  unfold fromFrame area
  dsimp only
  ring

theorem fromFrame_inj {a b c : K × K} (h : area a b c ≠ 0) :
    Function.Injective (fromFrame a b c) := by
  intro p q hp
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  change area a p c = area a q c at h₁
  change area a b p = area a b q at h₂
  apply Prod.ext
  · apply mul_left_cancel₀ h
    unfold area at *
    linear_combination (b.1-a.1)*h₁ + (c.1-a.1)*h₂
  · apply mul_left_cancel₀ h
    unfold area at *
    linear_combination (b.2-a.2)*h₁ + (c.2-a.2)*h₂

private theorem diag_normal [CharP K 2] (w : K) (hw : w ≠ 0) (d x y z : K × K)
    (hdb : d ≠ (w,0)) (hdc : d ≠ (0,w))
    (h₁ : Col (0,0) (w,0) x) (h₂ : Col (0,w) d x)
    (h₃ : Col (0,0) (0,w) y) (h₄ : Col (w,0) d y)
    (h₅ : Col (0,0) d z) (h₆ : Col (w,0) (0,w) z) : Col x y z := by
  obtain ⟨u,v⟩ := d
  obtain ⟨x,x'⟩ := x
  obtain ⟨y',y⟩ := y
  obtain ⟨p,q⟩ := z
  unfold Col area at *
  dsimp only at *
  have hx' : x' = 0 := by
    apply (mul_eq_zero.mp (show w*x'=0 by linear_combination h₁)).resolve_left hw
  have hy' : y' = 0 := by
    apply (mul_eq_zero.mp (show w*y'=0 by linear_combination -h₃)).resolve_left hw
  subst x' y'
  have hx : (v-w)*x = -w*u := by linear_combination -h₂
  have hy : (u-w)*y = -w*v := by linear_combination h₄
  have hpq : p+q=w := by
    apply mul_left_cancel₀ hw
    linear_combination -h₆
  have huz : u*q=v*p := by linear_combination h₅
  have hvw : v-w ≠ 0 := by
    intro h
    have hv := sub_eq_zero.1 h
    have hu : w*u = 0 := by linear_combination hx - x*h
    exact hdc (Prod.ext ((mul_eq_zero.mp hu).resolve_left hw) hv)
  have huw : u-w ≠ 0 := by
    intro h
    have hu := sub_eq_zero.1 h
    have hv : w*v = 0 := by linear_combination hy - y*h
    exact hdb (Prod.ext hu ((mul_eq_zero.mp hv).resolve_left hw))
  suffices hh : ((v-w)*(u-w))*((0-x)*(q-0)-(y-0)*(p-x))=0 from
    (mul_eq_zero.mp hh).resolve_left (mul_ne_zero hvw huw)
  linear_combination (u-w)*(y-q)*hx - (w*u+(v-w)*p)*hy
    + w*(u+v-w)*huz + w*u*v*hpq - (w*v*p)*w*(CharTwo.two_eq_zero (R := K))
    + (-v*w*u*q+v*w^2*u+v^2*w*p)*(CharTwo.two_eq_zero (R := K))

/-- Diagonal points of a complete quadrangle in a field of characteristic two are collinear.
The collinear-corners case is included; only distinct first coordinates are assumed. -/
theorem diagonal_col [CharP K 2] (a b c d x y z : K × K)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (had : a.1 ≠ d.1)
    (hbd : b.1 ≠ d.1) (hcd : c.1 ≠ d.1) (hcx : c.1 ≠ x.1) (hxy : x.1 ≠ y.1)
    (h₁ : Col a b x) (h₂ : Col c d x) (h₃ : Col a c y)
    (h₄ : Col b d y) (h₅ : Col a d z) (h₆ : Col b c z) : Col x y z := by
  by_cases H : area a b c = 0
  · have ha : Col a b a := by simp [Col, area]
    have hd : Col a b d := (col_transfer hab hcx H h₁).mp <|
      show Col c x d by unfold Col area at h₂ ⊢; linear_combination -h₂
    have hy := (col_transfer hab hac ha H).mp h₃
    have hz := (col_transfer hab had ha hd).mp h₅
    exact (col_transfer hab hxy h₁ hy).mpr hz
  · let F := fromFrame a b c
    let w := area a b c
    have ha : F a = (0,0) := by simp [F,fromFrame,area]
    have hb : F b = (w,0) := by simp [F, w,fromFrame,area, mul_comm]
    have hc : F c = (0,w) := by simp [F, w,fromFrame,area,mul_comm]
    have cov (p q r : K × K) (h : Col p q r) : Col (F p) (F q) (F r) := by
      change area (fromFrame ..) _ _ = 0
      rw [area_fromFrame, h, mul_zero]
    have hdb : F d ≠ (w,0) := by rw [← hb]; exact fun h => hbd (congrArg Prod.fst ((fromFrame_inj H) h.symm))
    have hdc : F d ≠ (0,w) := by rw [← hc]; exact fun h => hcd (congrArg Prod.fst ((fromFrame_inj H) h.symm))
    have out := diag_normal w H (F d) (F x) (F y) (F z) hdb hdc
      (ha ▸ hb ▸ cov a b x h₁) (hc ▸ cov c d x h₂)
      (ha ▸ hc ▸ cov a c y h₃) (hb ▸ cov b d y h₄)
      (ha ▸ cov a d z h₅) (hb ▸ hc ▸ cov b c z h₆)
    change area (fromFrame ..) _ _ = 0 at out
    rw [area_fromFrame] at out
    exact (mul_eq_zero.mp out).resolve_left H


namespace Star

/-- Retain a subframe (the marked zero leaf is unchanged). -/
def restrict (S : Star K ι) (e : κ ↪ ι) : Star K κ :=
  ⟨S.center, S.basePt, S.pt ∘ e, S.base_flag, fun i => S.star_flag (e i),
    S.distinct.comp e.injective, fun i => S.nonbase (e i)⟩

@[simp] theorem coord_restrict (S : Star K ι) (e : κ ↪ ι) (i : κ) :
    (S.restrict e).coord i = S.coord (e i) := rfl

/-- The consecutive-star edge condition is a matching on the four leaves. -/
def Step (S T : Star K (Fin 3)) : Prop := Flag S.basePt T.basePt ∧ ∀ i, Flag (S.pt i) (T.pt i)

inductive Wire : Star K (Fin 3) → Star K (Fin 3) → Prop
  | refl (S : Star K (Fin 3)) : Wire S S
  | snoc {S T U} : Wire S T → Step T U → Wire S U

/-- Marked coordinates transform by an invertible affine function along every full wire. -/
theorem Wire.transport {S T : Star K (Fin 3)} (p : Wire S T) :
    ∃ m c : K, m ≠ 0 ∧ ∀ i, T.coord i = m*S.coord i + c := by
  induction p with
  | refl => exact ⟨1, 0, one_ne_zero, fun _ => by ring⟩
  | @snoc U T p h ih =>
    rcases ih with ⟨a, b, ha, hh⟩
    obtain ⟨c,d,hc,hw⟩ := transition (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 1) h.1 (h.2 0) (h.2 1)
    refine ⟨c*a,c*b+d,mul_ne_zero hc ha, fun i => ?_⟩
    rw [(hw i i).1 (h.2 i), hh]; ring

theorem Wire.of_chain {n : ℕ} (s : Fin (n+1) → Star K (Fin 3))
    (h : ∀ i : Fin n, Step (s i.castSucc) (s i.succ)) : Wire (s 0) (s (Fin.last n)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    apply Wire.snoc (ih (fun i => s i.castSucc) (fun j => h j.castSucc))
    exact h (Fin.last n)

def markPair (S T : Star K ι) (i : ι) : K × K := (S.coord i, T.coord i)

theorem Wire.col {S T : Star K (Fin 3)} (p : Wire S T) :
    Col (markPair S T 0) (markPair S T 1) (markPair S T 2) := by
  rcases p.transport with ⟨m,c,_,h⟩
  dsimp only [Col, area, markPair]
  rw [h 0,h 1,h 2]; ring

/-- The projectivity can also be propagated backward: a compatible terminal quadruple and a
last transition that is already a match on three leaves force its missing fourth edge. -/
theorem close_terminal {S U T : Star K (Fin 3)} (hs : Wire S U)
    (h₀ : Flag U.basePt T.basePt) (h₁ : Flag (U.pt 0) (T.pt 0)) (h₂ : Flag (U.pt 1) (T.pt 1))
    (hcol : Col (markPair S T 0) (markPair S T 1) (markPair S T 2)) : Flag (U.pt 2) (T.pt 2) := by
  obtain ⟨m, c, _, ht⟩ := hs.transport
  obtain ⟨l, d, _, hw⟩ := transition (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 1) h₀ h₁ h₂
  apply (hw 2 2).mpr
  apply mul_left_cancel₀ (sub_ne_zero.mpr (fun h => (by decide : (1 : Fin 3) ≠ 0) (S.coord_inj h)))
  rw [ht]
  dsimp only [Col, area, markPair] at hcol
  rw [(hw 0 0).mp h₁, (hw 1 1).mp h₂, ht, ht] at hcol
  linear_combination hcol

end Star

open Erdos713.WirePolarity.Star

/-- Position numbers of the quadrangle (0..3 = A,B,C,D; 4..6 = X,Y,Z). -/
def secants : Fin 6 → (Fin 3 ↪ Fin 7) := fun i =>
  ⟨(![![0,1,4], ![2,3,4], ![0,2,5], ![1,3,5], ![0,3,6], ![1,2,6]] : Fin 6 → Fin 3 → Fin 7) i,
   by fin_cases i <;> decide⟩

def terminal : Fin 3 ↪ Fin 7 := ⟨![4,5,6], by decide⟩

/-- Characteristic-two closure for the quadrangle's actual partial terminal wire: arbitrary
wire lengths, no non-collinearity hypothesis on the two boundary stars. -/
theorem wire_quadrangle [CharP K 2] (S T : Star K (Fin 7)) (before : Star K (Fin 3))
    (H : ∀ j, Wire (S.restrict (secants j)) (T.restrict (secants j)))
    (path : Wire (S.restrict terminal) before)
    (h₀ : Flag before.basePt T.basePt)
    (h₁ : Flag (before.pt 0) (T.pt 4)) (h₂ : Flag (before.pt 1) (T.pt 5)) :
    Flag (before.pt 2) (T.pt 6) := by
  let P := markPair S T
  have inj (i j : Fin 7) (h : i ≠ j) : (P i).1 ≠ (P j).1 := fun hh => h (S.coord_inj hh)
  have h := diagonal_col (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6)
    (inj 0 1 (by decide)) (inj 0 2 (by decide)) (inj 0 3 (by decide))
    (inj 1 3 (by decide)) (inj 2 3 (by decide)) (inj 2 4 (by decide)) (inj 4 5 (by decide))
    (H 0).col (H 1).col (H 2).col (H 3).col (H 4).col (H 5).col
  exact close_terminal (T := T.restrict terminal) path h₀ h₁ h₂ h

end Erdos713.WirePolarity
