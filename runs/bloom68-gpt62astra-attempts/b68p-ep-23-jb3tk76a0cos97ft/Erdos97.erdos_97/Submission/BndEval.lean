import Submission.BndWitness

/-! Straight-line evaluation of the radical formulas, with correctness proved compositionally.
Only the root endpoints and the shared block outputs are supplied as data. -/

namespace E97Cert.Bnd

local instance (n : ℕ) : OfNat Box n := ⟨Box.num n⟩
local instance : Add Box := ⟨Box.add⟩
local instance : Sub Box := ⟨Box.sub⟩
local instance : Neg Box := ⟨Box.neg⟩
local instance : Mul Box := ⟨Box.mul⟩
local instance : Div Box := ⟨Box.div⟩

private theorem n1 : (1:Box).fits 1 := by change (Box.num 1).fits 1; simpa using Box.fits_num 1
private theorem n2 : (2:Box).fits 2 := by change (Box.num 2).fits 2; simpa using Box.fits_num 2
private theorem n3 : (3:Box).fits 3 := by change (Box.num 3).fits 3; simpa using Box.fits_num 3
private theorem n4 : (4:Box).fits 4 := by change (Box.num 4).fits 4; simpa using Box.fits_num 4

def cD : Box := Box.root seedD 3

theorem fits_d : cD.fits d := Box.fits_root _ n3

def cW : Rect := ⟨-(1/2 : Box),cD/2⟩
def cWc : Rect := ⟨-(1/2 : Box),-cD/2⟩

theorem fits_w : cW.fits w := ⟨Box.fits_neg (Box.fits_div n1 n2),Box.fits_div fits_d n2⟩
theorem fits_wc : cWc.fits wc := ⟨Box.fits_neg (Box.fits_div n1 n2),Box.fits_div (Box.fits_neg fits_d) n2⟩

def cZZ (v : Box) : Rect :=
  ⟨(1 - cD*v/2 - v.sq/2)/(1+v.sq), (3*v/2 - cD*v.sq/2)/(1+v.sq)⟩

theorem fits_zz {v : Box} {x : ℝ} (h : v.fits x) : (cZZ v).fits (zz x) := by
  have hs := Box.fits_sq h
  have hg := Box.fits_add n1 hs
  exact ⟨Box.fits_div (Box.fits_sub (Box.fits_sub n1 (Box.fits_div (Box.fits_mul fits_d h) n2))
    (Box.fits_div hs n2)) hg,
    Box.fits_div (Box.fits_sub (Box.fits_div (Box.fits_mul n3 h) n2)
      (Box.fits_div (Box.fits_mul fits_d hs) n2)) hg⟩

def cHH (seed c : Box) : Box := 2*c/(1+Box.root seed (1-4*c.sq))

theorem fits_hh (seed : Box) {c : Box} {x : ℝ} (h : c.fits x) : (cHH seed c).fits (hh x) :=
  Box.fits_div (Box.fits_mul n2 h) (Box.fits_add n1 (Box.fits_root seed
    (Box.fits_sub n1 (Box.fits_mul n4 (Box.fits_sq h)))))

def cII (seed b : Box) : Box := ((Box.root seed (cD*b*(1+b.sq)-3*b.sq))-b)/(1-cD*b)

theorem fits_ii (seed : Box) {b : Box} {x : ℝ} (h : b.fits x) : (cII seed b).fits (ii x) := by
  have hs := Box.fits_sq h
  have hd := Box.fits_mul fits_d h
  exact Box.fits_div (Box.fits_sub (Box.fits_root seed (Box.fits_sub
    (Box.fits_mul hd (Box.fits_add n1 hs)) (Box.fits_mul n3 hs))) h) (Box.fits_sub n1 hd)

def twopow (k : ℕ) : Box := Box.num (2^k)
private theorem fits_twopow (k : ℕ) : (twopow k).fits ((2:ℝ)^k) := by
  simpa [twopow] using Box.fits_num (2^k)

def cEp : Box := 1/twopow 260
def cM : Rect := ⟨-cEp/(2*cD), cEp/2⟩
def cB : Rect := (Rect.one.add cM).div (Rect.one.sub cM)
def cCtr (j : ℕ) : Rect := if j=0 then Rect.one else cB
def cDD (j : ℕ) : Box := (( (cCtr (1-j)).div (cCtr j)).sub cWc).normSq
def cVV (j : ℕ) : Box := Box.root (seedV j) (3 / cDD j - 1)
def cTiny (j : ℕ) : Box := cHH (seedTiny j) ((3-cDD j)/(3*cD))

theorem fits_ep : cEp.fits ep := Box.fits_div n1 (fits_twopow 260)
theorem fits_mm : cM.fits mm := ⟨Box.fits_div (Box.fits_neg fits_ep) (Box.fits_mul n2 fits_d), Box.fits_div fits_ep n2⟩
theorem fits_bigB : cB.fits bigB := Rect.fits_div (Rect.fits_add Rect.fits_one fits_mm) (Rect.fits_sub Rect.fits_one fits_mm)

theorem fits_ctr (j : ℕ) : (cCtr j).fits (ctr j) := by
  unfold cCtr ctr; split
  · exact Rect.fits_one
  · exact fits_bigB

theorem fits_dd (j : ℕ) : (cDD j).fits (dd j) :=
  Rect.fits_normSq (Rect.fits_sub (Rect.fits_div (fits_ctr _) (fits_ctr _)) fits_wc)

theorem fits_vv (j : ℕ) : (cVV j).fits (vv j) :=
  Box.fits_root _ (Box.fits_sub (Box.fits_div n3 (fits_dd _)) n1)

theorem fits_tiny (j : ℕ) : (cTiny j).fits (tiny j) :=
  fits_hh _ (Box.fits_div (Box.fits_sub n3 (fits_dd _)) (Box.fits_mul n3 fits_d))

def cRpt (j : ℕ) : Rect :=
  if j<2 then cCtr j else
  let h := (j-2)/3
  (cCtr h).mul (cZZ (match (j-2)%3 with | 0 => cVV h | 1 => -(cVV h) | _ => cTiny h))

theorem fits_rpt (j : ℕ) : (cRpt j).fits (rpt j) := by
  unfold cRpt rpt; split
  · exact fits_ctr _
  · apply Rect.fits_mul (fits_ctr _) (fits_zz _)
    generalize (j-2)%3 = m
    match m with
    | 0 => exact fits_vv _
    | 1 => exact Box.fits_neg (fits_vv _)
    | _+2 => exact fits_tiny _

def cTT (k : ℕ) : Box := 1/twopow (40+4*(k-2))
def cSS (k : ℕ) : Box := cHH (seedS k) ((cTT k).sq/(cD*(1+(cTT k).sq)))
def cIT (k : ℕ) : Box := cII (seedIT k) (cTT k)

theorem fits_tt (k : ℕ) : (cTT k).fits (tt k) := Box.fits_div n1 (fits_twopow _)

theorem fits_ss (k : ℕ) : (cSS k).fits (ss k) := by
  have ht := Box.fits_sq (fits_tt k)
  exact fits_hh _ (Box.fits_div ht (Box.fits_mul fits_d (Box.fits_add n1 ht)))

theorem fits_it (k : ℕ) : (cIT k).fits (ii (tt k)) := fits_ii _ (fits_tt k)

def cFactor (k a : ℕ) : Rect := match a with
  | 0 => Rect.one | 1 => cZZ (cSS k) | 2 => cZZ (cTT k) | 3 => cZZ (cIT k)
  | 4 => (cZZ (cSS k)).conj | 5 => (cZZ (cTT k)).conj | 6 => (cZZ (cIT k)).conj
  | 7 => cZZ (cII (seedIS k) (cSS k)) | _ => cZZ (cII (seedIIT k) (cIT k))

theorem fits_factor (k a : ℕ) : (cFactor k a).fits (factor k a) := by
  match a with
  | 0 => exact Rect.fits_one
  | 1 => exact fits_zz (fits_ss _)
  | 2 => exact fits_zz (fits_tt _)
  | 3 => exact fits_zz (fits_it _)
  | 4 => exact Rect.fits_conj (fits_zz (fits_ss _))
  | 5 => exact Rect.fits_conj (fits_zz (fits_tt _))
  | 6 => exact Rect.fits_conj (fits_zz (fits_it _))
  | 7 => exact fits_zz (fits_ii _ (fits_ss _))
  | _+8 => exact fits_zz (fits_ii _ (fits_it _))

def cRot (o : ℕ) : Rect := match o with | 0 => Rect.one | 1 => cW | _ => cWc

theorem fits_rot (o : ℕ) : (cRot o).fits (rot o) := by
  match o with
  | 0 => exact Rect.fits_one
  | 1 => exact fits_w
  | _+2 => exact fits_wc

end E97Cert.Bnd

namespace E97Cert
open Bnd

/-- Both radicands used to define the two small frames have positive denominators, and
both squared distances are strictly below 3. -/
theorem ddBounds (j : Nat) (hj : j < 2) : 0 < dd j ∧ dd j < 3 := by
  have all : ∀ i < 2, (cDD i).ok = true ∧ 0 < (cDD i).lo ∧ (cDD i).hi < den*3 := by decide +kernel
  obtain ⟨ok,L,U⟩ := all j hj
  obtain ⟨lo,hi⟩ := fits_dd j ok
  constructor
  · exact pos_of_mul_pos_right ((show (0:ℝ) < (cDD j).lo by exact_mod_cast L).trans_le lo) den_posR.le
  · apply (mul_lt_mul_iff_right₀ den_posR).mp
    exact hi.trans_lt (by exact_mod_cast U)

/-- The real coordinate of each center is positive. -/
theorem ctr_ne (j : Nat) (hj : j < 2) : ctr j ≠ 0 := by
  have all : ∀ i < 2, (cCtr i).re.ok = true ∧ 0 < (cCtr i).re.lo := by decide +kernel
  obtain ⟨ok,L⟩ := all j hj
  have h := ((fits_ctr j).1 ok).1
  have p := (show (0:ℝ) < (cCtr j).re.lo by exact_mod_cast L).trans_le h
  intro hz
  simp [hz] at p

end E97Cert
