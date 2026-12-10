import FormalConjecturesUtil

/-! Radical coordinates for a threefold symmetric configuration. The indices of `rpt`
0 and 1 are the two centers, and the next six are their three leaves each.
The carrier at leaf `k` has factors `factor k a`, where `a = 0` denotes 1. -/
namespace E97Cert
noncomputable section

def d : ℝ := Real.sqrt 3
def w : ℂ := ⟨-(1/2 : ℝ), d/2⟩
def wc : ℂ := ⟨-(1/2 : ℝ), -d/2⟩
def zz (v : ℝ) : ℂ :=
  ⟨(1 - d*v/2 - v^2/2)/(1+v^2), (3*v/2 - d*v^2/2)/(1+v^2)⟩
def hh (c : ℝ) : ℝ := 2*c/(1+Real.sqrt (1-4*c^2))
def ii (b : ℝ) : ℝ := (Real.sqrt (d*b*(1+b^2)-3*b^2)-b)/(1-d*b)
def ep : ℝ := 1/(2:ℝ)^260
def mm : ℂ := ⟨-ep/(2*d),ep/2⟩
def bigB : ℂ := (1+mm)/(1-mm)
def ctr (j : Nat) : ℂ := if j=0 then 1 else bigB
def dd (j : Nat) : ℝ := Complex.normSq (ctr (1-j)/ctr j - wc)
def vv (j : Nat) : ℝ := Real.sqrt (3/dd j-1)
def tiny (j : Nat) : ℝ := hh ((3-dd j)/(3*d))
def rpt (j : Nat) : ℂ :=
  if j<2 then ctr j else
  let h := (j-2)/3
  ctr h * zz (match (j-2)%3 with | 0 => vv h | 1 => -vv h | _ => tiny h)
def tt (k : Nat) : ℝ := 1/(2:ℝ)^(40+4*(k-2))
def ss (k : Nat) : ℝ := hh ((tt k)^2/(d*(1+(tt k)^2)))
def factor (k a : Nat) : ℂ := match a with
  | 0 => 1 | 1 => zz (ss k) | 2 => zz (tt k) | 3 => zz (ii (tt k))
  | 4 => star (zz (ss k)) | 5 => star (zz (tt k)) | 6 => star (zz (ii (tt k)))
  | 7 => zz (ii (ss k)) | _ => zz (ii (ii (tt k)))
def rot (o : Nat) : ℂ := match o with | 0 => 1 | 1 => w | _ => wc
def site (o j k a : Nat) : ℂ := rot o * (rpt j * factor k a)

end
end E97Cert
