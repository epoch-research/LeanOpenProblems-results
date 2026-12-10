import FormalConjecturesUtil

/-! Common numerical scales for the digit construction. -/
namespace Erdos138.Param

def len (t : ℕ) := t^20
def rad (t : ℕ) := 2^(t^8)
def dim (C t : ℕ) := C*t^12
def q (t : ℕ) := 10*(len t+1)^2+1
def total (C t : ℕ) := (rad t)^(dim C t)
def raw (C t : ℕ) := (total C t)^2
def vb (C t : ℕ) := dim C t*(rad t)^2
def coeff (C t : ℕ) := 10*(len t+1)^2*dim C t*(rad t)^2
def paths (C t : ℕ) := (dim C t*rad t*(q t)^(dim C t)+1)^2 * ((10*(len t+1))^12)^(dim C t)
def palMax (t : ℕ) := 2^(t^3)
end Erdos138.Param
