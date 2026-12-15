import Submission.Erdos406SparseObstructions

/-! Boolean tables for a possible four-unit sparse-exponent classification. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

namespace Erdos406SparseFourDefs

open Erdos406SparseCertificates

/-- Check only sorted triples: addition is commutative, so these include
all sums of at most three sparse powers modulo `3^26`. -/
def lowFour (v : ℕ) : Bool :=
  (List.range 27).all fun k => (List.range (k+1)).all fun j =>
    (List.range (j+1)).all fun i =>
      !passing v 0 (atom i+atom j+atom k) 27

def highFour : Bool :=
  (List.range 24).all fun k => (List.range (k+1)).all fun j =>
    (List.range (j+1)).all fun i =>
      !good ((73457824903*(1+3*(atom i+atom j+atom k))) % 3^24)

def lowShiftFour (v : ℕ) : Bool :=
  (List.range 18).all fun j => (List.range (j+1)).all fun i =>
    !passing v 1 (atom i+atom j) 18

def highShiftFour : Bool :=
  (List.range 11).all fun j => (List.range (j+1)).all fun i =>
    !good ((4*101266*(1+3*(atom i+atom j))) % 3^11)

def lowOffsetFour (v : ℕ) : Bool :=
  (List.range 10).all fun i => !passing v 4 (atom i) 10

def highOffsetFour : Bool :=
  (List.range 8).all fun i => !good ((256*2851*(1+3*atom i)) % 3^8)

end Erdos406SparseFourDefs
