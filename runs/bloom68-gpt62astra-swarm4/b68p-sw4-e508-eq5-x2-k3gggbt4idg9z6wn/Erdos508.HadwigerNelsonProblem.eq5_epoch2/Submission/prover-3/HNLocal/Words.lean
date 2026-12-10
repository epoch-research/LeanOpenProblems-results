import Std

/-
 The local C4 compatibility certificate in f54. Base-three digits of a six-word,
 least significant first: 0=X, 1=Y, 2=S. All finite checks use kernel `decide`.
-/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Hub508

def slots : List Nat := [0,1,2,3,4,5]
def digit (w i : Nat) : Nat := (w / 3^(i%6))%3
def xy (a b : Nat) : Bool := (a == 0 && b == 1) || (a == 1 && b == 0)
def valid (w : Nat) : Bool := slots.all fun i =>
  digit w i != digit w (i+1) && !xy (digit w i) (digit w (i+3))
def words : List Nat := (List.range 729).filter valid
def compat (w v : Nat) : Bool := slots.all fun i =>
  [w,v].all fun a => [w,v].all fun b =>
    let t := digit a i
    (!(t == digit b (i+1) && t < 2)) && !xy t (digit b (i+3))
def shift (w : Nat) : Nat := w/3 + (w%3)*243
-- A period-three word is an isolated stratum. In the two other components
-- the occurrences of S have opposite slot parities.
def component (w : Nat) : Nat :=
  if shift (shift (shift w)) == w then 2+w else
    if [0,2,4].any (fun i => digit w i == 2) then 1 else 0

theorem word_count : words.length = 34 := by decide

theorem admissible_compatible {w v : Nat} (hw : w < 729) (hv : v < 729)
    (h1 : valid w = true) (h2 : valid v = true) (hc : compat w v = true) :
    component w = component v := by
  have h : words.all (fun x => words.all (fun y => !compat x y || component x == component y)) = true := by decide
  have hw' : w ∈ words := by simp [words,hw,h1]
  have hv' : v ∈ words := by simp [words,hv,h2]
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h w hw') v hv'
  simpa [hc] using h'

theorem no_shift {w : Nat} (hw : w < 729) (h1 : valid w = true) :
    component w ≠ component (shift w) := by
  have h : words.all (fun x => component x != component (shift x)) = true := by decide
  have hw' : w ∈ words := by simp [words,hw,h1]
  simpa using List.all_eq_true.mp h w hw'

end Hub508
#print axioms Hub508.admissible_compatible
#print axioms Hub508.no_shift
