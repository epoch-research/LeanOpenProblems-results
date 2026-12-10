import Submission.QuadMixedModel
import Lean

/-! Literal tabulation for the 15-point catalogue. The macros only construct
data: validity (including all cone, hit and inverse tables) is proved by the
ordinary kernel checker `good_of_check`. No external input files are read. -/
namespace Erdos1020.Blocks.Mixed
open Lean Elab Term

private def unpack16 (x : Nat) : Nat := Id.run do
  let mut z := 0
  for i in [:x.log2+1] do
    if x.testBit i then z := z ||| (1 <<< (16*i))
  return z

elab "wide16%" n:num : term => return mkNatLit (unpack16 n.getNat)

private def tuples15 : Array (Nat × Nat × Nat × Nat) := Id.run do
  let mut q := #[]
  for x in [:16] do for y in [x+1:16] do for z in [y+1:16] do for t in [z+1:16] do
    q := q.push (x,y,z,t)
  return q

private def pointMask (x y z t : Nat) : Nat :=
  (1 <<< x) ||| (1 <<< y) ||| (1 <<< z) ||| (if t = 15 then 0 else 1 <<< t)

elab "quadInv%" : term => do
  let mut inv := 0
  let mut i := 0
  for (a,b,c,d) in tuples15 do
    inv := inv ||| (i <<< (16*pointMask a b c d)); i := i+1
  return mkNatLit inv

/-- Emit small *applications* of the factored entry constructor, not quadratic
arrays of literal incidence/cone masks. -/
elab "quadPage%" f:ident page:num : term => do
  let fn ← elabTerm f none
  let q := tuples15; let mut vals := #[]
  for j in [16*page.getNat:min (16*(page.getNat+1)) q.size] do
    let (x,y,z,t) := q[j]!
    vals := vals.push (mkAppN fn (#[x,y,z,t,pointMask x y z t].map mkNatLit))
  Meta.mkArrayLit (mkConst ``Entry) vals.toList

/-- Decode two compressed price vectors into 40-bit biased signed entries.
The checked block costs never rely on this decoder being correct. -/
elab "priceWord%" p:num q:num : term => do
  let mut out := 0; let mut pos := 0
  for code in [p.getNat,q.getNat] do
    let g := code % (2^20); let width := (code >>> 20) % 64
    let support := (code >>> 26) % 32768; let mut data := code >>> 41
    for v in [:15] do
      let mut val := 2^39
      if support.testBit v then
        val := val + (data % (2^width))*g - (2^(width-1))*g
        data := data >>> width
      out := out ||| (val <<< pos); pos := pos+40
  return mkNatLit out

lemma allN_iff {f : ℕ → Bool} {n : ℕ} : allN f n ↔ ∀ i < n, f i := by
  refine ⟨fun h _ hi => of_allN h hi,?_⟩
  induction n with
  | zero => simp [allN]
  | succ n ih =>
    intro h; exact Bool.and_eq_true_iff.mpr ⟨h n (by omega),ih (fun i hi => h i (by omega))⟩

end Erdos1020.Blocks.Mixed
