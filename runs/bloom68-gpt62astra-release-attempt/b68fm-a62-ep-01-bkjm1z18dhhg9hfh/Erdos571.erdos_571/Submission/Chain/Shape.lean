import Submission.Chain.Base

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace SC
open Finset
open scoped Classical
noncomputable section

/-- Chain roles use global site indices. An arm's last vertex is its long tip. -/
def site (i : ℕ) := 4*i
def pin (i : ℕ) := 4*i+1
def arm (i a j : ℕ) := 4*(Nat.pair i (Nat.pair a j))+2
def link (i j : ℕ) := 4*(Nat.pair i j)+3

def leg (i a j : ℕ) := if j = 0 then site i else arm i a j
def rail (k i j : ℕ) := if j = 0 then site i else if j = k then site (i+1) else link i j

def chainSide (k x : ℕ) : Bool :=
  let z := x/4
  let d := match x%4 with
    | 0 => z*k
    | 1 => z*k+1
    | 2 => z.unpair.1*k+z.unpair.2.unpair.2
    | _ => z.unpair.1*k+z.unpair.2
  decide (d%2 = 1)

def roleSites (l h : ℕ) : Finset ℕ := (range h).image (l+·)

def railIdx (l h : ℕ) (bl br : Bool) : Finset ℕ :=
  roleSites l (h-1) ∪ (if bl then {l-1} else ∅) ∪ (if br then {l+h-1} else ∅)

def guard (k : ℕ) (m : ℕ → ℕ) (l h : ℕ) (bl br : Bool) : Form :=
  let S := roleSites l h
  let J := railIdx l h bl br
  let roots := S.image pin ∪ S.biUnion (fun i ↦ (range (m i)).image (fun a ↦ leg i a k)) ∪
    (if bl then {site (l-1)} else ∅) ∪ (if br then {site (l+h)} else ∅)
  let verts := S.image site ∪ S.image pin ∪ S.biUnion (fun i ↦ (range (m i)).biUnion
    (fun a ↦ (range (k+1)).image (leg i a))) ∪ J.biUnion (fun i ↦ (range (k+1)).image (rail k i))
  let edges := S.image (fun i ↦ (site i,pin i)) ∪ S.biUnion (fun i ↦ (range (m i)).biUnion
    (fun a ↦ (range k).image (fun j ↦ (leg i a j,leg i a (j+1))))) ∪ J.biUnion
    (fun i ↦ (range k).image (fun j ↦ (rail k i j,rail k i (j+1))))
  ⟨verts, edges, roots, chainSide k⟩

abbrev chain (k : ℕ) (m : ℕ → ℕ) (l h : ℕ) := guard k m l h false false

def pathForm (j : ℕ) : Form := ⟨range (j+1), (range j).image (fun i ↦ (i,i+1)),
  {0,j}, fun x ↦ decide (x%2 = 1)⟩

def cuts (m : ℕ → ℕ) (l h : ℕ) : ℕ := h + ∑ i ∈ roleSites l h, m i

def wholeEdges (k : ℕ) (m : ℕ → ℕ) (l h : ℕ) := k*(cuts m l h-1)+h

end
end SC
