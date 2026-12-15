import Submission.Ostmann97.Arithmetic97

namespace Ostmann97

def forbidden (n : ℕ) : Bool := decide (n % 3 = 0) || (decide (97 ≤ n) && !(primeFlag n))

def idA (i : ℕ) : ℕ := i
def idB (b : ℕ) : ℕ := 750 + b
def idAH (r : ℕ) : ℕ := 2250 + r
def idBH (r : ℕ) : ℕ := 2347 + r
def idS (p b : ℕ) : ℕ := 2444 + p * 1500 + b

open Sat

def pairs (p : ℕ) : List ℕ := candidatesB.filter (fun b => decide (b ≤ p))

def selections (p : ℕ) : List (List Literal) :=
  (pairs p).flatMap (fun b =>
    [[Literal.neg (idS p b), Literal.pos (idA ((p-b)/2))],
     [Literal.neg (idS p b), Literal.pos (idB b)]]) ++
  [(pairs p).map (fun b => Literal.pos (idS p b))]

def finiteCNF : List (List Literal) :=
  [[Literal.pos (idA 0)]] ++
  [(List.range 97).map (fun r => Literal.pos (idAH r))] ++
  (List.range 750).map (fun i => [Literal.neg (idAH ((2*i)%97)), Literal.neg (idA i)]) ++
  [(List.range 97).map (fun r => Literal.pos (idBH r))] ++
  candidatesB.map (fun b => [Literal.neg (idBH (b%97)), Literal.neg (idB b)]) ++
  (List.range 750).flatMap (fun i =>
    (candidatesB.filter (fun b => forbidden (2*i+b))).map
      (fun b => [Literal.neg (idA i), Literal.neg (idB b)])) ++
  targets.flatMap selections

end Ostmann97
