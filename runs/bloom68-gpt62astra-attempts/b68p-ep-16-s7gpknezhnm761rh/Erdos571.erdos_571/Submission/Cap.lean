import Submission.Base

/-! A path of length `k+1` replaces each edge. Hubs are indexed by the old color. -/
namespace E571

def Pat.start (P : Pat) (e : P.E) : P.V := if P.col (P.l e) then P.r e else P.l e
def Pat.stop (P : Pat) (e : P.E) : P.V := if P.col (P.l e) then P.l e else P.r e

abbrev Pat.CapV (P : Pat) (k : ℕ) := Bool ⊕ (P.V ⊕ (P.E × Fin k))

def Pat.node (P : Pat) (k : ℕ) (e : P.E) (i : Fin (k+2)) : P.CapV k :=
  if i = 0 then .inr (.inl (P.start e)) else
    if h : i.val-1 < k then .inr (.inr (e, ⟨i.val-1,h⟩)) else .inr (.inl (P.stop e))

def oldCol (k : ℕ) (b : Bool) : Bool := (decide (k % 2 = 0)) && b

def Pat.cap (P : Pat) (k : ℕ) : Pat where
  V := P.CapV k
  E := (P.E × Fin (k+1)) ⊕ P.V
  l := Sum.elim (fun (e,i) => P.node k e i.castSucc) (fun v => .inl (P.col v))
  r := Sum.elim (fun (e,i) => P.node k e i.succ) (fun v => .inr (.inl v))
  col := Sum.elim (fun b => !(oldCol k b)) (Sum.elim (fun v => oldCol k (P.col v))
    (fun p => decide (p.2.val % 2 = 0)))

end E571
