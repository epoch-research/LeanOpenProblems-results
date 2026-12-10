import Submission.Indexed

namespace Erdos571.Rooted
namespace OG
open Lift
variable {V E : Type}
abbrev FE (V E : Type) (k : ℕ) := V ⊕ (E × Fin k)
def rawL (T : OG V E) (k : ℕ) : FE V E k → UV V E k
  | .inl v => ua (T.side v)
  | .inr (e,i) => spot T.l T.r k e i.castSucc

def rawR (T : OG V E) (k : ℕ) : FE V E k → UV V E k
  | .inl v => ux v
  | .inr (e,i) => spot T.l T.r k e i.succ

def fside (T : OG V E) (k : ℕ) : UV V E k → Bool
  | .inl b => !(b && decide (k % 2 = 1))
  | .inr (.inl v) => T.side v && decide (k % 2 = 1)
  | .inr (.inr (_,i)) => decide ((i.val+1) % 2 = 1)

def fL (T : OG V E) (k : ℕ) (i : FE V E k) :=
  if T.fside k (T.rawL k i) then T.rawR k i else T.rawL k i

def fR (T : OG V E) (k : ℕ) (i : FE V E k) :=
  if T.fside k (T.rawL k i) then T.rawL k i else T.rawR k i

end OG
end Erdos571.Rooted
