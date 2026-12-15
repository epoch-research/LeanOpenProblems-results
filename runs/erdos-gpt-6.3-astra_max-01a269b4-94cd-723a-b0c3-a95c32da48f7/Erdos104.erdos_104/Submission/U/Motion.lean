import Submission.U.Gather
import Submission.U.Space
import Submission.U.Film
import Submission.U.Observe
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots}

abbrev fade (a : Frame) (p : Pt) := min 1 (max 0 (2 - 2*‖p‖ / radius a))

abbrev innerBall (a : Frame) := radius a/4

structure Motion (x : Source h z) (k : ℝ) where
  Q : N.Film z Node
  eval : ∀ u p, Q.ev u p = fade a p * ev u p.1
  spec : ∀ l : Line z, central l → Spec a.s x.T k l.role l.m l.b (Q.val l)
  law : ∀ t : Trio z, (∀ j, central (t.lines j)) →
    L.rel (fun j => (t.lines j).m) (fun j => ev (Q.val (t.lines j)) t.pt.1) = 0

abbrev through (m : ι) (A : Params ι) (w : Vec ι) (b : ℝ) (u : Code) :=
  ∀ X, ev u X = affine m A w b (X,w m*X+b)

abbrev Inner (h : Lab Y ι) (Q : N.Film z Node) (A : Params ι) (r : ℝ) :=
  ∀ x b u, N.Spot h Q (x,b,u) → |b| < r → through h.m A x b u

end Erdos104.U
