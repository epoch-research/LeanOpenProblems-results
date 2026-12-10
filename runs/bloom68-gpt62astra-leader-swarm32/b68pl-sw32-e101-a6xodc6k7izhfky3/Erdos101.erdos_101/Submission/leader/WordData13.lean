import Submission.LiftData12

/-! A finite family of true directed incidence stencils. All measures of
congestion below count distinct roots using the specified host at least once.
No extension-field, chart or rank assumptions are needed on the source side. -/
namespace Erdos101.GainWords13
open scoped Classical

structure Word (J ρ:Type*) where
  host : J→ρ
  src : J→Fin 4
  dst : J→Fin 4
  tag : J→Fin 4
  sd : ∀j,src j≠dst j
  st : ∀j,src j≠tag j
  dt : ∀j,dst j≠tag j

namespace Word
variable {J κ ρ F:Type*}

abbrev vertex (w:Word J ρ) (slot:ρ→Fin 4→κ) (role:J→Fin 4) (i:J) := slot (w.host i) (role i)

def ratio [Field F] (w:Word J ρ) (slot:ρ→Fin 4→κ) (X:κ→F) (i:J) :=
  (X (w.vertex slot w.src i)-X (w.vertex slot w.tag i)) /
  (X (w.vertex slot w.dst i)-X (w.vertex slot w.tag i))

end Word

structure Motifs {E L:Type*} [Field E] [CharZero E] {p:L→Fin 3→E}
    {κ ρ:ℕ→Type*} [∀n,Fintype (κ n)] [∀n,Fintype (ρ n)] (D:LiftData12 p κ ρ)
    (J:Type*) [Fintype J] (Z:ℕ→Type*) [∀n,Fintype (Z n)] where
  next : Equiv.Perm J
  m : ℕ
  c : ℝ
  positive : 0<c
  path : ∀ n,Z n→Word J (ρ n)
  density : ∀ n,c*(Fintype.card (κ n):ℝ)^2 ≤ Fintype.card (Z n)
  congestion : ∀ n e,(Finset.univ.filter fun z:Z n=>∃i,(path n z).host i=e).card ≤ m
  closed : ∀ n z i,let w:=path n z; w.vertex (D.slot n) w.dst i=w.vertex (D.slot n) w.src (next i)
  sep : ∀ n z i,let w:=path n z; p (D.name n (w.vertex (D.slot n) w.dst i)) 0 ≠
    p (D.name n (w.vertex (D.slot n) w.tag i)) 0
  trans : ∀ n z, Transcendental ℚ (∏i,(path n z).ratio (D.slot n) (fun x=>p (D.name n x) 0) i)

end Erdos101.GainWords13
