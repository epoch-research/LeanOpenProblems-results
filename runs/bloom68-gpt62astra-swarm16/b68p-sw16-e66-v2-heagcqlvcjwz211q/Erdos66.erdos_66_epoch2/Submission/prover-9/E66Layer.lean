import FormalConjecturesUtil

/-! # Local digit design interface

A layer is one digit of radix `p²`.  An ancient tag digit chooses a graph (untrimmed
support), and the random context chooses a colour to trim it. All entries in the
interface are ordinary pair counts, with incoming and outgoing carries. Local
estimates are independent of all higher and lower digits of the operands.
-/
namespace Erdos66.Layer
open Finset
noncomputable section

/-- A deterministic tagged system on a square radix. The colour includes any
end-point parities used to detect carries. -/
structure Family where
  p : ℕ
  t : ℕ
  K : ℕ
  hp : 2 ≤ p
  ht : 0 < t
  hK : 0 < K
  raw : Fin t → Finset ℕ
  raw_lt : ∀ r, ∀ z ∈ raw r, z < p^2
  mark : Fin t → ℕ → Fin K

namespace Family
instance (D : Family) : NeZero D.t := ⟨D.ht.ne'⟩
instance (D : Family) : NeZero D.K := ⟨D.hK.ne'⟩
instance (D : Family) : NeZero D.p := ⟨(show 0 < D.p by have := D.hp; omega).ne'⟩

/-- Decode the complete raw tag modulo the tag alphabet size. -/
def tag (D : Family) (n : ℕ) : Fin D.t := ⟨n % D.t, Nat.mod_lt _ D.ht⟩

/-- A context keeps only points of the indicated colour. -/
def cell (D : Family) (r : Fin D.t) (k : Fin D.K) : Finset ℕ :=
  (D.raw r).filter fun z ↦ D.mark r z = k

lemma mem_cell {D : Family} {r : Fin D.t} {k : Fin D.K} {z : ℕ} :
    z ∈ D.cell r k ↔ z ∈ D.raw r ∧ D.mark r z = k := by simp [cell]

lemma cell_lt (D : Family) (r : Fin D.t) (k : Fin D.K) (z : ℕ) (hz : z ∈ D.cell r k) :
    z < D.p ^ 2 := D.raw_lt r z (mem_cell.mp hz).1
end Family

/-- Definitional form of `Carry.kernel (p²) A B n i o`. -/
def count (p : ℕ) (A B : Finset ℕ) (n : ℕ) (i o : Fin 2) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, if a+b+(i:ℕ) = n+p^2*(o:ℕ) then 1 else 0

namespace Family

def rawCount (D : Family) (r s : Fin D.t) := count D.p (D.raw r) (D.raw s)

def trimCount (D : Family) (r s : Fin D.t) (k l : Fin D.K) :=
  count D.p (D.cell r k) (D.cell s l)

def trimRow (D : Family) (r s : Fin D.t) (k l : Fin D.K) (n : ℕ) (i : Fin 2) :=
  ∑ o, D.trimCount r s k l n i o

/-- Number of represented pairs that survive a non-singleton trimmed transition,
summed over all possible colour choices (not normalized by the palette size). -/
def marked (D : Family) (r s : Fin D.t) (n : ℕ) (i o : Fin 2) :=
  ∑ k : Fin D.K, ∑ l : Fin D.K, if 1 < D.trimRow r s k l n i then D.trimCount r s k l n i o else 0

/-- A local set of hypotheses used by the global mixed-radix estimates. -/
structure Good (D : Family) (err rare : ℝ) : Prop where
  card_raw : ∀ t, (D.raw t).card = D.p
  rowY : ∀ t b, ((D.raw t).filter fun z ↦ z / D.p = b).card ≤ 2
  raw_count : ∀ t t' n i o, D.rawCount t t' n i o ≤ 4
  trim_row : ∀ t t' k k' n i, D.trimRow t t' k k' n i ≤ 2
  one_out : ∀ t t' k k' n i o o', 0 < D.trimCount t t' k k' n i o →
    0 < D.trimCount t t' k k' n i o' → o = o'
  flat : ∀ h n i, n < D.p^2 →
    |(∑ a : Fin D.t, ∑ o, D.rawCount a (h-a) n i o : ℕ) - (D.t : ℝ)| ≤ err*D.t
  few_double : ∀ h n i, n < D.p^2 →
    ((∑ a : Fin D.t, ∑ o, D.marked a (h-a) n i o : ℕ) : ℝ) ≤ rare*D.t

end Family
end
end Erdos66.Layer
