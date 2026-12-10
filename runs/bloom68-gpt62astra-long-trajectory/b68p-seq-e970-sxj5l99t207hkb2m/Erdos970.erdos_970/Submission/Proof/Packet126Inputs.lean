import Submission.Proof.Packet126Rule

/-! # Concrete slot populations and glue for a gridded physical input -/
namespace Erdos970.Research.Packet126
open Finset
noncomputable section

/-- Use all integers in each `[base i, base i + len i)`; equal dyads need
not be repartitioned or assigned different numerical alphabets. -/
def Slots.intervals {r : ℕ} (base len : Fin r → ℕ) (pos : ∀ i, 0 < len i) : Slots r where
  len := len
  pos := pos
  name i := ⟨fun x => base i + x.val, fun _ _ e => Fin.ext (Nat.add_left_cancel e)⟩

/-- Alternatively use arbitrary finite name sets (e.g. primes only).
The induced law is uniform on each *actual numerical set*. -/
def Slots.ofFinsets {r : ℕ} (box : Fin r → Finset ℕ) (ne : ∀ i, (box i).Nonempty) : Slots r where
  len i := (box i).card
  pos i := (ne i).card_pos
  name i := ((box i).equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)

theorem mode_unit_of_height {q : ℕ} (h : ℤ) (hh : h ≠ 0) (height : h.natAbs < q) : (h : ZMod q) ≠ 0 := by
  intro e
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hh) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
  omega

theorem Record.row_coprime {r k G V : ℕ} (R : Record r k G V) (sep : R ∈ catalogue r k G V)
    (t : Pick r k) (hp : ∀ i, (R.names (i,t i)).Prime) : CoprimeRow (R.row t) := by
  classical
  have hinj : Function.Injective R.names := (mem_filter.mp sep).2
  intro i l ne
  apply (Nat.coprime_primes (hp i) (hp l)).mpr
  exact fun e => ne (congrArg Prod.fst (hinj e))

theorem honest_entries_digits {r V : ℕ} (A : Slots r) (bound : ∀ i x, A.name i x < V)
    (hV : 0 < V) (w : (s : ℕ) → ZMod s) (x : A.Seed) (i : Fin r) (pos : A.name i (x i) ≠ 0) :
    ((A.entries bound (residueDigits hV w) x i).2.val : ZMod (A.name i (x i))) = w (A.name i (x i)) :=
  residueDigits_spec hV w pos (bound i (x i))

end
end Erdos970.Research.Packet126
