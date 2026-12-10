import Submission.Common

/-!
# Four unit-distance neighbors at every site

`NeighborOrbit.star` records an edge of `Geom`, a reflection flag, and an orientation for
each of the four incidences at a base vertex. The same table works in all five slices:
`NeighborOrbit.orbit_length` transports the seed equation by a distance-preserving
rotation and optional reflection. The incidence and distinctness checks use only finite indices.
-/

namespace E97Witness
namespace NeighborOrbit

/-- Write a vertex as rotation slice and position within that slice. -/
def pack (k : Fin 5) (b : Fin 29) : Fin 145 :=
  ⟨k.val * 29 + b.val, by have := k.isLt; have := b.isLt; omega⟩

def row (i : Fin 145) : Fin 5 := ⟨i.val / 29, by have := i.isLt; omega⟩
def col (i : Fin 145) : Fin 29 := ⟨i.val % 29, Nat.mod_lt _ (by decide)⟩

theorem pack_parts (i : Fin 145) : pack (row i) (col i) = i := by
  apply Fin.ext
  change i.val / 29 * 29 + i.val % 29 = i.val
  omega

theorem row_pack (k : Fin 5) (b : Fin 29) : row (pack k b) = k := by
  apply Fin.ext
  change (k.val * 29 + b.val) / 29 = k.val
  have := b.isLt
  omega

theorem col_pack (k : Fin 5) (b : Fin 29) : col (pack k b) = b := by
  apply Fin.ext
  change (k.val * 29 + b.val) % 29 = b.val
  have := b.isLt
  omega

noncomputable def mulP (a p : Pt) : Pt := turn a.1 a.2 p
noncomputable def spin (z : Vec) (k : Fin 5) (p : Pt) : Pt := mulP (coeff z k.val) p

theorem site_pack (z : Vec) (k : Fin 5) (b : Fin 29) :
    site z (pack k b) = spin z k (base z b.val) := by
  change spin z (row (pack k b)) (base z (col (pack k b)).val) = _
  rw [row_pack, col_pack]

/-- The index involution induced by reflection within the unrotated slice. -/
def mirrored : Fin 29 → Fin 29 := ![
  5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10, 20, 21, 22, 23, 24, 25, 26, 27, 28,
  11, 12, 13, 14, 15, 16, 17, 18, 19]

def baseIndex (m : Bool) (b : Fin 29) : Fin 29 := if m then mirrored b else b
noncomputable def reflP (m : Bool) (p : Pt) : Pt := if m then flip p else p

theorem base_reflect (z : Vec) (m : Bool) (b : Fin 29) :
    base z (baseIndex m b).val = reflP m (base z b.val) := by
  cases m
  · rfl
  · fin_cases b <;> dsimp [baseIndex, mirrored, base, reflP, flip, Matrix.cons_val] <;> simp

theorem mulP_assoc (u v p : Pt) : mulP (mulP u v) p = mulP u (mulP v p) := by
  apply Prod.ext <;> dsimp [mulP, turn] <;> ring

theorem reflP_mulP (m : Bool) (a p : Pt) : reflP m (mulP a p) = mulP (reflP m a) (reflP m p) := by
  cases m
  · rfl
  · apply Prod.ext <;> dsimp [reflP, mulP, turn, flip] <;> ring

theorem d2_mulP (a p q : Pt) : d2 (mulP a p) (mulP a q) = (a.1^2 + a.2^2) * d2 p q := by
  dsimp [d2, mulP, turn]
  ring

theorem d2_reflP (m : Bool) (p q : Pt) : d2 (reflP m p) (reflP m q) = d2 p q := by
  cases m
  · rfl
  · dsimp [d2, reflP, flip]
    ring

theorem d2_symm (p q : Pt) : d2 p q = d2 q p := by dsimp [d2]; ring

/-- The explicit five coefficients are unit complex numbers. -/
theorem coeff_unit (z : Vec) (h : Geom z) (k : Fin 5) :
    (coeff z k.val).1 ^ 2 + (coeff z k.val).2 ^ 2 = 1 := by
  have hc := h.hc
  have hs := h.hs
  fin_cases k <;> dsimp [coeff] <;> grobner

theorem d2_spin (z : Vec) (h : Geom z) (k : Fin 5) (p q : Pt) :
    d2 (spin z k p) (spin z k q) = d2 p q := by
  rw [spin, spin, d2_mulP, coeff_unit z h, one_mul]

/-- A reflected copy of a forward step is a backward step modulo five. -/
def oneStep (m : Bool) : Fin 5 := if m then -1 else 1

theorem coeff_step (z : Vec) (h : Geom z) (k : Fin 5) (m : Bool) :
    coeff z (k + oneStep m).val = mulP (coeff z k.val) (reflP m (coeff z 1)) := by
  have hc := h.hc
  have hs := h.hs
  cases m <;> fin_cases k <;> apply Prod.ext <;>
    dsimp [oneStep, coeff, reflP, flip, mulP, turn, Fin.add_def, Fin.neg_def] <;> grobner

theorem spin_step (z : Vec) (h : Geom z) (k : Fin 5) (m : Bool) (p : Pt) :
    spin z (k + oneStep m) (reflP m p) = spin z k (reflP m (mulP (coeff z 1) p)) := by
  unfold spin
  rw [coeff_step z h, mulP_assoc, reflP_mulP]

/-- The two base indices of each of the 29 `Geom` edge equations, in field order. -/
def left : Fin 29 → Fin 29 := ![
  4, 5, 1, 6, 3, 5, 3, 7, 4, 0, 2, 1, 2, 1, 3, 0, 4, 2, 3, 4,
  11, 12, 13, 14, 15, 16, 17, 18, 19]
def right : Fin 29 → Fin 29 := ![
  10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 19, 19,
  10, 11, 12, 13, 14, 15, 16, 17, 18]

/-- The last nine seed edges go one rotation slice forward (backward if mirrored). -/
def offset (e : Fin 29) (m : Bool) : Fin 5 := if e.val < 20 then 0 else oneStep m
noncomputable def edgeTurn (z : Vec) (e : Fin 29) (p : Pt) : Pt :=
  if e.val < 20 then p else mulP (coeff z 1) p

theorem seed_length (z : Vec) (h : Geom z) (e : Fin 29) :
    d2 (base z (left e).val) (edgeTurn z e (base z (right e).val)) = 1 := by
  fin_cases e
  exacts [h.e0, h.e1, h.e2, h.e3, h.e4, h.e5, h.e6, h.e7, h.e8, h.e9,
    h.e10, h.e11, h.e12, h.e13, h.e14, h.e15, h.e16, h.e17, h.e18, h.e19,
    h.e20, h.e21, h.e22, h.e23, h.e24, h.e25, h.e26, h.e27, h.e28]

theorem spin_offset (z : Vec) (h : Geom z) (e : Fin 29) (k : Fin 5) (m : Bool) (p : Pt) :
    spin z (k + offset e m) (reflP m p) = spin z k (reflP m (edgeTurn z e p)) := by
  by_cases he : e.val < 20
  · simp [offset, edgeTurn, he]
  · simpa [offset, edgeTurn, he] using spin_step z h k m p

/-- Every reflected/rotated copy has the seed's unit length. -/
theorem orbit_length (z : Vec) (h : Geom z) (e : Fin 29) (m : Bool) (k : Fin 5) :
    d2 (site z (pack k (baseIndex m (left e))))
      (site z (pack (k + offset e m) (baseIndex m (right e)))) = 1 := by
  rw [site_pack, site_pack, base_reflect, base_reflect, spin_offset z h,
      d2_spin z h, d2_reflP, seed_length z h]

/-- A seed edge can be used normally or mirrored, and in either direction. -/
structure Arc where
  edge : Fin 29
  mirrored : Bool
  reversed : Bool

def Arc.src (a : Arc) : Fin 29 :=
  baseIndex a.mirrored (if a.reversed then right a.edge else left a.edge)

def Arc.dst (a : Arc) : Fin 29 :=
  baseIndex a.mirrored (if a.reversed then left a.edge else right a.edge)

def Arc.otherRow (a : Arc) (k : Fin 5) : Fin 5 :=
  if a.reversed then k - offset a.edge a.mirrored else k + offset a.edge a.mirrored

theorem arc_length (z : Vec) (h : Geom z) (a : Arc) (k : Fin 5) :
    d2 (site z (pack k a.src)) (site z (pack (a.otherRow k) a.dst)) = 1 := by
  obtain ⟨e, m, rev⟩ := a
  cases rev
  · exact orbit_length z h e m k
  · change d2 (site z (pack k (baseIndex m (right e))))
        (site z (pack (k - offset e m) (baseIndex m (left e)))) = 1
    rw [d2_symm]
    simpa only [sub_add_cancel] using orbit_length z h e m (k - offset e m)

private def fwd (e : Fin 29) : Arc := ⟨e, false, false⟩
private def mfwd (e : Fin 29) : Arc := ⟨e, true, false⟩
private def back (e : Fin 29) : Arc := ⟨e, false, true⟩
private def mback (e : Fin 29) : Arc := ⟨e, true, true⟩

/-- Four incidences per base index. `m` indicates a mirror, `back` a reversed edge. -/
def star : Fin 29 → Fin 4 → Arc := ![
  ![mfwd 1, mfwd 5, fwd 9, fwd 15],
  ![fwd 2, mfwd 3, fwd 11, fwd 13],
  ![mfwd 7, fwd 10, fwd 12, fwd 17],
  ![fwd 4, fwd 6, fwd 14, fwd 18],
  ![fwd 0, fwd 8, fwd 16, fwd 19],
  ![fwd 1, fwd 5, mfwd 9, mfwd 15],
  ![mfwd 2, fwd 3, mfwd 11, mfwd 13],
  ![fwd 7, mfwd 10, mfwd 12, mfwd 17],
  ![mfwd 4, mfwd 6, mfwd 14, mfwd 18],
  ![mfwd 0, mfwd 8, mfwd 16, mfwd 19],
  ![back 0, mback 0, back 20, mback 20],
  ![back 1, back 2, fwd 20, back 21],
  ![back 3, back 4, fwd 21, back 22],
  ![back 5, back 6, fwd 22, back 23],
  ![back 7, back 8, fwd 23, back 24],
  ![back 9, back 10, fwd 24, back 25],
  ![back 11, back 12, fwd 25, back 26],
  ![back 13, back 14, fwd 26, back 27],
  ![back 15, back 16, fwd 27, back 28],
  ![back 17, back 18, back 19, fwd 28],
  ![mback 1, mback 2, mfwd 20, mback 21],
  ![mback 3, mback 4, mfwd 21, mback 22],
  ![mback 5, mback 6, mfwd 22, mback 23],
  ![mback 7, mback 8, mfwd 23, mback 24],
  ![mback 9, mback 10, mfwd 24, mback 25],
  ![mback 11, mback 12, mfwd 25, mback 26],
  ![mback 13, mback 14, mfwd 26, mback 27],
  ![mback 15, mback 16, mfwd 27, mback 28],
  ![mback 17, mback 18, mback 19, mfwd 28]]

theorem star_src : ∀ (b : Fin 29) (t : Fin 4), (star b t).src = b := by decide

/-- In fact even the base indices of the four neighbors are distinct. -/
theorem star_dst_inj : ∀ (b : Fin 29) (t u : Fin 4), (star b t).dst = (star b u).dst → t = u := by
  decide

end NeighborOrbit

open NeighborOrbit

/-- The four labeled neighbors of a vertex in the five-slice configuration. -/
def nbr (i : Fin 145) (t : Fin 4) : Fin 145 :=
  let a := star (col i) t
  pack (a.otherRow (row i)) a.dst

theorem nbr_injective (i : Fin 145) : Function.Injective (nbr i) := by
  intro t u heq
  apply star_dst_inj (col i) t u
  simpa only [nbr, col_pack] using congrArg col heq

theorem nbr_dist (z : Vec) (h : Geom z) (i : Fin 145) (t : Fin 4) :
    d2 (site z i) (site z (nbr i t)) = 1 := by
  simpa only [nbr, star_src, pack_parts] using arc_length z h (star (col i) t) (row i)

end E97Witness
