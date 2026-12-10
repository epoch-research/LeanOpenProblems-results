import Submission.Research.FanoMetric

/-! # Coordinate charts for almost complete linear incidence systems -/

open Finset Fintype Function
namespace Erdos713.FanoChart

universe u v
variable {P : Type u} {L : Type v}

/-- Finite incidence structure without rectangles, supplied with distinct port
numbers for the lines through a point and the points on a line. -/
structure Geometry (P : Type u) (L : Type v) (q : ℕ) where
  I : P → L → Prop
  linear' {x y : P} {a b : L} : I x a → I x b → I y a → I y b → x = y ∨ a = b
  pport (x : P) : {a : L // I x a} ↪ Fin q
  lport (a : L) : {x : P // I x a} ↪ Fin q

variable {q : ℕ} (G : Geometry P L q)

def Geometry.flip : Geometry L P q where
  I l p := G.I p l
  linear' h1 h2 h3 h4 := (G.linear' h1 h3 h2 h4).symm
  pport := G.lport
  lport := G.pport

/-- A horizon and three distinct directions. -/
structure Chart (G : Geometry P L q) where
  h : L
  x : Fin 3 ↪ P
  incident (i : Fin 3) : G.I (x i) h

namespace Chart
variable {G} (C : Chart G)

/-- Point usable as a cell, with a row, column and symbol field. -/
def valid (p : P) : Prop := ¬G.I p C.h ∧ ∀ i, ∃ l, G.I p l ∧ G.I (C.x i) l

noncomputable def ray (p : {p : P // C.valid p}) (i : Fin 3) : L := (p.property.2 i).choose

lemma on_ray (p : {p : P // C.valid p}) (i) : G.I p.val (C.ray p i) :=
  (p.property.2 i).choose_spec.1

lemma dir_ray (p : {p : P // C.valid p}) (i) : G.I (C.x i) (C.ray p i) :=
  (p.property.2 i).choose_spec.2

lemma point_ne_dir (p : {p : P // C.valid p}) (i) : p.val ≠ C.x i := by
  intro e; exact p.property.1 (e ▸ C.incident i)

lemma ray_ne_h (p : {p : P // C.valid p}) (i) : C.ray p i ≠ C.h := by
  intro e; exact p.property.1 (e ▸ C.on_ray p i)

lemma ray_inj (p : {p : P // C.valid p}) : Injective (C.ray p) := by
  intro i j he
  have h := G.linear' (C.dir_ray p i) (C.incident i) (he ▸ C.dir_ray p j : G.I (C.x j) (C.ray p i)) (C.incident j)
  exact C.x.injective (h.resolve_right (C.ray_ne_h p i))

noncomputable def lab (p : {p : P // C.valid p}) (i : Fin 3) : Fin q :=
  G.pport (C.x i) ⟨C.ray p i, C.dir_ray p i⟩

lemma ray_eq_of_lab_eq {p r : {p : P // C.valid p}} {i}
    (he : C.lab p i = C.lab r i) : C.ray p i = C.ray r i :=
  congrArg Subtype.val ((G.pport _).injective he)

lemma two_lab_inj (i j : Fin 3) (hij : i ≠ j) :
    Injective (fun p : {p : P // C.valid p} ↦ (C.lab p i, C.lab p j)) := by
  intro p r he
  have h1 := C.ray_eq_of_lab_eq (Prod.mk.inj he).1
  have h2 := C.ray_eq_of_lab_eq (Prod.mk.inj he).2
  apply Subtype.ext
  exact (G.linear' (C.on_ray p i) (C.on_ray p j) (h1 ▸ C.on_ray r i) (h2 ▸ C.on_ray r j)).resolve_right
    ((C.ray_inj p).ne hij)

end Chart
end Erdos713.FanoChart
