import Submission.E713.UAvg

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Words are in order of application (first letter on the right). Encoding a
moving tuple by directed edge labels is a total bijection since every table
row is a permutation. On its covered part, commutation identifies the decoded
walk with the sequence of genuine permutation images of the start. -/
noncomputable section
open scoped Classical
namespace Erdos713Partial.Prism.PRV
abbrev Word (k : ℕ) (X : Type) := Fin k → X
abbrev Rail (X : Type) := Ix → X
variable {X : Type} (t : Table X)

def path : {k : ℕ} → Word k X → Fin (k+1) → Equiv.Perm X
  | 0, _ => fun _ ↦ 1
  | _k+1,w => Fin.cons 1 (fun j ↦ path (Fin.tail w) j * t.tr (w 0))

lemma path_zero {k} (w : Word k X) : path t w 0 = 1 := by cases k <;> rfl

lemma path_step {k} (w : Word k X) (j : Fin k) :
    path t w j.succ = t.tr (w j) * path t w j.castSucc := by
  induction k with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun l ↦ ?_) j
    · change path t (Fin.tail w) 0 * t.tr (w 0) = t.tr (w 0) * 1
      rw [path_zero, one_mul, mul_one]
    · change path t (Fin.tail w) l.succ * _ = _ * (path t (Fin.tail w) l.castSucc * _)
      rw [ih, mul_assoc]; rfl

def product {k} (w : Word k X) := path t w (Fin.last k)

lemma product_cons {k} (w : Word k X) (x : X) :
    product t (Fin.cons x w) = product t w * t.tr x := by
  change path t (Fin.tail (Fin.cons (α := fun _ : Fin (k+1) ↦ X) x w)) (Fin.last k) * t.tr x = _
  rw [Fin.tail_cons]; rfl

def encode {k} (m : Fin (k+1) → X) : Word k X × X :=
  (fun j ↦ t.tr (m j.castSucc) (m j.succ),m 0)

lemma encode_inj {k} : Function.Injective (encode t (k := k)) := by
  intro m m' he; funext j
  induction j using Fin.induction with
  | zero => exact congrArg Prod.snd he
  | succ j ih =>
    have hh := congrFun (congrArg Prod.fst he) j
    change t.tr (m j.castSucc) (m j.succ) = t.tr (m' j.castSucc) (m' j.succ) at hh
    rw [ih] at hh; exact (t.tr _).injective hh

def coding [Fintype X] (k : ℕ) : (Fin (k+1) → X) ≃ Word k X × X :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨encode_inj t, by
    simp [Word,pow_succ]⟩)

/-- Read a mover back from the label of its incident covered pair. -/
lemma read_label {x y : X} (d : t.dom x y) : t.tr (t.tr x y) x = y :=
  (t.comm (t.commD (t.invD d))).trans (t.inv x y)

lemma path_encode {k} (m : Fin (k+1) → X) (hd : ∀ j : Fin k, t.dom (m j.castSucc) (m j.succ))
    (j : Fin (k+1)) : path t (encode t m).1 j (m 0) = m j := by
  induction j using Fin.induction with
  | zero => rw [path_zero]; rfl
  | succ l ih => rw [path_step,Equiv.Perm.mul_apply,ih]; exact read_label t (hd l)

lemma cast_next (j : Fin 63) : (j.castSucc : Ix) + 1 = j.succ := by
  apply Fin.ext
  simp only [Fin.val_add,Fin.val_one,Fin.val_castSucc,Fin.val_succ]
  exact Nat.mod_eq_of_lt (by omega)

lemma next_last : (63 : Ix) + 1 = 0 := by decide
lemma next_ne (j : Ix) : j+1 ≠ j := by
  intro he; have hh : j+1 = j+0 := he.trans (add_zero j).symm
  exact (by decide : (1 : Ix) ≠ 0) (add_left_cancel hh)

lemma exclusive {j k : Ix} (h : j ≠ k) :
    (j ≠ k ∧ j ≠ k+1) ∨ (j+1 ≠ k ∧ j+1 ≠ k+1) := by
  by_cases he : j = k+1
  · subst j; right; refine ⟨?_,next_ne _⟩; intro eq
    have hh : k+(1+1) = k+0 := by rw [← add_assoc, eq, add_zero]
    exact (by decide : (1:Ix)+1 ≠ 0) (add_left_cancel hh)
  · exact Or.inl ⟨h,he⟩

def moves (w : Word 63 X) (a : X) : Rail X := fun j ↦ path t w j a

def label (m : Rail X) (j : Ix) := t.tr (m j) (m (j+1))

def point (m : Rail X) : Ix ⊕ Ix → X := Sum.elim m (label t m)

lemma moves_encode (m : Rail X) (hd : ∀ j, t.dom (m j) (m (j+1))) :
    moves t (encode t m).1 (encode t m).2 = m := by
  funext j; exact path_encode t m (fun l ↦ cast_next l ▸ hd l.castSucc) j

lemma label_encode (m : Rail X) (j : Fin 63) :
    label t m j.castSucc = (encode t m).1 j := by simp [label,encode]

lemma close_apply (w : Word 63 X) (a : X)
    (hd : t.dom (moves t w a 63) (moves t w a (63+1))) :
    t.tr (label t (moves t w a) 63) a = product t w a := by
  let m := moves t w a
  have hz : m (63+1) = a := by dsimp only [m,moves]; rw [next_last,path_zero]; rfl
  change t.tr (t.tr (m 63) (m (63+1))) a = m 63
  rw [← hz, t.comm hd]; exact read_label t (t.commD hd)

end Erdos713Partial.Prism.PRV
