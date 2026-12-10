import Submission.Core

/-! # The two-sided prefix factorization

All spins are of the form `id + u • shift` and hence commute.  We can
transport the last two words of spins to the weight functional, leaving
a bilinear pairing of a row depending only on `(s 3,s 2)` with a column
depending only on `(s 0,s 1)`. There is no conjugation in this pairing. -/

namespace E97.Pos
noncomputable section

def form (w v : Vect) : ℂ := w.1*v.1 + w.2.1*v.2.1 + w.2.2*v.2.2

def initialRow : Vect := (-1-Complex.I*(ht:ℂ)/2, 1+(ell:ℂ)+Complex.I*(ht:ℂ),
  -2*(ell:ℂ)-2*Complex.I*(ht:ℂ))

def rowShift (w : Vect) : Vect := (w.2.1, w.2.2,
  -((h0:ℂ)*w.1 + (h1:ℂ)*w.2.1 + (h2:ℂ)*w.2.2))

def move (row : Bool) (u : ℂ) (v : Vect) : Vect :=
  v + u • (if row then rowShift v else shift v)

def walk (row : Bool) (u : Fin 8 → ℂ) (v : Vect) (n : ℕ) : Vect :=
  Nat.rec v (fun i w => move row (u (Fin.ofNat 8 i)) w) n

def initial (row : Bool) : Vect := if row then initialRow else (1,0,0)
def first (row : Bool) : Fin 4 := if row then 3 else 0
def second (row : Bool) : Fin 4 := if row then 2 else 1

def pairVec (U : Fin 4 → Fin 8 → ℂ) (row : Bool) (i j : Fin 8) : Vect :=
  walk row (U (second row)) (walk row (U (first row)) (initial row) i.val) j.val

private lemma spin_spin (a b : ℂ) (v : Vect) : spin a (spin b v) = spin b (spin a v) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [spin, shift, smul_eq_mul] <;> ring

private lemma pref_spin (u : Fin 8 → ℂ) (v : Vect) (c : ℂ) (n : ℕ) :
    pref u (spin c v) n = spin c (pref u v n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change spin _ (pref u (spin c v) n) = spin c (spin _ (pref u v n))
    rw [ih, spin_spin]

private lemma form_spin (r v : Vect) (c : ℂ) : form r (spin c v) = form (move true c r) v := by
  simp [form, move, rowShift, spin, shift, smul_eq_mul]
  ring

private lemma form_pref (r v : Vect) (u : Fin 8 → ℂ) (n : ℕ) :
    form r (pref u v n) = form (walk true u r n) v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    change form r (spin _ (pref u v n)) = form (move true _ (walk true u r n)) v
    rw [← pref_spin, ih, form_spin]

lemma site_eq_form (U : Fin 4 → Fin 8 → ℂ) (s : State) :
    site U s = form (pairVec U true (s 3) (s 2)) (pairVec U false (s 0) (s 1)) := by
  change form initialRow (pref _ (pref _ _ _) _) = _
  rw [form_pref, form_pref]
  rfl

end
end E97.Pos
