import Submission.Tower

/-!
# Countable tests and coarse dimension of tuples

Points are taken along a nonprincipal ultrafilter. The test language includes
thresholds on the sizes of the one-coordinate sections of previous tests.
This lets us compute dimensions by a chain rule, without any assumption that
finite intersections have uniform degrees.
-/

namespace EP713
open Filter Finset
open scoped Classical
noncomputable section

abbrev uf : Filter ℕ := (hyperfilter ℕ).toFilter

/-- Tests on a tuple of n points. We use both directions of reindexing. -/
inductive Test : ℕ → Type
  | top (n : ℕ) : Test n
  | neg {n : ℕ} (R : Test n) : Test n
  | meet {n : ℕ} (R S : Test n) : Test n
  | pull {n m : ℕ} (f : Fin m → Fin n) (R : Test m) : Test n
  | push {n m : ℕ} (f : Fin m → Fin n) (R : Test n) : Test m
  | threshold {n : ℕ} (r : ℚ) (R : Test (n+1)) : Test n
  | eq : Test 2
  | inc : Test 2
  | predicted (k : ℕ) : Test 7
  deriving Countable

def pts {V : Type} {n : ℕ} (a : Fin n → V) := univ.image a

def vect {V : Type} {n : ℕ} (x : V) (a : Fin n → V) : Fin (n+1) → V :=
  Fin.cons (α := fun _ => V) x a

@[simp] lemma vect_zero {V : Type} {n : ℕ} (x : V) (a : Fin n → V) : vect x a 0 = x := rfl
@[simp] lemma vect_succ {V : Type} {n : ℕ} (x : V) (a : Fin n → V) (i : Fin n) :
    vect x a i.succ = a i := rfl

@[simp] lemma mem_pts {V : Type} {n : ℕ} {x : V} {a : Fin n → V} : x ∈ pts a ↔ ∃ i, a i = x := by
  simp only [pts, mem_image, mem_univ, true_and]

@[simp] lemma pts_vect {V : Type} {n : ℕ} (x : V) (a : Fin n → V) :
    pts (vect x a) = insert x (pts a) := by
  ext y
  simp only [mem_insert, mem_pts, Fin.exists_fin_succ, vect_zero, vect_succ, eq_comm (a:=y)]

def listing {V : Type} (A : Finset V) : Fin A.card → V :=
  fun i => (A.equivFin.symm i).val

@[simp] lemma pts_listing {V : Type} (A : Finset V) : pts (listing A) = A := by
  ext x
  rw [mem_pts]
  constructor
  · rintro ⟨i,rfl⟩; exact (A.equivFin.symm i).property
  · intro hx; refine ⟨A.equivFin ⟨x,hx⟩,?_⟩; simp [listing]

def slice {V : Type} [Fintype V] {n : ℕ} (R : Finset (Fin (n+1) → V)) (a : Fin n → V) : Finset V :=
  univ.filter fun x => vect x a ∈ R

/-- Coordinates for the four entries of a bank. -/
def occIndex : Occ ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)

def seven {V : Type} (w L M : V) (u : Occ → V) : Fin 7 → V :=
  vect w (vect L (vect M (u ∘ occIndex.symm)))

namespace Tower
variable (T : Tower)

abbrev Base (i : ℕ) := Fin (T.q i ^ 2)

instance baseNonempty (i : ℕ) : Nonempty (T.Base i) := by
  have : 0 < T.q i := lt_of_lt_of_le (by decide) (T.hq i)
  exact Fin.pos_iff_nonempty.mp (by positivity)

lemma q_gt (i : ℕ) : 1 < (T.q i:ℝ) := by exact_mod_cast T.hq i
lemma q_pos (i : ℕ) : 0 < (T.q i:ℝ) := lt_trans zero_lt_one (T.q_gt i)

def ultrarel : Setoid (∀ i, T.Base i) where
  r a b := ∀ᶠ i in uf, a i = b i
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl, fun h => h.mono (fun _ e => e.symm),
    fun h g => (h.and g).mono fun _ e => e.1.trans e.2⟩

def Point := Quotient T.ultrarel

def lift (a : ∀ i, T.Base i) : T.Point := Quotient.mk _ a

def atSite (a : T.Point) (i : ℕ) : T.Base i := (Quotient.out (s:=T.ultrarel) a) i

lemma atSite_lift (a : ∀ i, T.Base i) : ∀ᶠ i in uf, T.atSite (T.lift a) i = a i :=
  Quotient.exact (s:=T.ultrarel) (Quotient.out_eq (T.lift a))

lemma eq_iff (x y : T.Point) : x = y ↔ (∀ᶠ i in uf, T.atSite x i = T.atSite y i) := by
  refine ⟨fun h => by rw [h]; exact Eventually.of_forall fun _ => rfl, fun h => ?_⟩
  have h' := Quotient.sound (s:=T.ultrarel) (a:=T.atSite x) (b:=T.atSite y) h
  exact (Quotient.out_eq x).symm.trans (h'.trans (Quotient.out_eq y))

def graph : SimpleGraph T.Point where
  Adj x y := ∀ᶠ i in uf, (T.G i).Adj (T.atSite x i) (T.atSite y i)
  symm := ⟨fun _ _ h => h.mono (fun _ h => h.symm)⟩
  loopless := ⟨fun _ h => h.exists.elim fun _ h => h.ne rfl⟩

variable {n m : ℕ}

def tuple (a : Fin n → T.Point) (i : ℕ) : Fin n → T.Base i := fun j => T.atSite (a j) i

lemma tuple_lift (a : ∀ i, Fin n → T.Base i) :
    ∀ᶠ i in uf, T.tuple (fun j => T.lift (fun i => a i j)) i = a i := by
  simp only [funext_iff, tuple, Filter.eventually_all]
  exact fun j => T.atSite_lift _

@[simp] lemma tuple_vect (a : Fin n → T.Point) (x : T.Point) (i : ℕ) :
    T.tuple (vect x a) i = vect (T.atSite x i) (T.tuple a i) := by
  ext j : 1
  cases j using Fin.cases <;> rfl

def eval (i : ℕ) : {n : ℕ} → Test n → Finset (Fin n → T.Base i)
  | _, .top _ => univ
  | _, .neg R => (eval i R)ᶜ
  | _, .meet R S => eval i R ∩ eval i S
  | _, .pull f R => univ.filter fun x => x ∘ f ∈ eval i R
  | _, .push f R => (eval i R).image fun x => x ∘ f
  | _, .threshold r R => univ.filter fun a => (T.q i : ℝ)^(r:ℝ) ≤ (slice (eval i R) a).card
  | _, .eq => univ.filter fun a => a 0 = a 1
  | _, .inc => univ.filter fun a => (T.G i).Adj (a 0) (a 1)
  | _, .predicted k => univ.filter fun a => ∃ w L M u, a = seven w L M u ∧ w ∈ T.pred i k L M u

def Sat (R : Test n) (a : Fin n → T.Point) : Prop := ∀ᶠ i in uf, T.tuple a i ∈ T.eval i R

def Twin (a b : Fin n → T.Point) : Prop := ∀ R, T.Sat R a ↔ T.Sat R b

def sizeAtMost {W : ℕ → Type} (S : ∀ i, Finset (W i)) (r : ℝ) : Prop :=
  ∀ᶠ i in uf, ((S i).card : ℝ) ≤ (T.q i : ℝ)^r

def near (a : Fin n → T.Point) (R : Test (n+1)) (i : ℕ) : Finset (T.Base i) :=
  slice (T.eval i R) (T.tuple a i)

@[simp] theorem sat_vect (a : Fin n → T.Point) (R : Test (n+1)) (x : T.Point) :
    T.Sat R (vect x a) ↔ ∀ᶠ i in uf, T.atSite x i ∈ T.near a R i := by
  simp only [Sat, tuple_vect, near, slice, mem_filter, mem_univ, true_and]

/-- Upper bounds for the logarithmic size of a type and of a one-point
extension of a type. -/
def bd (a : Fin n → T.Point) (r : ℝ) : Prop :=
  ∃ R, T.Sat R a ∧ T.sizeAtMost (fun i => T.eval i R) r

def sb (x : T.Point) (a : Fin n → T.Point) (r : ℝ) : Prop :=
  ∃ R, T.Sat R (vect x a) ∧ T.sizeAtMost (T.near a R) r

def dim (a : Fin n → T.Point) := sInf {r | T.bd a r}
def sd (x : T.Point) (a : Fin n → T.Point) := sInf {r | T.sb x a r}
def rank (A : Finset T.Point) := T.dim (listing A)

end Tower
end
end EP713
