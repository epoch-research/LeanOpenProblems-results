import Submission.FoldLimitPolynomial
noncomputable section
open Filter Polynomial
namespace Erdos104.FoldLimit
variable {I J : Type*} {k : Type*}
def germMap (l : Filter I) {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    Germ l R →+* Germ l S where
  toFun := Germ.map f
  map_zero' := congrArg Germ.ofFun (funext fun _ => map_zero f)
  map_one' := congrArg Germ.ofFun (funext fun _ => map_one f)
  map_add' x y := Germ.inductionOn₂ x y fun a b =>
    congrArg Germ.ofFun (funext fun i => map_add f (a i) (b i))
  map_mul' x y := Germ.inductionOn₂ x y fun a b =>
    congrArg Germ.ofFun (funext fun i => map_mul f (a i) (b i))
def reindex {l : Filter I} {m : Filter J} (π : J → I) (hπ : Tendsto π m l)
    (R : Type*) [Semiring R] : Germ l R →+* Germ m R where
  toFun x := x.compTendsto π hπ
  map_zero' := rfl
  map_one' := rfl
  map_mul' x y := Germ.inductionOn₂ x y fun _ _ => rfl
  map_add' x y := Germ.inductionOn₂ x y fun _ _ => rfl
abbrev eval3 {R S : Type*} [Semiring R] [CommSemiring S] (f : R →+* S) (a b c : S) :
    Tri R →+* S := eval₂RingHom (eval₂RingHom (eval₂RingHom f a) b) c
theorem evalSquare {R R' S S' : Type*} [Semiring R] [Semiring R'] [CommSemiring S] [CommSemiring S']
    (l : R →+* R') (r : S →+* S') (f : R →+* S) (g : R' →+* S')
    (comm : r.comp f = g.comp l) (a : S) :
    r.comp (eval₂RingHom f a) = (eval₂RingHom g (r a)).comp (mapRingHom l) := by
  apply RingHom.ext
  intro p
  change r (p.eval₂ f a) = (p.map l).eval₂ g (r a)
  rw [hom_eval₂, eval₂_map, comm]
theorem eval3_square {R R' S S' : Type*} [Semiring R] [Semiring R']
    [CommSemiring S] [CommSemiring S'] (l : R →+* R') (r : S →+* S') (f : R →+* S)
    (g : R' →+* S') (comm : r.comp f = g.comp l) (a b c : S) (p : Tri R) :
    r (eval3 f a b c p) = eval3 g (r a) (r b) (r c) (triMap l p) :=
  DFunLike.congr_fun (evalSquare _ r _ _ (evalSquare _ r _ _ (evalSquare l r f g comm a) b) c) p
def scalars {R : Type*} {S : J → Type*} [Semiring R] [∀ j, Semiring (S j)]
    (π : J → I) (f : ∀ j, R →+* S j) : (I → R) →+* ∀ j, S j :=
  RingHom.pi fun j => (f j).comp (Pi.evalRingHom _ (π j))
theorem eval3_reindex [CommSemiring k] {T : Type*} [CommSemiring T] (u : Ultrafilter I)
    {d : ℕ} {H : I → Tri k} (h : ∀ᶠ i in u, Bounded d (H i)) {m : Filter J}
    (π : J → I) (hπ : Tendsto π m (u : Filter I)) (f : k →+* T) (a b c : J → T) :
    eval3 ((germMap m f).comp (reindex π hπ k)) (Germ.ofFun a) (Germ.ofFun b) (Germ.ofFun c)
      (limitPoly u d H) = Germ.ofFun (fun j => eval3 f (a j) (b j) (c j) (H (π j))) := by
  let g := (germMap m f).comp (reindex π hπ k)
  let e := scalars π (fun _ => f)
  have comm : (Germ.coeRingHom m).comp e = g.comp (Germ.coeRingHom (u : Filter I)) := rfl
  refine (eval3_square _ (Germ.coeRingHom m) e g comm a b c (box d H)).symm.trans ?_
  apply Germ.coe_eq.mpr
  filter_upwards [hπ.eventually h] with j hj
  exact (eval3_square (Pi.evalRingHom _ (π j)) (Pi.evalRingHom _ j) e
    f rfl a b c (box d H)).trans (congrArg (eval3 f (a j) (b j) (c j)) (specialize_box (π j) hj))
end Erdos104.FoldLimit
