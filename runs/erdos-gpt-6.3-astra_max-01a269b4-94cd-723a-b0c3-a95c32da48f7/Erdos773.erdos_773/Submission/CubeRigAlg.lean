import Submission.Lists

/-! # Fourth differences and a six-direction elimination identity

`L` need only be additive, **not** linear over the coefficient ring. In the
application the coefficient ring consists of sequences of integers.
-/

noncomputable section
namespace E773.CubeRig

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]

def delta (a : A) (f : A → V) : A → V := fun x => f (x+a) - f x

private def tau (a : A) (f : A → V) : A → V := fun x => f (x+a)
private def mix (p : A → A) (q : A → V) : A → V := fun x => p x • q x
private def quad (r : A) : A → A := fun x => x^2 + r
private def liftQuad (L : A →+ V) (r : A) : A → V := fun x => L (x^2 + r)

omit [Module A V] in
private theorem delta_add (a : A) (f g : A → V) :
    delta a (f+g) = delta a f + delta a g := by
  funext x
  exact add_sub_add_comm _ _ _ _

omit [Module A V] in
private theorem delta_sub (a : A) (f g : A → V) :
    delta a (f-g) = delta a f - delta a g := by
  funext x
  exact sub_sub_sub_comm _ _ _ _

omit [Module A V] in
private theorem delta_const (a : A) (v : V) : delta a (fun _ => v) = 0 := by
  funext x
  exact sub_self v

omit [Module A V] [AddCommGroup V] in
private theorem tau_const (a : A) (v : V) : tau a (fun _ => v) = fun _ => v := rfl

omit [Module A V] in
private theorem delta_tau (a b : A) (q : A → V) : delta a (tau b q) = tau b (delta a q) := by
  funext x
  simp only [delta, tau, add_right_comm x a b]

private theorem delta_mix (a : A) (p : A → A) (q : A → V) :
    delta a (mix p q) = mix (delta a p) (tau a q) + mix p (delta a q) := by
  funext x
  simp only [delta, mix, tau, Pi.add_apply, sub_smul, smul_sub]
  abel

private theorem mix_zero (p : A → A) : mix p (0 : A → V) = 0 := by
  funext x
  exact smul_zero (p x)

private theorem zero_mix (q : A → V) : mix 0 q = 0 := by
  funext x
  exact zero_smul A (q x)

private theorem delta_quad (a b r : A) :
    delta a (delta b (quad r)) = fun _ => 2*a*b := by
  funext x
  dsimp only [delta, quad]
  ring

private theorem delta_liftQuad (a b r : A) (L : A →+ V) :
    delta a (delta b (liftQuad L r)) = fun _ => (2:A) • L (a*b) := by
  funext x
  simp only [delta, liftQuad, ← map_sub]
  rw [show (x+a+b)^2 + r - ((x+a)^2+r) - ((x+b)^2 + r - (x^2+r)) = a*b + a*b by ring,
    map_add, two_smul]

/-- One term for each choice of which two derivatives hit the scalar. -/
def row (L : A → V) (a b c d : A) : V :=
    (a*b) • L (c*d) + (a*c) • L (b*d) + (a*d) • L (b*c) +
    (b*c) • L (a*d) + (b*d) • L (a*c) + (c*d) • L (a*b)

set_option maxHeartbeats 1200000 in
private theorem delta_four_mix (a b c d x r s : A) (L : A →+ V) :
    delta a (delta b (delta c (delta d (mix (quad r) (liftQuad L s))))) x =
      (4:A) • row L a b c d := by
  simp only [delta_mix, delta_add, delta_tau, delta_quad, delta_liftQuad,
    tau_const, delta_const, mix_zero, zero_mix, add_zero, zero_add, Pi.add_apply]
  dsimp only [mix, row]
  module

/-- The expression with fixed second coefficient has the same fourth differences
as `x² • (L-G)(x²)`, independently of both constant shifts. -/
def expression (L G : A →+ V) (k : A) : A → V :=
  mix (quad (-k)) (liftQuad L k) - mix (quad k) (liftQuad G (-k))

theorem expression_apply (L G : A →+ V) (k x : A) :
    expression L G k x = (x^2-k) • L (x^2+k) - (x^2+k) • G (x^2-k) := by
  simp only [expression, Pi.sub_apply, mix, quad, liftQuad, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
theorem delta_four (a b c d x k : A) (L G : A →+ V) :
    delta a (delta b (delta c (delta d (expression L G k)))) x =
      (4:A) • row (L-G) a b c d := by
  simp only [expression, delta_sub, Pi.sub_apply, delta_four_mix, row,
    AddMonoidHom.sub_apply, smul_sub, smul_add]
  abel

set_option maxHeartbeats 5000000 in
/-- Multiply each row by the two missing directions. Use weights `1, -1, 3`
according as the row contains both, one, or neither of `p,q`. Every unwanted pair
has total weight zero. Only the auxiliary directions `a,b,c,d` need be cleared. -/
theorem isolate (L : A → V) (p q a b c d : A) :
    ((c*d) • row L p q a b + (b*d) • row L p q a c + (b*c) • row L p q a d +
     (a*d) • row L p q b c + (a*c) • row L p q b d + (a*b) • row L p q c d) -
    ((q*d) • row L p a b c + (q*c) • row L p a b d + (q*b) • row L p a c d +
     (q*a) • row L p b c d + (p*d) • row L q a b c + (p*c) • row L q a b d +
     (p*b) • row L q a c d + (p*a) • row L q b c d) +
    (3:A) • ((p*q) • row L a b c d) = (6*a*b*c*d) • L (p*q) := by
  unfold row
  module

end E773.CubeRig
