import Submission.E66Site
import Submission.E66Parabola

/-! A probability-independent name for the two-ended physical main-clip predicate.
`Test` uses the two literal own-grid tags and the two local carry poses. -/
set_option autoImplicit false
noncomputable section
namespace E66ProfilePhysical.Predicate
open E66Layout Finset
open scoped Classical
abbrev Pose := Fin 2 × Fin 2
abbrev Test := Link → ℕ → ℕ → ℕ → Pose → Pose → Prop

def covered (R : Finset Slot) (u : Slot) := ∀ j, u.contains j → ∃ v ∈ R, v.contains j

def protect (P : SitePlan) (s : ℕ) := (P.layout s).links.filter fun e => ¬(covered (P.extra s) e.xs ∧ covered (P.extra s) e.ys)

def carry (a b j : ℕ) : Fin 2 := ⟨(a%2^j+b%2^j)/2^j, by
  have hp : 0<(2:ℕ)^j := by positivity
  apply (Nat.div_lt_iff_lt_mul hp).mpr; have := Nat.mod_lt a hp; have := Nat.mod_lt b hp; omega⟩

def pose (P : Native) (u : Slot) (a b : ℕ) : Pose :=
  (carry a b u.stop,⟨(P.pad u a+P.pad u b+(carry a b u.start).val)/P.guard u.bits,by
    apply (Nat.div_lt_iff_lt_mul (P.guard_pos _)).mpr
    have ha : P.pad u a<P.guard u.bits := Nat.mod_lt _ (P.guard_pos _)
    have hb : P.pad u b<P.guard u.bits := Nat.mod_lt _ (P.guard_pos _)
    have := (carry a b u.start).isLt; omega⟩)

def side (P : SitePlan) (bad : Test) (s t n a b : ℕ) :=
  (∀ u∈(P.layout s).slots, P.rep u a ≠ P.rep u n ∨ covered (P.extra s) u) ∧
  ∀ e∈protect P s, ¬bad e (P.tag s a) (P.tag t b) n (pose P.toNative e.xs a b) (pose P.toNative e.ys a b)

def smooth (P : SitePlan) (bad : Test) (n a : ℕ) :=
  side P bad (P.era a) (P.era (n-a)) n a (n-a) ∧ side P bad (P.era (n-a)) (P.era a) n (n-a) a

def target (P : Native) (u : Slot) (n : ℕ) (q : Pose) : ZMod (P.prime u.bits) :=
  ((u.value n+u.radix*q.1.val)/P.guard u.bits : ℕ) - (q.2.val : ZMod (P.prime u.bits))

/-- Failure of injectivity on the *whole actual parabola fiber*, including
roots sharing both observed colors. Distinct roots are not merged. -/
def collision (P : SitePlan) : Test := fun e i j n q r =>
  let p := P.prime e.bits
  let : Fact p.Prime := ⟨P.isPrime _⟩
  let roots := E66Parabola.fiber (P.denom e i : ZMod p) (P.denom e j) (target P.toNative e.xs n q) (target P.toNative e.ys n r)
  ∃ x∈roots, ∃ y∈roots, x≠y ∧ P.color e i x.val=P.color e i y.val
end E66ProfilePhysical.Predicate
