import Submission.E66Site
import Submission.E66Hub

/-! A row of the volatile shift table holds one uniform scalar for each physical link. -/
noncomputable section
open MeasureTheory
namespace E66Layout
namespace SitePlan
abbrev Address := ℕ × ℕ × ℕ
def addrAt (P : SitePlan) (t a : ℕ) : Address := (t, P.idx t a, P.tag t a)
def addr (P : SitePlan) (a : ℕ) := P.addrAt (P.era a) a
abbrev Row (P : SitePlan) (d : Address) := (e : (P.layout d.1).links) → Fin (P.prime e.1.bits)
instance row_nonempty (P : SitePlan) (d : Address) : Nonempty (P.Row d) :=
  ⟨fun e ↦ ⟨0,(P.isPrime e.1.bits).pos⟩⟩
abbrev Master (P : SitePlan) := (d : Address) → P.Row d
abbrev rowLaw (P : SitePlan) (d : Address) : Measure (P.Row d) :=
  ProbabilityTheory.uniformOn Set.univ
abbrev tableLaw (P : SitePlan) : Measure P.Master := E66Hub.uniformTable P.Row
def shift (P : SitePlan) (x : P.Master) : Shift := fun t j i e ↦
  if h : e ∈ (P.layout t).links then x (t,j,i) ⟨e,h⟩ else 0
def PassAt (P : SitePlan) (t a : ℕ) (r : P.Row (P.addrAt t a)) : Prop :=
  ∀ e : (P.layout t).links, P.denom e (P.tag t a) * P.dat e.1.ys a ≡
    (P.dat e.1.xs a)^2 + P.denom e (P.tag t a) *
      (if e.1 ∈ P.active t then (r e).val else 0) [MOD P.prime e.1.bits]
@[simp] theorem allowedAt_shift (P : SitePlan) (x : P.Master) (t a : ℕ) :
    P.allowedAt (P.shift x) t a ↔ P.PassAt t a (x (P.addrAt t a)) := by
  constructor
  · intro H e
    simpa [curve, offset, shift, addrAt, e.2] using H e e.2
  · intro H e he
    simpa [curve, offset, shift, addrAt, he] using H ⟨e,he⟩
def gate (P : SitePlan) (a : ℕ) (r : P.Row (P.addr a)) : ℝ := by
  classical exact if P.PassAt (P.era a) a r then 1 else 0
@[simp] theorem mem_carrier_shift (P : SitePlan) (x : P.Master) (a : ℕ) :
    a ∈ P.carrier (P.shift x) ↔ P.PassAt (P.era a) a (x (P.addr a)) := P.allowedAt_shift ..
def price (P : SitePlan) (a : ℕ) : ℝ := P.chance (P.era a) (P.idx (P.era a) a)
@[simp] theorem bias_key (P : SitePlan) (a : ℕ) : (P.bias (P.key a) : ℝ) = P.price a := by
  simp [key,price]
end SitePlan
end E66Layout
