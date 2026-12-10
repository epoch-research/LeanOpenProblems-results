import Submission.WPath
import Submission.RoughCube

/-! Identifies the clipped three-walk counts and the clipped triple-pencils. -/
noncomputable section
open Finset Function
open scoped Classical
namespace Erdos713.Rough
variable {U V : Type*} [Fintype U] [Fintype V] (R : U → V → Prop)

def badList (k : ℕ) : Finset (U×U) := univ.filter fun e ↦ ¬ok R k e.1 e.2

@[simp] lemma mem_badList {k x y} : (x,y) ∈ badList R k ↔ ¬ok R k x y := by simp [badList]

lemma mass_badList (k : ℕ) : RoughCube.mass (badList R k) (nb R) = bad R k := by
  unfold RoughCube.mass badList bad
  rw [sum_filter,Fintype.sum_prod_type]
  simp [co]

lemma paths_valid {k d : ℕ} (hU : ∀ x, #(nb R x)≤d) (hV : ∀ a, #(nb (swap R) a)≤d) :
    RoughCube.Valid (nb R) (nb (swap R)) (path R k) k d where
  dual x a := by simp [nb,swap]
  nle := hU
  mle := hV
  steps := by
    intro o c e he
    rcases (mem_filter.mp he).2 with ⟨hoa,hxa,hxc,-⟩
    simpa [nb,swap] using And.intro hoa (And.intro hxa hxc)
  small := by
    intro o c e he
    rcases (mem_filter.mp he).2 with ⟨-, -, -, hx, ha⟩
    exact ⟨hx.2,ha.2⟩

/-- `k` bounds the two turn codegrees of each clipped 3-walk, `T` further bounds the
three axis- and coordinate-pair codegrees in every output row. -/
abbrev frameRows (k T : ℕ) (o : U) (axes : RoughCube.Tri V) :=
  RoughCube.rows (path R k) (badList R T) (badList (swap R) T) o axes

lemma mem_frameRows {k T : ℕ} {o : U} {a b l c : V} {x y z : U} :
    (c,x,y,z)∈frameRows R k T o (a,b,l) ↔
      ((a,x)∈path R k o c ∧ (b,y)∈path R k o c ∧ (l,z)∈path R k o c) ∧
      (ok (swap R) T a b ∧ ok R T x y) ∧ (ok (swap R) T a l ∧ ok R T x z) ∧
        (ok (swap R) T b l ∧ ok R T y z) := by
  rw [frameRows,RoughCube.mem_rows]; simp only [RoughCube.Bad,mem_badList,not_or,not_not]

/-- Direct count on `WPath.path`, with `WPath.bad` on both sorts. -/
theorem exists_frameRows {k d T K : ℕ} (hU : ∀ x, #(nb R x)≤d) (hV : ∀ a, #(nb (swap R) a)≤d)
    (ht : (Fintype.card U*Fintype.card V)^2 * (Fintype.card U * d^3*K +
      3*d*k^3*(Fintype.card U*bad R T + Fintype.card V*bad (swap R) T)) <
      (∑ o, ∑ c, #(path R k o c))^3) :
    ∃ o a, K < #(frameRows R k T o a) := by
  apply RoughCube.exists_frame _ _ (paths_valid R hU hV)
  simpa only [mass_badList] using ht

end Erdos713.Rough
