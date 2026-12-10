import Submission.FoldLimitSeries
noncomputable section
open Filter Polynomial
open scoped PowerSeries
namespace Erdos104.FoldLimit
variable {I : Type*} {k : Type*}
def fixedFiberEquiv (u : Ultrafilter I) (K : Type*) [Field K] :
    Fiber u (fun _ => K) ≃+* Base u K where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := by
    obtain ⟨a, rfl⟩ := (fiberCong u (fun _ => K)).mk'_surjective x
    obtain ⟨b, rfl⟩ := (fiberCong u (fun _ => K)).mk'_surjective y
    rfl
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := (fiberCong u (fun _ => K)).mk'_surjective x
    obtain ⟨b, rfl⟩ := (fiberCong u (fun _ => K)).mk'_surjective y
    rfl
theorem positive_middle_iff [CommSemiring k] (u : Ultrafilter I) {d : ℕ} {H : I → Tri k}
    (hb : ∀ᶠ i in u, Bounded d (H i)) :
    (∃ r, 0 < ((limitPoly u d H).coeff r).natDegree) ↔
      ∀ᶠ i in u, ∃ r, 0 < ((H i).coeff r).natDegree := by
  refine (eventually_const (f := (u : Filter I))).symm.trans (eventually_congr ?_)
  filter_upwards [eventually_degrees_limitPoly u hb] with i hi
  apply exists_congr
  intro r
  rw [hi.2.1 r]
theorem polynomial_and_fold [Field k] (u : Ultrafilter I) (K : I → Type*)
    [∀ i, Field (K i)] [∀ i, Algebra k (K i)] {d : ℕ} {H : I → Tri k}
    (hb : ∀ᶠ i in u, Bounded d (H i)) (hi : ∀ᶠ i in u, Irreducible (H i))
    (hp : ∀ᶠ i in u, 0 < (H i).natDegree) (a b c : ∀ i, PowerSeries (K i))
    (hf : ∀ᶠ i in u, FoldFlags (H i) (a i) (b i) (c i)) :
    Irreducible (limitPoly u d H) ∧ Bounded d (limitPoly u d H) ∧ 0 < (limitPoly u d H).natDegree ∧
    FoldFlags (limitPoly u d H) (seriesLimit u K a) (seriesLimit u K b) (seriesLimit u K c) :=
  ⟨irreducible_limitPoly u hb hi, bounded_limitPoly u hb, (natDegree_pos_limitPoly u hb).mpr hp,
    foldFlags_limit u K hb a b c hf⟩
def Fits {R V E : Type*} [CommSemiring R] (p : E → Tri R) (x : V → R)
    (a b c : E → V) (zeroTest : E → Prop) : Prop :=
  ∀ j, eval3 (RingHom.id R) (x (a j)) (x (b j)) (x (c j)) (p j) = 0 ↔ zeroTest j
end Erdos104.FoldLimit
