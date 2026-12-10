import Submission.OrderedCertificate

/-!
An exact counterexample to U6, in characteristic 10846.
These integral coefficient coordinates and lengths are the rational coordinates
in counterexample_independent.json multiplied by 586265902839034753629000.
Every finite integer test is checked by `decide` in the Lean kernel.
The source is a characteristic-10846 integral hexagon followed by inversion.
This proves the positive six-point case, not the all-cardinalities conjecture.
-/
namespace Support.Inversive.Six
open Support Support.Inversive
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def x : Fin 6 → ℤ := ![-220490674828674878187, -331057111612952543000, -355101986795073741000, 0, 489910748530363461000, 924215457553888023000]
def y : Fin 6 → ℤ := ![3418460074863176406, 2713050093888960000, 1451914491649080000, 0, 4238898970628280000, 9749404861151280000]
def r : Fin 6 → Fin 6 → ℤ :=
  ![![0, 132747661741578025135, 245081532786561598785, 418761359170739109735, 715521377480711707185, 1321010657618233210335], ![132747661741578025135, 0, 133522723905018098000, 435238235218288607000, 836205743254034804000, 1453512232836720266000], ![245081532786561598785, 133522723905018098000, 0, 385955169742616691000, 893471022868734702000, 1543820678970466764000], ![418761359170739109735, 435238235218288607000, 385955169742616691000, 0, 659466707355494661000, 1372988062854882327000], ![715521377480711707185, 836205743254034804000, 893471022868734702000, 659466707355494661000, 0, 719699029572975438000], ![1321010657618233210335, 1453512232836720266000, 1543820678970466764000, 1372988062854882327000, 719699029572975438000, 0]]

theorem all_distances : ∀ i j : Fin 6,
    (x i - x j)^2 + 10846*(y i - y j)^2 = r i j ^ 2 := by decide

theorem all_nonnegative : ∀ i j : Fin 6, 0 ≤ r i j := by decide

theorem distinct_points : Function.Injective (fun i => (x i, y i)) := by decide

theorem all_twenty_orientations : ∀ i j k : Fin 6,
    i < j → j < k → 0 < orient x y i j k := by decide

theorem all_fifteen_circle_determinants : ∀ i j k l : Fin 6,
    i < j → j < k → k < l → 0 < weightedCircle (10846 : ℤ) x y i j k l := by decide

def model : RationalModel (Fin 6) where
  D := 10846
  x i := (x i : ℚ)
  y i := (y i : ℚ)
  r i j := (r i j : ℚ)
  D_pos := by decide
  squares := by
    intro i j
    unfold Support.Inversive.norm
    exact_mod_cast all_distances i j
  nonneg := by
    intro i j
    exact_mod_cast all_nonnegative i j
  injective := by
    intro i j h
    apply distinct_points
    have hx : (x i : ℚ) = (x j : ℚ) := congrArg Prod.fst h
    have hy : (y i : ℚ) = (y j : ℚ) := congrArg Prod.snd h
    exact Prod.ext (Int.cast_inj.mp hx) (Int.cast_inj.mp hy)

/-- U6 is FALSE: this is the exact predicate from OrderedCertificate.lean. -/
theorem positiveOrderedCertificate_six : PositiveOrderedCertificate 6 := by
  refine ⟨model, ?_, ?_⟩
  · intro i j k hij hjk
    have h := all_twenty_orientations i j k hij hjk
    change 0 < orient (fun i => (x i : ℚ)) (fun i => (y i : ℚ)) i j k
    simp only [orient] at h ⊢
    exact_mod_cast h
  · intro i j k l hij hjk hkl
    have h := all_fifteen_circle_determinants i j k l hij hjk hkl
    change 0 < weightedCircle (10846 : ℚ) (fun i => (x i : ℚ)) (fun i => (y i : ℚ)) i j k l
    simp only [weightedCircle] at h ⊢
    exact_mod_cast h

end Support.Inversive.Six


namespace Support.Inversive

/-- Increasing restriction preserves a positive ordered certificate. -/
theorem PositiveOrderedCertificate.mono {m n : ℕ}
    (h : PositiveOrderedCertificate n) (hm : m ≤ n) : PositiveOrderedCertificate m := by
  obtain ⟨P, hA, hB⟩ := h
  let f : Fin m ↪ Fin n := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  refine ⟨P.map f, ?_, ?_⟩
  · intro i j k hij hjk
    exact hA (f i) (f j) (f k) hij hjk
  · intro i j k l hij hjk hkl
    exact hB (f i) (f j) (f k) (f l) hij hjk hkl

/-- The explicit certificate supplies every ordered cardinality up to six. -/
theorem positiveOrderedCertificate_le_six {m : ℕ} (hm : m ≤ 6) :
    PositiveOrderedCertificate m :=
  Six.positiveOrderedCertificate_six.mono hm

/-- Any ordered-chamber obstruction must start at seven or later. -/
theorem seven_le_of_not_positiveOrderedCertificate {m : ℕ}
    (hm : ¬ PositiveOrderedCertificate m) : 7 ≤ m := by
  by_contra h
  exact hm (positiveOrderedCertificate_le_six (by omega))

end Support.Inversive
