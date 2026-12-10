import Submission.FoldLimitField
noncomputable section
open Filter
open scoped PowerSeries
namespace Erdos104.FoldLimit
variable {I : Type*}
def collectSeries (R : I → Type*) [∀ i, CommSemiring (R i)] :
    (∀ i, PowerSeries (R i)) →+* PowerSeries (∀ i, R i) where
  toFun a := PowerSeries.mk (fun n i => PowerSeries.coeff n (a i))
  map_zero' := by
    apply PowerSeries.ext
    intro n
    funext i
    simp only [PowerSeries.coeff_mk, Pi.zero_apply, map_zero]
  map_one' := by
    apply PowerSeries.ext
    intro n
    funext i
    simp only [PowerSeries.coeff_mk, Pi.one_apply, PowerSeries.coeff_one]
    split_ifs <;> rfl
  map_add' a b := by
    apply PowerSeries.ext
    intro n
    funext i
    simp only [PowerSeries.coeff_mk, Pi.add_apply, map_add]
  map_mul' a b := by
    apply PowerSeries.ext
    intro n
    funext i
    simp only [PowerSeries.coeff_mk, Pi.mul_apply, PowerSeries.coeff_mul, Finset.sum_apply]
def seriesHom {R : I → Type*} [∀ i, CommSemiring (R i)] {T : Type*} [CommSemiring T]
    (q : (∀ i, R i) →+* T) : (∀ i, PowerSeries (R i)) →+* PowerSeries T :=
  (PowerSeries.map q).comp (collectSeries R)
@[simp] lemma coeff_seriesHom {R : I → Type*} [∀ i, CommSemiring (R i)] {T : Type*} [CommSemiring T]
    (q : (∀ i, R i) →+* T) (a : ∀ i, PowerSeries (R i)) (n : ℕ) :
    PowerSeries.coeff n (seriesHom q a) = q (fun i => PowerSeries.coeff n (a i)) := by
  rw [seriesHom, RingHom.comp_apply, PowerSeries.coeff_map]
  exact congrArg q (PowerSeries.coeff_mk n (fun m i => PowerSeries.coeff m (a i)))
@[simp] lemma seriesHom_C {R : I → Type*} [∀ i, CommSemiring (R i)] {T : Type*} [CommSemiring T]
    (q : (∀ i, R i) →+* T) (x : ∀ i, R i) :
    seriesHom q (fun i => PowerSeries.C (x i)) = PowerSeries.C (q x) := by
  apply PowerSeries.ext
  intro n
  rcases n with _ | n <;> simp only [coeff_seriesHom, PowerSeries.coeff_zero_C, PowerSeries.coeff_succ_C]
  exact q.map_zero
variable (u : Ultrafilter I) (K : I → Type*) [∀ i, Field (K i)]
abbrev seriesLimit := seriesHom (fiberMk u K)
lemma seriesLimit_congr {a b : ∀ i, PowerSeries (K i)} (h : ∀ᶠ i in u, a i = b i) :
    seriesLimit u K a = seriesLimit u K b := by
  apply PowerSeries.ext
  intro n
  rw [seriesLimit, coeff_seriesHom, coeff_seriesHom, fiberMk_eq_iff]
  exact h.mono fun i hi => congrArg (PowerSeries.coeff n) hi
def seriesGermHom : (fiberCong u (fun i => PowerSeries (K i))).Quotient →+* PowerSeries (Fiber u K) :=
  (fiberCong u _).lift (seriesLimit u K) (fun _ _ => seriesLimit_congr u K)
lemma residue_seriesLimit (a : ∀ i, PowerSeries (K i)) :
    PowerSeries.constantCoeff (seriesLimit u K a) = fiberMk u K (fun i => PowerSeries.constantCoeff (a i)) := by
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using coeff_seriesHom (fiberMk u K) a 0
lemma coeff_seriesLimit_zero_iff (a : ∀ i, PowerSeries (K i)) (n : ℕ) :
    PowerSeries.coeff n (seriesLimit u K a) = 0 ↔ ∀ᶠ i in u, PowerSeries.coeff n (a i) = 0 := by
  rw [seriesLimit, coeff_seriesHom, fiberMk_eq_zero]
lemma coeff_seriesLimit_ne_zero_iff (a : ∀ i, PowerSeries (K i)) (n : ℕ) :
    PowerSeries.coeff n (seriesLimit u K a) ≠ 0 ↔ ∀ᶠ i in u, PowerSeries.coeff n (a i) ≠ 0 :=
  (coeff_seriesLimit_zero_iff u K a n).not.trans Ultrafilter.eventually_not.symm
theorem eval3_seriesLimit {k : Type*} [CommSemiring k] [∀ i, Algebra k (K i)]
    {d : ℕ} {H : I → Tri k} (h : ∀ᶠ i in u, Bounded d (H i))
    (a b c : ∀ i, PowerSeries (K i)) :
    eval3 (algebraMap (Base u k) (PowerSeries (Fiber u K)))
      (seriesLimit u K a) (seriesLimit u K b) (seriesLimit u K c) (limitPoly u d H) =
    seriesLimit u K (fun i => eval3 (algebraMap k (PowerSeries (K i))) (a i) (b i) (c i) (H i)) := by
  let g := algebraMap (Base u k) (PowerSeries (Fiber u K))
  let f := fun i => algebraMap k (PowerSeries (K i))
  let e := scalars id f
  have comm : (seriesLimit u K).comp e = g.comp (Germ.coeRingHom (u : Filter I)) := by
    apply RingHom.ext
    intro x
    change seriesHom (fiberMk u K) (fun i => algebraMap k (PowerSeries (K i)) (x i)) =
      algebraMap (Base u k) (PowerSeries (Fiber u K)) (Germ.ofFun x)
    simp only [PowerSeries.algebraMap_apply, seriesHom_C, fiber_algebraMap_rep]
  refine (eval3_square _ (seriesLimit u K) e g comm a b c (box d H)).symm.trans ?_
  apply seriesLimit_congr
  filter_upwards [h] with i hi
  have he := eval3_square (Pi.evalRingHom (fun _ : I => k) i) (Pi.evalRingHom (fun j => PowerSeries (K j)) i)
    e (f i) rfl a b c (box d H)
  rw [specialize_box (H := H) i hi] at he
  exact he
structure FoldFlags {k L : Type*} [Field k] [Field L] [Algebra k L]
    (H : Tri k) (a b c : PowerSeries L) : Prop where
  onSurface : eval3 (algebraMap k (PowerSeries L)) a b c H = 0
  transA : Transcendental k (PowerSeries.constantCoeff a)
  transB : Transcendental k (PowerSeries.constantCoeff b)
  transC : Transcendental k (PowerSeries.constantCoeff c)
  velA : PowerSeries.coeff 1 a = 0
  velB : PowerSeries.coeff 1 b = 0
  velC : PowerSeries.coeff 1 c ≠ 0
theorem foldFlags_limit {k : Type*} [Field k] [∀ i, Algebra k (K i)]
    {d : ℕ} {H : I → Tri k} (h : ∀ᶠ i in u, Bounded d (H i))
    (a b c : ∀ i, PowerSeries (K i)) (hf : ∀ᶠ i in u, FoldFlags (H i) (a i) (b i) (c i)) :
    FoldFlags (limitPoly u d H) (seriesLimit u K a) (seriesLimit u K b) (seriesLimit u K c) := by
  constructor
  · rw [eval3_seriesLimit u K h]
    exact (seriesLimit_congr u K (b := 0) (hf.mono fun _ hi => hi.onSurface)).trans (map_zero _)
  · rw [residue_seriesLimit]
    exact transcendental_fiber u K _ (hf.mono fun _ hi => hi.transA)
  · rw [residue_seriesLimit]
    exact transcendental_fiber u K _ (hf.mono fun _ hi => hi.transB)
  · rw [residue_seriesLimit]
    exact transcendental_fiber u K _ (hf.mono fun _ hi => hi.transC)
  · exact (coeff_seriesLimit_zero_iff u K a 1).mpr (hf.mono fun _ hi => hi.velA)
  · exact (coeff_seriesLimit_zero_iff u K b 1).mpr (hf.mono fun _ hi => hi.velB)
  · exact (coeff_seriesLimit_ne_zero_iff u K c 1).mpr (hf.mono fun _ hi => hi.velC)
end Erdos104.FoldLimit
