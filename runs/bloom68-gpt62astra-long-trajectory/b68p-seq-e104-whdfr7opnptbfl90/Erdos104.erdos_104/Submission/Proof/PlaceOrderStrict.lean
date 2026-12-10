import Submission.Proof.PlaceOrderExperiments
import Submission.Proof.PlaceOrderLevel
import Submission.Proof.PlaceOrderTags
/-! # Uniform strict one-place theorem -/
namespace PlaceOrder
noncomputable section
open SecantZoom Finset
open scoped Classical
universe u
variable {K : Type u} [Field K] {T : Table} {C : Clock K} [CharZero C.k] {B : Bars (K:=K) T}
set_option backward.isDefEq.respectTransparency false

theorem tested_sub {O : Type*} (t : O → ℂ → Prop) (o) : tested T t o ⊆ T.sites := filter_subset ..
theorem test_ok {O : Type*} {t : O → ℂ → Prop} {o h} (hh : h∈tested T t o) : t o h := (mem_filter.mp hh).2

theorem equal_cells (H : Strict B C) (μ x y : ℂ → ℤ) {S : Finset ℂ} (hs : S⊆T.sites)
    (good : ∀ h∈S, EqualTag T (fun f => B.order C f 1) μ x y h) : AdditiveCells Prescribed.{u} (T.restrict S hs) := by
  let T' := T.restrict S hs; let z h := (x (T.w h 2),y (T.w h 0)); let B' := B.cut S hs
  refine ⟨x,y,fun p => 2*μ p,fun h hh => by change x (T.w h 2)=y (T.w h 0)+2*μ (T.w h 1); rw [← (good h hh).1]; exact (good h hh).2,fun u hu => ?_⟩
  let F := fiber T' z u; let fs : F ⊆ T'.sites := fiber_sub ..
  have strict : Strict B' C := fun h hh => H h (hs hh)
  refine ⟨K,inferInstance,C,inferInstance,B'.cut F fs,false,(u.1-u.2)/2,strict.level fs ?_⟩
  intro g hg; have eq := fiber_eq (T:=T') (z:=z) hg; have ex := congrArg Prod.fst eq; have ey := congrArg Prod.snd eq
  dsimp [z] at ex ey; have b := (good g (fs hg)).2; change B.order C g 1=(u.1-u.2)/2; change x _=y _+2*B.order C g 1 at b; omega

theorem split_cells (H : Strict B C) (x y : ℂ → ℤ) {S : Finset ℂ} (hs : S⊆T.sites)
    (good : ∀ h∈S, SplitTag T (fun f => B.order C f 1) x y h) : AdditiveCells Prescribed.{u} (T.restrict S hs) := by
  let T' := T.restrict S hs; let z h := (x (T.w h 2),-y (T.w h 0)); let B' := B.cut S hs
  refine ⟨x,fun p => -y p,fun _ => 0,fun h hh => ?_,fun u _ => ?_⟩
  · obtain ⟨a,b⟩ := good h hh; change x (T.w h 2)= -y (T.w h 0)+0; omega
  · let F := fiber T' z u; let fs : F ⊆ T'.sites := fiber_sub ..; have strict : Strict B' C := fun h hh => H h (hs hh)
    refine ⟨K,inferInstance,C,inferInstance,B'.cut F fs,false,u.1,strict.level fs ?_⟩
    intro g hg; exact (good g (fs hg)).1.symm.trans (congrArg Prod.fst (fiber_eq (z:=z) hg))

theorem tested_bound (chart : Chart) {η : ℝ} (he : 0<η) : ∃ K₀ : ℝ, 0≤K₀ ∧ ∀ {K : Type u} [Field K] {T : Table} {C : Clock K} [CharZero C.k] {B : Bars (K:=K) T},
    Strict B C → ∀ μ x y, let c h := B.order C h 1
    ∀ S ⊆ T.sites, (∀ h∈S, EqualTag T c μ x y h ∨ SplitTag T c x y h) → (S.card:ℝ) ≤ η*(size T)^2+K₀ := by
  obtain ⟨K₀,hK,cap⟩ := additive_cells chart (prescribed.{u} chart) (η/2) (half_pos he)
  refine ⟨2*K₀,by positivity,fun {K} _ {T C} _ {B} st μ x y S hs ok => ?_⟩
  let E := EqualTag T (fun h => B.order C h 1) μ x y; let A := S.filter E; let D := S.filter (fun h => ¬E h)
  have as' : A ⊆ S := filter_subset ..; have ds' : D ⊆ S := filter_subset ..
  have one {R} (hr : R ⊆ T.sites) (h : AdditiveCells Prescribed.{u} (T.restrict R hr)) : (R.card:ℝ) ≤ η/2*(size T)^2+K₀ := by
    exact (cap _ h).trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (T.used_subset hr))) 2) (half_pos he).le) _)
  have a := one (as'.trans hs) (equal_cells st μ x y _ (fun _ hh => (mem_filter.mp hh).2))
  have b := one (ds'.trans hs) (split_cells st x y _ (fun h hh => (ok _ (ds' hh)).resolve_left (mem_filter.mp hh).2))
  have eq : (A.card:ℝ)+D.card=S.card := by exact_mod_cast card_filter_add_card_filter_not (s:=S) E
  linarith

def StrictAt (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k) (B : Bars (K:=K) T), Strict B C

/-- The inhomogeneous uniform estimate. Positive density would force one
common probe whose load exceeds the uniform tag bound. -/
theorem strict_law (chart : Chart) : Law StrictAt.{u} := by
  intro ε he; let η := ε^3/64000000; have hp : 0<η := by dsimp [η]; positivity
  obtain ⟨L,hL,cap⟩ := tested_bound.{u} chart hp
  let A := 128/ε+L/η+2; have ha : 1≤A := by dsimp [A]; linarith only [div_nonneg hL hp.le,show 0≤128/ε by positivity]
  refine ⟨A^2,sq_nonneg _,fun T ⟨K,inst,C,cz,B,H⟩ => ?_⟩
  by_cases big : A<size T
  · have n := ha.trans big.le; have l : L/η<size T := by dsimp [A] at big; linarith only [big,show 0≤128/ε by positivity]
    have lim : 128/ε<size T := by dsimp [A] at big; linarith only [big,div_nonneg hL hp.le]
    by_cases dense : ε*(size T)^2 ≤ mass T
    · obtain ⟨V,D,_,p,_,q,_,o,_,bill⟩ := strict_experiment B C H he (by linarith only [(div_lt_iff₀ he).mp lim]) dense
      let ord := fun h => B.order C h 1; let μ := pivotTag T ord
      let Z := B.map (algebraMap K (AlgebraicClosure K)); let test o h := EqualTag T ord μ (X D o ∘ Z.pin) (Y D o ∘ Z.pin) h ∨ SplitTag T ord (X D o ∘ Z.pin) (Y D o ∘ Z.pin) h
      have c := cap H μ (X D o ∘ Z.pin) (Y D o ∘ Z.pin) (tested T test o) (tested_sub ..) (fun h hh => test_ok hh)
      have both := bill.trans c
      dsimp [η] at both; have sl : L < η*size T := by linarith only [(div_lt_iff₀ hp).mp l]
      have large := mul_le_mul_of_nonneg_right n (show 0≤size T from Nat.cast_nonneg _)
      have large' := mul_le_mul_of_nonneg_left large hp.le
      exact False.elim (by dsimp [η] at sl large'; nlinarith only [both,sl,large'])
    · linarith only [not_le.mp dense,sq_nonneg A]
  · have m : mass T ≤ (size T)^2 := by exact_mod_cast T.sites_le
    linarith only [m,pow_le_pow_left₀ (Nat.cast_nonneg _) (not_lt.mp big) 2,mul_nonneg he.le (sq_nonneg (size T))]

/-- Threshold before *all* tables and chosen places, also for restrictions
with only the pins actually used by that restriction. -/
theorem strict_square (chart : Chart) (ε : ℝ) (he : 0<ε) : ∃ N : ℕ, ∀ n≥N, ∀ {K : Type u} [Field K] (C : Clock K) [CharZero C.k] (T : Table) (B : Bars (K:=K) T),
    T.pins.card ≤ n → Strict B C → mass T ≤ ε*(n:ℝ)^2 := by
  obtain ⟨N,h⟩ := (strict_law.{u} chart).threshold he; exact ⟨N,fun n hn {K} _ C _ T B hp st => h _ hn _ hp ⟨_,inferInstance,C,inferInstance,B,st⟩⟩
end
end PlaceOrder
