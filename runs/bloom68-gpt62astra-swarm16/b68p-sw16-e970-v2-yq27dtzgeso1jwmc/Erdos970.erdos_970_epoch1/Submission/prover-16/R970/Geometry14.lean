import Submission.R970.Pair14
import Submission.R970.Triple14
import Submission.R970.SourceLift14

/-!
# Recovering an economical physical source from many modular agreements

A graph of points `(P,t_P)` cannot have many unexplained dense matches to one
fixed template. For noncollinear triples use their area determinant. On short
rational-slope lines apply a pair overlap bound; on large-slope lines use
lattice spacing. The explanation lifts through the actual frozen prefix.
-/
namespace Erdos970.Geom14
open Finset Erdos970.Line14
open scoped Classical
noncomputable section

/-- The true local labels explained by the intercept of the line. The local
numerator need not be coprime to `b`; only prime tests where `b` is a unit are kept. -/
def agreements (L : Line) (R : Finset ℕ) (w : ℕ → ℤ) : Finset ℕ :=
  R.filter fun r => L.b.Coprime r ∧ (L.b : ℤ)*w r ≡ L.c [ZMOD (r:ℤ)]

/-- Small integral line with a dense locally fitted intercept. -/
def Explained (R : Finset ℕ) (w : ℕ → ℤ) (U beta : ℝ) (p : Point) : Prop :=
  ∃ L : Line, L.On p ∧ (L.height : ℝ) ≤ U ∧ beta * R.card ≤ ((agreements L R w).card : ℝ)

private theorem shared2_subset {L : Line} {R : Finset ℕ} {w theta : ℕ → ℤ} {p q : Point}
    (hR : ∀ r ∈ R, r.Prime) (hp : L.On p) (hq : L.On q) :
    Det14.Matches R w theta p ∩ Det14.Matches R w theta q ⊆
      agreements L R w ∪ R.filter (fun r => (r:ℤ) ∣ p.1 - q.1) := by
  intro r hr
  obtain ⟨hmin₁,hmin₂⟩ := Finset.mem_inter.mp hr
  obtain ⟨hrp,h1⟩ := Det14.mem_Matches.mp hmin₁
  obtain ⟨_,h2⟩ := Det14.mem_Matches.mp hmin₂
  by_cases hd : (r:ℤ) ∣ p.1 - q.1
  · exact mem_union_right _ (mem_filter.mpr ⟨hrp,hd⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hrp,L.template_fit (hR r hrp) hp hq h1 h2 hd⟩)

/-- Main single-template cap. `he₁` measures the costs of pair differences
and the explanatory fraction; `he₂` is the (weaker) triple-determinant cost.
Use e.g. `beta=rho²/8` on exponentially large test cells. -/
theorem unexplained_le (X : Finset Point) (R : Finset ℕ) (w theta : ℕ → ℤ)
    {Z U rho beta : ℝ} (hZ : 1 ≤ Z) (hU : 0 < U) (hrho : 0 < rho)
    (hRne : R.Nonempty) (hprime : ∀ r ∈ R, r.Prime)
    (hbox : ∀ x ∈ X, InBox Z x) (hinj : (X : Set Point).InjOn Prod.fst)
    (hdense : ∀ x ∈ X, rho * R.card ≤ ((Det14.Matches R w theta x).card : ℝ))
    (hbad : ∀ x ∈ X, ¬ Explained R w U beta x)
    (he₁ : beta * R.card + Real.log (8*Z^2)/Real.log 2 ≤ (rho^2/2)*R.card)
    (he₂ : Real.log (8*Z^2)/Real.log 2 ≤ (rho^3/2)*R.card) :
    (X.card : ℝ) ≤ 2*(max (1+2*Z/U) (2/rho^2) + 3)/rho^3 := by
  classical
  let E := Det14.Matches R w theta
  let C (p q u : Point) := (Line.through p q).On u
  have diff {x y : Point} (hx : x ∈ X) (hy : y ∈ X) (h : x ≠ y) : x.1 ≠ y.1 :=
    fun he => h (hinj hx hy he)
  have hsub (x : Point) : E x ⊆ R := Finset.filter_subset ..
  have hM : (0 : ℝ) ≤ max (1+2*Z/U) (2/rho^2) := le_trans (by positivity) (le_max_right ..)
  apply Triple14.card_le_of_small_error (X := X) (E := E) (C := C) (lam := rho^3/2)
    hrho (by positivity) le_rfl hM hRne (fun x _ => hsub x) hdense
  · intro x hx y hy z hz hd hn
    exact (Det14.shared3_le (dec := Classical.decEq ℕ) R w theta hprime (hbox x hx) (hbox y hy)
      (hbox z hz) (diff hx hy hd.1) hn).trans he₂
  · apply Triple14.thirds_le_of_line_cover
    intro x hx y hy hxy
    let L := Line.through x y
    let S := X.filter L.On
    have sx : L.On x := Line.through_left ..
    have hSX : S ⊆ X := Finset.filter_subset ..
    have hon (p : Point) (hp : p ∈ S) : L.On p := (mem_filter.mp hp).2
    refine ⟨S, fun z hz _ h => mem_filter.mpr ⟨hz,h⟩, ?_⟩
    by_cases hL : (L.height : ℝ) ≤ U
    · have hag : ((agreements L R w).card : ℝ) < beta*R.card := by
        by_contra! h
        exact hbad _ hx ⟨L,sx,hL,h⟩
      apply le_trans _ (le_max_right ..)
      apply Pair14.card_le_of_pair_sparse S R E hrho hRne (fun p _ => hsub p)
        (fun p hp => hdense p (hSX hp))
      intro p hp q hq hpq
      have hp' := hSX hp; have hq' := hSX hq
      have hdiff := Det14.divdiff_le R hprime hZ (hbox _ hp') (hbox _ hq') (diff hp' hq' hpq)
      have htot := (card_le_card (shared2_subset (w := w) (theta := theta) hprime (hon p hp) (hon q hq))).trans (card_union_le ..)
      change ((Det14.Matches R w theta p ∩ Det14.Matches R w theta q).card : ℝ) ≤ _
      have h₀ : ((Det14.Matches R w theta p ∩ Det14.Matches R w theta q).card : ℝ) ≤
          (agreements L R w).card + ((R.filter fun r : ℕ => (r:ℤ) ∣ p.1-q.1).card : ℝ) := by exact_mod_cast htot
      linarith only [h₀,hag,hdiff,he₁]
    · apply le_trans _ (le_max_left ..)
      apply (L.card_le S (by linarith) hon fun p hp => hbox _ (hSX hp)).trans
      gcongr
      exact le_of_not_ge hL

/-- One template can be chosen separately per point (all prepared grids, possible
nuisance labels and ranks may be unioned here). The exceptional point count pays
for the template cardinality, not for the number of possible terminal points. -/
theorem unexplained_templates {ι : Type*} (V : Finset ι) (X : Finset Point) (R : Finset ℕ)
    (w : ℕ → ℤ) (theta : ι → ℕ → ℤ)
    {Z U rho beta : ℝ} (hZ : 1 ≤ Z) (hU : 0 < U) (hrho : 0 < rho)
    (hRne : R.Nonempty) (hprime : ∀ r ∈ R, r.Prime)
    (hbox : ∀ x ∈ X, InBox Z x) (hinj : (X : Set Point).InjOn Prod.fst)
    (hdense : ∀ x ∈ X, ∃ v ∈ V, rho * R.card ≤ ((Det14.Matches R w (theta v) x).card : ℝ))
    (he₁ : beta * R.card + Real.log (8*Z^2)/Real.log 2 ≤ (rho^2/2)*R.card)
    (he₂ : Real.log (8*Z^2)/Real.log 2 ≤ (rho^3/2)*R.card) :
    ((X.filter (fun x => ¬ Explained R w U beta x)).card : ℝ) ≤
      V.card * (2*(max (1+2*Z/U) (2/rho^2) + 3)/rho^3) := by
  classical
  let bad (v : ι) := X.filter fun x => ¬ Explained R w U beta x ∧
    rho * R.card ≤ ((Det14.Matches R w (theta v) x).card : ℝ)
  have hcv : X.filter (fun x => ¬ Explained R w U beta x) ⊆ V.biUnion bad := by
    intro x hx
    obtain ⟨hX,hN⟩ := mem_filter.mp hx
    obtain ⟨v,hv,hE⟩ := hdense x hX
    exact mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hX,hN,hE⟩⟩
  have hsum := (card_le_card hcv).trans card_biUnion_le
  calc
    _ ≤ ∑ v ∈ V, ((bad v).card : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _v ∈ V, 2*(max (1+2*Z/U) (2/rho^2) + 3)/rho^3 := by
      refine sum_le_sum fun v _ => ?_
      have h' : bad v ⊆ X := filter_subset ..
      exact unexplained_le (bad v) R w (theta v) hZ hU hrho hRne hprime
        (fun x hx => hbox x (h' hx)) (hinj.mono h')
        (fun _ hx => (mem_filter.mp hx).2.2) (fun _ hx => (mem_filter.mp hx).2.1) he₁ he₂
    _ = _ := by simp

/-- Everything downstream of `Explained` is stated in physical coordinates:
normalised global fraction, membership in the cell dictionary (defined solely
from its meso-prime labels), full terminal fit and conductor on the ORIGINAL
prefix `m`, even though tests were performed on `v = m*h`. -/
theorem lift_explained (R : Finset ℕ) (phase pre : ℕ → ℤ)
    {Z H U J beta : ℝ} {v m P : ℕ} {rv rm tp : ℤ}
    (hE : Explained R pre U beta ((P:ℤ),tp)) (hbox : InBox Z ((P:ℤ),tp))
    (hZ : 1 ≤ Z) (hH : 1 ≤ H) (hu : U < P) (hP : P.Prime)
    (hm : 0 < m) (hmv : m ∣ v) (hcon : rv ≡ rm [ZMOD (m:ℤ)])
    (hr₀ : 0 ≤ rv) (hrv : rv < (v : ℤ)) (hJ : (v:ℝ)*Z/H ≤ J) (hJH : J ≤ H) (hUH : 5*U ≤ H)
    (hterm : phase P ≡ rv+(v:ℤ)*tp [ZMOD (P:ℤ)])
    (hlocal : ∀ r ∈ R, phase r ≡ rv+(v:ℤ)*pre r [ZMOD (r:ℤ)]) :
    ∃ B ∈ Pair14.dictionary (H^3) R phase beta, Pair14.Fit B P (phase P) ∧
      ((SourceLift14.row B m rm).den : ℝ) * (1 + |(B:ℝ)|/H) ≤ (1+J)*(5*U) := by
  classical
  obtain ⟨L,hon,hheight,hmatch⟩ := hE
  have hLt : L.b < P := (Nat.cast_lt (α := ℝ)).mp ((le_trans (Nat.cast_le.mpr
    (show L.b ≤ L.height from le_max_left ..)) hheight).trans_lt hu)
  have hsize := (L.source_height_le hon hbox).trans (mul_le_mul_of_nonneg_left hheight (by norm_num : (0:ℝ) ≤ 5))
  let B := SourceLift14.source v rv L.c L.b
  have hB := Pair14.height_le_iff.mpr (SourceLift14.source_height_cube L.b_pos hr₀ hrv hH hZ hsize hJ hJH hUH)
  have hf : B ∈ Pair14.dictionary (H^3) R phase beta := by
    apply Pair14.mem_dictionary_of_fitsOn hB (Finset.filter_subset ..) hmatch
    intro r hr
    obtain ⟨hrR,hbr,hmc⟩ := Finset.mem_filter.mp hr
    exact SourceLift14.source_fit L.b_pos hbr (hlocal r hrR) hmc
  exact ⟨B,hf,SourceLift14.source_fit_prime L.b_pos hP hLt hterm (L.point_modEq hon),
    SourceLift14.source_economy hm hmv hcon L.b_pos hr₀ hrv (by linarith) hZ hsize hJ⟩

/-- The physical exceptional terminal set, already indexed by `P` rather
than graph points. Site bounds and number of matching templates may be
proved on the biased terminal subcollection `I` alone. -/
theorem no_source_le {ι : Type*} (V : Finset ι) (I R : Finset ℕ)
    (phase pre tp : ℕ → ℤ) (theta : ι → ℕ → ℤ)
    {H Z U J rho beta : ℝ} {m v : ℕ} {rm rv : ℤ}
    (hH : 1 ≤ H) (hZ : 1 ≤ Z) (hU : 0 < U) (hrho : 0 < rho)
    (hR : R.Nonempty) (hpR : ∀ r ∈ R, r.Prime)
    (hpI : ∀ P ∈ I, P.Prime) (hgt : ∀ P ∈ I, U < P)
    (hbox : ∀ P ∈ I, InBox Z ((P:ℤ), tp P))
    (hm : 0 < m) (hmv : m ∣ v) (hcon : rv ≡ rm [ZMOD (m:ℤ)])
    (hr₀ : 0 ≤ rv) (hrv : rv < (v:ℤ)) (hJ : (v:ℝ)*Z/H ≤ J) (hJH : J ≤ H) (hUH : 5*U ≤ H)
    (hterm : ∀ P ∈ I, phase P ≡ rv+(v:ℤ)*tp P [ZMOD (P:ℤ)])
    (hlocal : ∀ r ∈ R, phase r ≡ rv+(v:ℤ)*pre r [ZMOD (r:ℤ)])
    (hdense : ∀ P ∈ I, ∃ i ∈ V, rho*R.card ≤ ((Det14.Matches R pre (theta i) ((P:ℤ),tp P)).card : ℝ))
    (he₁ : beta*R.card + Real.log (8*Z^2)/Real.log 2 ≤ (rho^2/2)*R.card)
    (he₂ : Real.log (8*Z^2)/Real.log 2 ≤ (rho^3/2)*R.card) :
    ((I.filter (fun P => ¬ ∃ B ∈ Pair14.dictionary (H^3) R phase beta, Pair14.Fit B P (phase P) ∧
      ((SourceLift14.row B m rm).den : ℝ)*(1+|(B:ℝ)|/H) ≤ (1+J)*(5*U))).card : ℝ) ≤
      V.card * (2*(max (1+2*Z/U) (2/rho^2) + 3)/rho^3) := by
  classical
  let f (P : ℕ) : Point := ((P:ℤ),tp P)
  let X := I.image f
  have hf : Function.Injective f := fun x y h => Int.natCast_inj.mp (congrArg Prod.fst h)
  have hpoint : ∀ x ∈ X, InBox Z x := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact hbox p hp
  have hi : (X : Set Point).InjOn Prod.fst := by
    intro x hx y hy h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    exact congrArg f (Int.natCast_inj.mp h)
  have h := unexplained_templates V X R pre theta hZ hU hrho hR hpR hpoint hi
    (fun x hx => by obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx; exact hdense p hp) he₁ he₂
  refine (Nat.cast_le.mpr (Finset.card_le_card_of_injOn f ?_ (hf.injOn))).trans h
  intro p hp
  obtain ⟨hp,hN⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,fun hE => hN ?_⟩
  exact lift_explained R phase pre hE (hbox p hp) hZ hH (hgt p hp) (hpI p hp) hm hmv hcon
    hr₀ hrv hJ hJH hUH (hterm p hp) hlocal

end
end Erdos970.Geom14
