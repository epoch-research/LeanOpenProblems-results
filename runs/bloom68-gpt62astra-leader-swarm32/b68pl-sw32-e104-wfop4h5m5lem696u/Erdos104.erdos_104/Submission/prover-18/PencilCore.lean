import Submission.CurveBank
import Submission.RationalSnapshot

/-! # From an indexed sparse component to a controlled one-parameter model

The seed bank uses ordinary finite monomials on the complement of its selected coordinate
basis. One moving center-chord guarantees a nonempty basis; any one of its coordinates
can be used as parameter. Original proper snapshots survive in the specialized subring.
-/

noncomputable section
namespace Erdos104.PencilCore
open CurveBank PencilField HeightFrame Set TauCeti
open scoped IntermediateField

/-- Output type of the finite sparse bank, up to definitional equality. -/
def monomial {σ E : Type*} [CommMonoid E] [Fintype σ] (y : σ→E) (W : σ→ℕ)
    (u : (s:σ)→Fin (W s+1)) : E := ∏i,y i^(u i:ℕ)

lemma monomial_certificate {E σ : Type*} [CommMonoid E] [Fintype σ] (y : σ→E) (W : σ→ℕ) :
    ∀ z ∈ range (monomial y W), ∃ a : σ→ℕ, (∀i, a i ≤ W i) ∧ (∏i, y i ^ a i) = z := by
  rintro _ ⟨u,rfl⟩
  exact ⟨fun i ↦ u i,fun i ↦ Nat.le_of_lt_succ (u i).isLt,rfl⟩

/-- The pinned, proper incidence data on a robust induced subsystem. -/
structure Core {V E : Type*} [Field E] [Algebra ℂ E] [Fintype V] [DecidableEq V]
    (x : V→Pt E) (J : Finset (Finset V)) (q : Finset V→Pt E) : Prop where
  pocket : Pocket J
  linear : Linear J
  zx : Function.Injective (fun i ↦ (x i).1)
  wx : Function.Injective (fun i ↦ (x i).2)
  wq : Set.InjOn (fun e ↦ (q e).2) J
  three : ∀e∈J,e.card=3
  hit : ∀e∈J, ∀i∈e, unit (x i) (q e)
  origin : ∃i, x i=(0,0)
  spoke : ∃e∈J, ∃i∈e,(x i).1-(q e).1=1
  move : ∃e∈J, ∃f∈J, Transcendental ℂ (chord (q e) (q f))

variable {c0 E σ V : Type} [Field c0] [Field E] [Algebra ℂ E] [Fintype σ] [DecidableEq σ]
    [Fintype V] [DecidableEq V] {c : c0→+*ℂ}
    {x : V→Pt E} {J : Finset (Finset V)} {q : Finset V→Pt E}

theorem Core.transport {ι : Type} {t : ι→E} {T : E} (P : Core x J q) (m : CurveModel c T t) :
    Core (curvePt m ∘ x) J (curvePt m ∘ q) := by
  obtain ⟨r,hr⟩ := P.origin
  obtain ⟨e,he,i,hi,hu⟩ := P.spoke
  obtain ⟨a,ha,b,hb,hab⟩ := P.move
  refine ⟨P.pocket,P.linear,m.j.injective.comp P.zx,m.j.injective.comp P.wx,
    fun _ ha _ hb h ↦ P.wq ha hb (m.j.injective h),P.three,?_,
    ⟨r,by simp [hr,curvePt]⟩,⟨e,he,i,hi,?_⟩,⟨a,ha,b,hb,?_⟩⟩
  · intro e he i hi
    change chord (curvePt m _) (curvePt m _) = 1
    rw [curvePt_chord,P.hit e he i hi,map_one]
  · change m.j _ - m.j _ = 1; rw [←map_sub,hu,map_one]
  · change Transcendental ℂ (chord (curvePt m _) (curvePt m _)); rw [curvePt_chord]; exact m.moves _ hab

/-- The distinguished rational parameter is itself an original seed coordinate. -/
structure Reduction (c : c0→+*ℂ) (v : σ→E) (B : Finset σ) (W : {i // i ∉ B}→ℕ)
    (x : V→Pt E) (J : Finset (Finset V)) (q : Finset V→Pt E) (C : ℝ) where
  param : B
  m : CurveModel c (v param) (fun i : {j:B // j≠param} ↦ v (i.1 : σ))
  core : Core (curvePt m ∘ x) J (curvePt m ∘ q)
  data : Controlled (isCurve m) (m.j (v param)) (curvePt m ∘ x) J (curvePt m ∘ q)
    (fun j : {i // i∉B} ↦ m.j (v (j:σ))) W C

/-- All supported coordinates of any old ordinary snapshot have the same test values after
the pencil, no matter which parameter was distinguished. -/
theorem Reduction.snapshot {v : σ→E} {B W C} (R : Reduction c v B W x J q C)
    {K : Type*} [Field K] (s : RationalSnapshot.Snapshot E K) :
    ∃ t : RationalSnapshot.Snapshot R.m.M K, ∀z y, s.Supports z y → t.Supports (R.m.j z) y :=
  ⟨s.map R.m.j,fun _ _ h ↦ h.map _⟩

private lemma split_eq {ι A : Type*} [DecidableEq ι] (g : ι→A) (i : ι) :
    block (g i) (fun k : {j // j≠i} ↦ g k.1) = g ∘ Equiv.optionSubtypeNe i := by
  funext t; cases t <;> rfl

omit [Fintype σ] [DecidableEq σ] [Fintype V] [DecidableEq V] in
/-- Split scalar seed rosters require no auxiliary coefficient hypothesis (can
use `c₀=ℚ`). The more general `SiteForm` also accepts Cartesian seed lists. -/
lemma split_forms {v : σ→E} (hv : ∀j, ∃i, v j = (x i).1 ∨ v j = (x i).2) :
    ∀j, SiteForm c x (v j) := by
  intro j
  obtain ⟨i,hi | hi⟩ := hv j
  · exact hi ▸ fst_siteForm x i
  · exact hi ▸ snd_siteForm x i

/-- The scalar seed count and the density determine this bridge's two budgets, without a
supplied function field, projective model, pencil index or basis of regular records. -/
theorem reduce (d : ℕ) (hd : 0<d) : ∃ N : ℕ, ∃ C : ℝ, 0<C ∧
    ∀ {c0 E σ V : Type} [Field c0] [Countable c0] [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
      [Fintype σ] [DecidableEq σ] [Fintype V] [DecidableEq V],
    ∀ (c : c0→+*ℂ) (v : σ→E) (B : Finset σ) (W : {i // i ∉ B}→ℕ)
      (x : V→Pt E) (J : Finset (Finset V)) (q : Finset V→Pt E),
    IsTranscendenceBasis ℂ (fun i : B ↦ v i) →
    Submodule.span (IntermediateField.adjoin ℂ (range fun i : B ↦ v i))
      (range (monomial (fun j : {i // i ∉ B} ↦ v (j:σ)) W)) = ⊤ →
    (∀j, SiteForm c x (v j)) → N ≤ Fintype.card V → Fintype.card V^2 ≤ d*J.card →
    Core x J q → Nonempty (Reduction c v B W x J q C) := by
  classical
  obtain ⟨N,C,hC,budget⟩ := pinned_curve_budget d hd
  refine ⟨N,C,hC,?_⟩
  intro c0 E σ V _ _ _ _ _ _ _ _ _ c v B W x J q hb hsp hsite hn hden core
  obtain ⟨a,_,b,_,hmove⟩ := core.move
  obtain ⟨r⟩ : Nonempty (B : Type) := hb.nonempty_iff_transcendental.mpr ⟨_,hmove⟩
  let T := v (r:σ)
  let t := fun i : {j:B // j≠r} ↦ v (i.1 : σ)
  have hs : IsTranscendenceBasis ℂ (block T t) := by
    rw [show block T t = (fun i : B ↦ v i) ∘ Equiv.optionSubtypeNe r from split_eq (fun i : B ↦ v i) r]
    exact hb.comp_equiv _
  have hr : range (block T t) = range (fun i : B ↦ v i) := by
    rw [show block T t = (fun i : B ↦ v i) ∘ Equiv.optionSubtypeNe r from split_eq (fun i : B ↦ v i) r,EquivLike.range_comp]
  obtain ⟨m⟩ := complex_curve_model c T t hs
  let y := fun j : {i // i ∉ B} ↦ v (j:σ)
  obtain ⟨P⟩ := budget m x J q y W (range (monomial y W)) (hr ▸ hsp) (monomial_certificate y W)
    (hsite r) (fun j ↦ hsite j) hn hden core.pocket core.linear core.zx core.wx core.wq core.three
    core.hit core.origin core.spoke core.move
  exact ⟨⟨r,m,core.transport m,P⟩⟩

/-- A bounded-width bank and a compatible curve model, with their actual combined
complexity bound in the normalization needed by the mixed-jet threshold. -/
structure Sized (c : c0→+*ℂ) (v : σ→E) (L : ℕ)
    (x : V→Pt E) (J : Finset (Finset V)) (q : Finset V→Pt E) (C : ℝ) where
  B : Finset σ
  W : {i // i∉B} → ℕ
  width : ∑j, W j ≤ L
  red : Reduction c v B W x J q C

theorem Sized.complexity {v : σ→E} {L C} (p : Sized c v L x J q C) :
    let m := p.red.m
    let H := p.red.data.scale
    let D := common (isCurve m) (fun j : {i // i∉p.B} ↦ m.j (v (j:σ))) p.W
    (genus ℂ m.M : ℝ)/H ≤ L*C ∧ (Divisor.degree D:ℝ)/H ≤ L*C := by
  exact p.red.data.complexity (by exact_mod_cast p.width : ((∑j,p.W j : ℕ):ℝ) ≤ (L:ℝ))

/-- The bank hypothesis has exactly the output shape of the sparse component theorem;
`L=#seedScalars*((B+1)*M)` is its Jacobian-nullity and total multidegree budget. -/
theorem from_sparse_component (d : ℕ) (hd : 0<d) : ∃ N : ℕ, ∃ C : ℝ, 0<C ∧
    ∀ {c0 E σ V : Type} [Field c0] [Countable c0] [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
      [Fintype σ] [DecidableEq σ] [Fintype V] [DecidableEq V],
    ∀ (c : c0→+*ℂ) (v : σ→E) (L : ℕ)
      (x : V→Pt E) (J : Finset (Finset V)) (q : Finset V→Pt E),
    (∃ B : Finset σ, IsTranscendenceBasis ℂ (fun i : B ↦ v i) ∧
      ∃ W : {i // i∉B}→ℕ, (∑j,W j) ≤ L ∧
        Submodule.span (IntermediateField.adjoin ℂ (range fun i : B ↦ v i))
          (range (monomial (fun j : {i // i ∉ B} ↦ v (j:σ)) W)) = ⊤) →
    (∀j, SiteForm c x (v j)) → N ≤ Fintype.card V → Fintype.card V^2 ≤ d*J.card →
    Core x J q → Nonempty (Sized c v L x J q C) := by
  obtain ⟨N,C,hC,red⟩ := reduce d hd
  refine ⟨N,C,hC,?_⟩
  intro c0 E σ V _ _ _ _ _ _ _ _ _ c v L x J q ⟨B,hB,W,hW,hs⟩ sy hn hden core
  obtain ⟨r⟩ := red c v B W x J q hB hs sy hn hden core
  exact ⟨⟨B,W,hW,r⟩⟩

end Erdos104.PencilCore
