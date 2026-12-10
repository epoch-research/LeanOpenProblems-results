import Submission.CollisionESSampler104
import Submission.CollisionGridJoin104
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Consumers of the two joins, including the literal real-grid producer. -/

namespace ESJoinClient
open Erdos104 Erdos104.ClassTrim Erdos104.ESCapture Erdos104.CollisionESJoin
open Erdos104.CollisionGridJoin Erdos104.CollisionFactors Erdos104.CollisionRelation
open Finset Filter MvPolynomial
noncomputable section

private theorem realAxes {W L : Type*} (F : Batch W ℂ L) {n : ℕ} (X Y : Finset ℝ)
    (hX : X.card ≤ n) (hY : Y.card ≤ n)
    (hp : ∀ a ∈ F.hits, OnGrid X (F.point a)) (hq : ∀ a ∈ F.hits, OnGrid Y (F.query a)) :
    Axes F n := by
  classical
  apply axes_of_support F (X.image Complex.ofReal) (Y.image Complex.ofReal)
    (card_image_le.trans hX) (card_image_le.trans hY)
  · intro w hw j
    obtain ⟨r,hr,her⟩ := hp w hw j
    exact mem_image.mpr ⟨r,hr,her.symm⟩
  · intro w hw j
    obtain ⟨r,hr,her⟩ := hq w hw j
    exact mem_image.mpr ⟨r,hr,her.symm⟩

variable {I W : Type} {U : Ultrafilter I} {N : I → ℕ} {L : I → Type}

abbrev Sections (F : ∀ i, Batch W ℂ (L i)) (U : Ultrafilter I) (N : I → ℕ) :=
  DenseSections U (fun i => N i ^ 3) (fun i => (F i).hits)
    (fun v => (F v.1).point v.2) (fun v => (F v.1).query v.2)

abbrev GroupType {F : ∀ i, Batch W ℂ (L i)} (T : Sections F U N) (M : ℕ) :=
  Groups (fun i => T.factorInput i (fun _ => ())) N (4*T.multiplier)
    (paletteConst T.multiplier T.D M) (mixedCap T.multiplier T.D M)

/-- Complete literal composition. The rank/visits and relation theorems are imported,
not reproved. The first sampler and its ambient wires are unchanged; the second is on
an everywhere genuine subfamily of the original stages. -/
theorem twoPass (F : ∀ i, Batch W ℂ (L i)) (S₀ : Sampler U N (fun i => ↥(F i).hits))
    {M : ℕ} (hg : Tendsto N U atTop) (X Y : I → Finset ℝ)
    (hX : ∀ᶠ i in U, (X i).card ≤ N i) (hY : ∀ᶠ i in U, (Y i).card ≤ N i)
    (hp : ∀ᶠ i in U, ∀ a ∈ (F i).hits, OnGrid (X i) ((F i).point a))
    (hq : ∀ᶠ i in U, ∀ a ∈ (F i).hits, OnGrid (Y i) ((F i).query a))
    (hc : ∀ᶠ i in U, (F i).TriCap M) :
    letI := S₀.baseTop ℂ
    let z := (array F).z S₀
    let v := Fin.append (fun j => z (0,j)) (fun j => z (1,j))
    ¬ AlgebraicIndependent (FieldAt U ℂ) v → ∃ T : Sections F U N,
      aeval v T.R = 0 ∧ (∀ᶠ r : Sigma (fun i => ↥(F i).hits) in S₀.V, r.2.val ∈ T.hits r.1) ∧
      ∃ G : GroupType T M, (∀ i, G.kept i ⊆ (F i).hits) ∧ (∀ᶠ i in U, G.scale i = N i) ∧
        ∃ S₁ : Sampler U N G.Record, G.IsGeneric S₁ := by
  classical
  let := S₀.baseTop ℂ
  dsimp only
  intro hd
  have ha : ∀ᶠ i in U, Axes (F i) (N i) := by
    filter_upwards [hX,hY,hp,hq] with i hx hy hpx hqy
    exact realAxes (F i) (X i) (Y i) hx hy hpx hqy
  obtain ⟨T,hvan,he⟩ := firstPass F S₀ hg ha hc hd
  let J := fun i => T.factorInput i (fun _ => ())
  have hp' := hp.mono fun i h => fun a (ha : a ∈ T.hits i) => h a (T.hits_subset i ha)
  have hq' := hq.mono fun i h => fun a (ha : a ∈ T.hits i) => h a (T.hits_subset i ha)
  have hc' : ∀ᶠ i in U, ((J i).batch (J i).hits).TriCap M := by
    filter_upwards [hc] with i hi
    exact ⟨fun j x q => (card_le_card (filter_subset_filter _ (T.hits_subset i))).trans (hi.query j x q),
           fun j y p => (card_le_card (filter_subset_filter _ (T.hits_subset i))).trans (hi.point j y p)⟩
  have ha' : ∀ᶠ i in U, Axes ((J i).batch (J i).hits) (N i) := by
    filter_upwards [hX,hY,hp',hq'] with i hx hy hpx hqy
    exact realAxes _ (X i) (Y i) hx hy hpx hqy
  have htrim := T.eventually_exists_trimResult_of_realGrid X Y hX hY hp' hq' hc'
  obtain ⟨G,_,hf,S₁,h₁⟩ := exists_groups J hg htrim ha' hc'
  exact ⟨T,hvan,he,G, fun i => (G.sub i).trans (T.hits_subset i), hf, S₁, h₁⟩

/-- The field universe is literally zero for `I W : Type`; the kept data and
stage/label embeddings used below are the ones in the f456 theorem. -/
example {B : I → Type} {D A C cap : ℕ} {J : ∀ i, Input W ℂ (B i) D}
    (G : Groups J N A C cap) (S : Sampler U N G.Record) (hs : G.IsGeneric S) :
    let k : Type := FieldAt U ℂ
    let E : Type := FieldAt (G.arr.classU S) ℂ
    let K : Type := FieldAt S.V ℂ
    letI := S.baseTop ℂ
    letI := G.arr.baseClass S
    letI := G.arr.classTop S
    let z := G.arr.z S
    IsScalarTower k E K ∧ (∀ a, Transcendental E (z a)) ∧
      IsAlgebraic (IntermediateField.adjoin E {z (0,0)}) (z (0,1)) ∧
      IsAlgClosed k ∧ CharZero E := by
  let := S.baseTop ℂ
  let := G.arr.baseClass S
  let := G.arr.classTop S
  exact ⟨G.arr.tower S, hs.unary, hs.algebraic 0, algClosed_germs _ ℂ, charZero_germs _ ℂ⟩

example {B : I → Type} {D A C cap : ℕ} {J : ∀ i, Input W ℂ (B i) D}
    (G : Groups J N A C cap) (S : Sampler U N G.Record) (i : I) (r : G.Record i) (j : Fin 2) :
    (G.trueRecord ⟨i,r⟩).2.val = r.val ∧ (G.arr.label i r) = (J i).label r.val ∧
      G.arr.coord i r (0,j) = (J i).point r.val j ∧ G.arr.coord i r (1,j) = (J i).query r.val j ∧
      G.arr.z S (0,j) = G.wire S (fun a => (J a.1).point a.2.val j) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- The selected sampler preserves arbitrary marked-wire equations on all hits. -/
example {B : I → Type} {D A C cap : ℕ} {J : ∀ i, Input W ℂ (B i) D}
    (G : Groups J N A C cap) (S : Sampler U N G.Record)
    (u v : Sigma (fun i => ↥(J i).hits) → ℂ) (h : ∀ i, ∀ a : ↥(J i).hits, u ⟨i,a⟩ = v ⟨i,a⟩) :
    G.wire S u = G.wire S v := G.wire_eq S (.of_forall h)

/-- Degenerate positive-scale stage: genuinely no arbitrary true witness is available. -/
def dead : Input Empty ℚ Unit 0 where
  hits := ∅
  query _ := 0
  point _ := 0
  box _ := ()
  left _ := 0
  right _ := 0
  left_ne_zero w := nomatch w
  left_degree_le w := nomatch w
  right_ne_zero w := nomatch w
  right_degree_le w := nomatch w
  cross_eval w := nomatch w
  hit_zero w := nomatch w

/-- Even for `W := Empty` at a stage with no certificate the definitions are total,
`kept = ∅`, every polynomial is the zero default, and Relations still holds. -/
theorem fallback (l : CollisionFactors.Poly ℚ) :
    let G := select (fun _ : Unit => dead) (fun _ => 2) 3 4 5
    G.kept () = ∅ ∧ G.polys ⟨(),l⟩ = 0 ∧ G.arr.Relations G.polys 0 () := by
  classical
  let G := select (fun _ : Unit => dead) (fun _ => 2) 3 4 5
  have h : ¬ Nonempty (dead.TrimResult 2 3 4 5) := by
    rintro ⟨T⟩
    have h₀ : T.kept = ∅ := Subset.antisymm T.sub (empty_subset _)
    have := T.large
    simp [h₀] at this
  have ht : G.kept () = ∅ := select_empty h
  exact ⟨ht,G.polys_unused (by simp [ht]),G.relations ()⟩

end
end ESJoinClient
