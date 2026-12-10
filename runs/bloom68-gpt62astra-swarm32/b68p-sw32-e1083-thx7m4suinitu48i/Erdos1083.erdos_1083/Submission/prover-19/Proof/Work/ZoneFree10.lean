import Submission.Proof.Work.DualSimplex10
import Submission.Proof.Work.MixedCharts10

/-! # Zone-free, edge-weighted first pass for the negative fixed section

The coarse list bill is uniform even when the auxiliary first pass has arbitrarily large
(format-dependent) complexity. Projective blue data are supplied in **any affine grade chart**:
testing one input red `q` is an affine function of the blue coordinates `z`, and evaluating
the same test at any (possibly synthetic) blue coordinate is a homogeneous linear form
`λ z` of the original red. Thus all returned walls and sign cones are genuine original-red
linear tests. Repeated red labels occur with the multiplicity of selected edges, or any
other desired integral multiplicity. `zone_free` pays complete blue-neighbor rows, not
only the particular incidences used to produce the cutting measures.
-/

namespace Erdos1083.ZoneFree10

open Finset MixedCharts10 MarkerLists10
open scoped Classical

noncomputable section

set_option maxHeartbeats 2000000

universe u

variable {a b D U : ℕ} {I : Type*} [Fintype I] {Y : Finset (DualSimplex10.Point D)}



def Nonpos (T : Finset (DualSimplex10.Point D)) (f : DualSimplex10.Point D → MixedWitt10.Form a b)
    (q : MixedWitt10.W a b) : Prop :=
  ∀ x : MixedWitt10.W a b, (∀ z ∈ T, 0 ≤ f z x * f z q) → MixedWitt10.g x ≤ 0



def Classified (T : Finset (DualSimplex10.Point D)) (cuts : Finset (Finset Y))
    (f : DualSimplex10.Point D → MixedWitt10.Form a b) (q : MixedWitt10.W a b) : Prop :=
  (∃ z ∈ T, f z q = 0) ∨ Nonpos T f q ∨ ∃ l ∈ cuts, ∀ y : Y, f y.val q = 0 → y ∈ l

variable {A : I → DualSimplex10.Form D} (c : DualSimplex10.BlueCut Y A U)

private abbrev qdict (f : DualSimplex10.Point D → MixedWitt10.Form a b) : Dict (Fin c.M) a b (D+1) :=
  fun ij => f (c.vertices ij.1 ij.2)

lemma row_mem (q : I → MixedWitt10.W a b) (f : DualSimplex10.Point D → MixedWitt10.Form a b)
    (h : ∀ i z, A i z = f z (q i)) (i : I) (y : Y) :
    y ∈ rowList c.group (values (qdict c f) (q i)) ↔ i ∈ DualSimplex10.conflicts A (c.vertices (c.assign y)) := by
  rw [mem_rowList, DualSimplex10.mem_conflicts]
  simp only [DualSimplex10.Straddles,c.mem_group,values,qdict,h]
  aesop

lemma row_card (q : I → MixedWitt10.W a b) (f : DualSimplex10.Point D → MixedWitt10.Form a b)
    (h : ∀ i z, A i z = f z (q i)) (i : I) :
    (rowList c.group (values (qdict c f) (q i))).card = c.crossedMass i := by
  rw [c.crossedMass_eq]
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and,row_mem c q f h]

lemma cone_iff (q : MixedWitt10.W a b) (f : DualSimplex10.Point D → MixedWitt10.Form a b) :
    Nonpos c.tests f q ↔ MixedWitt10.closedSignCone (qdict c f) q ⊆ {x | MixedWitt10.g x ≤ 0} := by
  constructor
  · intro h x hx
    apply h
    intro z hz
    obtain ⟨i,j,rfl⟩ := (c.mem_tests _).mp hz
    exact hx (i,j)
  · intro h x hx
    apply h
    rintro ⟨i,j⟩
    exact hx _ ((c.mem_tests _).mpr ⟨i,j,rfl⟩)

private lemma sum_group : (∑ g, (c.group g).card) = Y.card := by
  classical
  simp only [DualSimplex10.BlueCut.group]
  simpa using (sum_fiberwise_of_maps_to (s := (univ : Finset Y)) (t := univ)
    (g := c.assign) (fun _ _ => mem_univ _) (fun _ => (1:ℕ)))

private lemma heavy_bound {n U L : ℕ} (hn : 1 ≤ n) (hC : 4*L*U * ∑ i, c.crossedMass i ≤ n*Fintype.card I) :
    (2*L)*(univ.filter fun i => n < 2*U*c.crossedMass i).card ≤ Fintype.card I := by
  classical
  apply Nat.le_of_mul_le_mul_left (c := n) _ hn
  calc
    _ = (2*L) * (n*(univ.filter fun i => n < 2*U*c.crossedMass i).card) := by ring
    _ ≤ (2*L)*(2*U*(∑ i, c.crossedMass i)) := Nat.mul_le_mul_left _ (exceed_bound ..)
    _ = _ := by rw [← Nat.mul_assoc]; ring_nf
    _ ≤ _ := hC






theorem zone_free (a b D L : ℕ) (hH : 1 ≤ a+b) (hL : 1 ≤ L) :
    ∃ C : ℕ, ∀ U : ℕ, 1 ≤ U → ∃ S Tsize : ℕ,
      ∀ (I : Type u) [Fintype I] (Y : Finset (DualSimplex10.Point D)) (q : I → MixedWitt10.W a b)
        (A : I → DualSimplex10.Form D) (f : DualSimplex10.Point D → MixedWitt10.Form a b),
      (∀ i z, A i z = f z (q i)) → (∀ z, f z ≠ 0) → (∀ i, MixedWitt10.g (q i) < 0) →
      ∃ T : Finset (DualSimplex10.Point D), T.card ≤ Tsize ∧ (∀ t ∈ T, f t ≠ 0) ∧
        ∃ F : Finset (Finset Y), F.card ≤ C*U^(a+b) ∧ (∀ l ∈ F, U*l.card ≤ Y.card) ∧
          L*(univ.filter fun i => ¬Classified T F f (q i)).card ≤ Fintype.card I + S := by
  classical
  have hL2 : 1 ≤ 2*L := by omega
  obtain ⟨C,hC⟩ := charts.{u,0,0} a b (D+1) (2*L) hH (by omega) hL2
  refine ⟨max C 1, fun U hU => ?_⟩
  obtain ⟨S,hS⟩ := hC U hU
  refine ⟨S,(D+1)*DualSimplex10.groupBudget D (4*L*U), fun I _ Y q A f h hnon hneg => ?_⟩
  by_cases hY : Y.card = 0
  · have emp := Finset.card_eq_zero.mp hY
    subst Y
    refine ⟨∅,by simp,by simp,{∅},?_,by simp,?_⟩
    · simp only [card_singleton]; exact Nat.mul_pos (show 0 < max C 1 by omega) (pow_pos hU _)
    · have hc : ∀i, Classified ∅ ({∅} : Finset (Finset (∅ : Finset (DualSimplex10.Point D)))) f (q i) :=
        fun _ => Or.inr (Or.inr ⟨∅,mem_singleton_self _,fun y => False.elim (notMem_empty _ y.prop)⟩)
      simp [hc]
  have hn : 1 ≤ Y.card := by omega
  obtain ⟨c,hc⟩ := DualSimplex10.exists_blue_cut D (4*L*U)
    (Nat.mul_pos (Nat.mul_pos (by decide) hL) hU) Y A
  let dct := qdict c f
  let r := fun e => rowList c.group (values dct (q e))
  have hrc : ∀e, (r e).card = c.crossedMass e := row_card c q f h
  let E := univ.filter fun i =>
    (∀ t ∈ c.tests, f t (q i) ≠ 0) ∧ ¬Nonpos c.tests f (q i) ∧ 2*U*(r i).card ≤ Y.card
  obtain ⟨F,hFc,hF,hLost⟩ := hS E q dct c.group _ hn (sum_group c).le (fun i hi => (mem_filter.mp hi).2.2.2) (by
    intro i hi
    obtain ⟨_,hstrict,hcone,_⟩ := mem_filter.mp hi
    exact (MixedWitt10.cone_or_markerPatch dct (q i) (hneg i) (fun ij =>
      hstrict _ ((c.mem_tests _).mpr ⟨ij.1,ij.2,rfl⟩))).resolve_left (fun hn => hcone ((cone_iff c _ _).mpr hn)))
  refine ⟨c.tests,c.card_tests_le.trans ?_,fun t _ => hnon t,F,hFc.trans (Nat.mul_le_mul_right _ (le_max_left ..)),hF,?_⟩
  · rw [Nat.mul_comm _ (DualSimplex10.groupBudget ..)]; exact Nat.mul_le_mul_right _ hc
  let heavy := univ.filter fun i => Y.card < 2*U*c.crossedMass i
  have hb : 2*L*heavy.card ≤ Fintype.card I := heavy_bound c hn c.weighted_bound
  have hsub : (univ.filter fun i => ¬Classified c.tests F f (q i)) ⊆ heavy ∪ uncovered E r F := by
    intro i hi
    have hc0 := (mem_filter.mp hi).2
    by_cases hheavy : Y.card < 2*U*c.crossedMass i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hheavy⟩)
    have hs : ∀ t ∈ c.tests, f t (q i) ≠ 0 := fun t ht hz => hc0 (.inl ⟨t,ht,hz⟩)
    have hiE : i ∈ E := mem_filter.mpr ⟨mem_univ _,hs,fun hc => hc0 (.inr (.inl hc)),by rw [hrc]; omega⟩
    apply mem_union_right
    refine (mem_uncovered E r F i).mpr ⟨hiE,?_⟩
    rintro ⟨l,hl,hrl⟩
    apply hc0
    refine .inr (.inr ⟨l,hl,?_⟩)
    intro y hy
    apply hrl
    apply (row_mem c q f h i y).mpr
    exact c.incidence_mem_conflicts i y (fun t ht => (h i t).trans_ne (hs t ht)) ((h i _).trans hy)
  have hbad := (card_le_card hsub).trans (card_union_le ..)
  have bound : E.card ≤ Fintype.card I := Finset.card_le_univ _
  have z := (Nat.mul_le_mul_left (2*L) hbad).trans_eq (Nat.mul_add ..)
  change 2*L*(uncovered E r F).card ≤ E.card + S at hLost
  simp only [Nat.mul_assoc] at z hb hLost
  omega

end
end Erdos1083.ZoneFree10
