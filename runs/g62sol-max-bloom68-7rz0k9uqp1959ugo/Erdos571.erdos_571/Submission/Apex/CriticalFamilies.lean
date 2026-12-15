import Submission.Apex.ShrubFactory

/-!
# Finite interfaces into the heavy-path shrub factory

The proper-subpath test is parametrized by the already defined shorter good
path predicates. Large admissible endpoint fibres supply both the high path
counts for a shrub and a direct forbidden-interior avoidance oracle for
lifting. There is no need to build maximum disjoint packings first.
-/

namespace Apex

open Finset Function SimpleGraph
open scoped BigOperators Classical

set_option autoImplicit false

variable {V : Type*}

namespace CriticalFamily

/-- All positive-length proper contiguous subpaths are in the provided good
families. `pre` does not include the initial vertex but ends at the start of
`mid`; it is allowed to be empty. -/
def Admissible (G : SimpleGraph V) (Good : ℕ → V → List V → Prop)
    (j : ℕ) (x : V) (p : List V) : Prop :=
  PathFrom G x j p ∧ ∀ pre mid post : List V, p = pre ++ mid ++ post →
    0 < mid.length → mid.length < j → Good mid.length (pre.getLastD x) mid

/-- Interior vertex set in the tail-list representation. -/
noncomputable def interior (p : List V) : Finset V := p.dropLast.toFinset

private theorem exists_pin_position {j : ℕ} {p : List V} (hp : p.length = j)
    (x : V) {v : V} (hv : v ∈ interior p) :
    ∃ k : Fin (j-1), (p.take (k.val+1)).getLastD x = v := by
  obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hv)
  have hks : k < j-1 := by simpa only [List.length_dropLast, hp] using hk
  have hkp : k < p.length := by omega
  refine ⟨⟨k,hks⟩, ?_⟩
  rw [List.take_succ_eq_append_getElem hkp, List.getLastD_eq_getLast?, List.getLast?_concat]
  change p[k] = v
  simpa only [List.dropLast_eq_take, List.getElem_take] using e

variable [Fintype V]

/-- Explicit enumeration of fixed-length lists, without a `Fintype (List V)`
instance. -/
noncomputable def words (j : ℕ) : Finset (List V) :=
  (univ : Finset (Fin j → V)).image List.ofFn

@[simp] theorem mem_words {j : ℕ} {p : List V} : p ∈ words j ↔ p.length = j := by
  constructor
  · intro hp
    obtain ⟨f,_,rfl⟩ := mem_image.mp hp
    exact List.length_ofFn
  · intro hp
    subst j
    exact mem_image.mpr ⟨p.get, mem_univ _, List.ofFn_get p⟩

/-- All tails of fixed length in one endpoint fibre of a path predicate. -/
noncomputable def fibre (P : ℕ → V → List V → Prop) (j : ℕ) (x y : V) : Finset (List V) :=
  (words j).filter (fun p ↦ P j x p ∧ p.getLastD x = y)

@[simp] theorem mem_fibre {P : ℕ → V → List V → Prop} {j : ℕ} {x y : V} {p : List V} :
    p ∈ fibre P j x y ↔ p.length = j ∧ P j x p ∧ p.getLastD x = y := by simp [fibre]

omit [Fintype V] in
private theorem last_eq_drop {p : List V} {k : ℕ} (x z : V) (hk : k < p.length) :
    p.getLastD x = (p.drop k).getLastD z := by
  have hn : p.drop k ≠ [] := by
    intro hnil
    have he : (p.drop k).length = 0 := by simp [hnil]
    simp only [List.length_drop] at he
    omega
  cases e : (p.drop k).getLast? with
  | none => exact (hn (List.getLast?_eq_none_iff.mp e)).elim
  | some v =>
    rw [← List.take_append_drop k p, List.getLastD_eq_getLast?, List.getLast?_append, e]
    simp [List.getLastD_eq_getLast?, e]

/-- Cartesian product bound at a fixed pin, assuming only goodness of the two
specific segments. In particular the enclosing path can be too long for the
available goodness levels, as in the clean length-`L+2` application. -/
theorem card_split_fibre_le {Good : ℕ → V → List V → Prop}
    {j k A B : ℕ} (hk : k < j) {x v y : V} {P : Finset (List V)}
    (hP : ∀ p ∈ P, p.length = j ∧ p.getLastD x = y ∧ (p.take k).getLastD x = v ∧
      Good k x (p.take k) ∧ Good (j-k) v (p.drop k))
    (hA : (fibre Good k x v).card ≤ A) (hB : (fibre Good (j-k) v y).card ≤ B) :
    P.card ≤ A * B := by
  let U := fibre Good k x v ×ˢ fibre Good (j-k) v y
  have hcard : P.card ≤ U.card := by
    apply card_le_card_of_injOn (fun p ↦ (p.take k, p.drop k))
    · intro p hp
      obtain ⟨hlen,hy,hv,h₁,h₂⟩ := hP p hp
      have hk' : k < p.length := by rwa [hlen]
      exact mem_product.mpr ⟨mem_fibre.mpr ⟨by simp [Nat.min_eq_left hk'.le], h₁, hv⟩,
        mem_fibre.mpr ⟨by simp [hlen], h₂, (last_eq_drop x v hk').symm.trans hy⟩⟩
    · intro p _ q _ e
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      change p.take k = q.take k at e₁
      change p.drop k = q.drop k at e₂
      rw [← List.take_append_drop k p, ← List.take_append_drop k q, e₁, e₂]
  exact hcard.trans (by exact (card_product _ _).le.trans (Nat.mul_le_mul hA hB))

/-- The Cartesian product bound at a fixed internal pin in any subfamily of
an admissible fibre, with the exact two shorter caps. -/
theorem card_pin_fibre_le {G : SimpleGraph V} {Good : ℕ → V → List V → Prop}
    {j k A B : ℕ} (hk₀ : 0 < k) (hk : k < j) {x v y : V} {P : Finset (List V)}
    (hP : ∀ p ∈ P, Admissible G Good j x p ∧ p.getLastD x = y ∧ (p.take k).getLastD x = v)
    (hA : (fibre Good k x v).card ≤ A) (hB : (fibre Good (j-k) v y).card ≤ B) :
    P.card ≤ A * B := by
  refine card_split_fibre_le hk (fun p hp ↦ ?_) hA hB
  obtain ⟨⟨hpath,hsub⟩,hy,hv⟩ := hP p hp
  have hk' : k < p.length := by rwa [hpath.length_eq]
  have hpre : (p.take k).length = k := by simp [Nat.min_eq_left hk'.le]
  have hsuf : (p.drop k).length = j-k := by simp [hpath.length_eq]
  have hq₁ := hsub [] (p.take k) (p.drop k) (List.take_append_drop k p).symm
  have hq₂ := hsub (p.take k) (p.drop k) [] (by simp)
  refine ⟨hpath.length_eq,hy,hv,?_,?_⟩
  · simpa only [hpre, List.getLastD_nil] using hq₁ (by omega) (by omega)
  · simpa only [hsuf, hv] using hq₂ (by omega) (by omega)

/-- Above the internal pin budget the family contains a path with its
interior disjoint from a prescribed set. This is stronger than needed to
lift a single relation edge, and bypasses a maximal-packing argument. -/
theorem exists_avoiding_of_large_fibre {G : SimpleGraph V} {Good : ℕ → V → List V → Prop}
    {j B : ℕ} {x y : V} {P : Finset (List V)}
    (hP : ∀ p ∈ P, Admissible G Good j x p ∧ p.getLastD x = y)
    (hcap : ∀ k, 0 < k → k < j → ∀ a b, (fibre Good k a b).card ≤ B)
    (W : Finset V) (hlarge : W.card * (j-1) * B^2 < P.card) :
    ∃ p ∈ P, Disjoint (interior p) W := by
  by_contra! h
  let Q (v : V) (k : Fin (j-1)) := P.filter (fun p ↦ (p.take (k.val+1)).getLastD x = v)
  have hcov : P ⊆ W.biUnion (fun v ↦ univ.biUnion (Q v)) := by
    intro p hp
    have hnd := h p hp
    rw [Finset.disjoint_left] at hnd
    push Not at hnd
    obtain ⟨v,hv,hvW⟩ := hnd
    obtain ⟨k,he⟩ := exists_pin_position (hP p hp).1.1.length_eq x hv
    exact mem_biUnion.mpr ⟨v,hvW,mem_biUnion.mpr ⟨k,mem_univ _,mem_filter.mpr ⟨hp,he⟩⟩⟩
  have hQ (v : V) (k : Fin (j-1)) : (Q v k).card ≤ B^2 := by
    have hk : k.val+1 < j := by omega
    rw [pow_two]
    exact card_pin_fibre_le (k := k.val+1) (by omega) hk
      (fun p hp ↦ ⟨(hP p (mem_filter.mp hp).1).1, (hP p (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩)
      (hcap _ (by omega) hk x v) (hcap _ (by omega) (by omega) v y)
  have hcv : P.card ≤ W.card * (j-1) * B^2 := calc
    _ ≤ (W.biUnion (fun v ↦ univ.biUnion (Q v))).card := card_le_card hcov
    _ ≤ ∑ v ∈ W, (univ.biUnion (Q v)).card := card_biUnion_le
    _ ≤ ∑ v ∈ W, ∑ k : Fin (j-1), (Q v k).card := sum_le_sum fun _ _ ↦ card_biUnion_le
    _ ≤ ∑ _v ∈ W, ∑ _k : Fin (j-1), B^2 := sum_le_sum fun v _ ↦ sum_le_sum fun k _ ↦ hQ v k
    _ = _ := by simp [Nat.mul_assoc]
  exact (not_lt_of_ge hcv) hlarge

end CriticalFamily

namespace BadRelation

/-- Two successive counts: fix the position-1 pivot and then project to
ordered endpoint pairs, losing only a bounded shorter endpoint fibre.
The input stores paths as `(start, pivot, suffix)`; converting from nonempty
path tails is injective. The resulting `X,Y` may overlap. -/
theorem exists_pivot {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Good : ℕ → V → List V → Prop} {j Δ B m : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (F : Finset (V × V × List V)) (hF : F.Nonempty)
    (hdata : ∀ p ∈ F, G.Adj p.1 p.2.1 ∧ PathFrom G p.2.1 j p.2.2 ∧ Good j p.2.1 p.2.2)
    (hmass : Fintype.card V * m ≤ F.card)
    (hcap : ∀ w y, (CriticalFamily.fibre Good j w y).card ≤ B) :
    ∃ w : V, ∃ X Y : Finset V, ∃ R : V → V → Prop,
      X = G.neighborFinset w ∧ Y.card ≤ Δ^j ∧
      m ≤ B * ∑ x ∈ X, (Y.filter (R x)).card ∧
      ∀ x, ∀ y, R x y → ∃ q, (x,w,q) ∈ F ∧ q.getLastD w = y := by
  let P (w : V) := F.filter (fun p ↦ p.2.1 = w)
  obtain ⟨p₀,_⟩ := hF
  obtain ⟨w,_,hw⟩ := exists_max_image (univ : Finset V) (fun w ↦ (P w).card)
    ⟨p₀.2.1, mem_univ _⟩
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  have hp : m ≤ (P w).card := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card V) _ hn
    refine hmass.trans ?_
    rw [card_eq_sum_card_fiberwise (f := fun p ↦ p.2.1) (t := univ) (fun _ _ ↦ mem_univ _)]
    exact (sum_le_sum hw).trans_eq (by simp)
  let Q := (P w).image (fun p ↦ p.2.2)
  let X := G.neighborFinset w
  let Y := Q.image (fun q ↦ q.getLastD w)
  let R (x y : V) := ∃ q, (x,w,q) ∈ F ∧ q.getLastD w = y
  have hrow (p : V × V × List V) (h : p ∈ P w) :
      p.1 ∈ X ∧ PathFrom G w j p.2.2 ∧ Good j w p.2.2 := by
    obtain ⟨hf, he⟩ := mem_filter.mp h
    obtain ⟨h₁,h₂,h₃⟩ := hdata p hf
    rw [he] at h₁ h₂ h₃
    exact ⟨(G.mem_neighborFinset w p.1).mpr h₁.symm,h₂,h₃⟩
  have hY : Y.card ≤ Δ^j := card_image_le.trans (PathFrom.card_le_pow hΔ j (fun q hq ↦ by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact (hrow p hp).2.1))
  let E := (X ×ˢ Y).filter (fun e ↦ R e.1 e.2)
  let φ (p : V × V × List V) := (p.1, p.2.2.getLastD w)
  have hE (p : V × V × List V) (h : p ∈ P w) : φ p ∈ E := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(hrow p h).1,
      mem_image.mpr ⟨p.2.2,mem_image.mpr ⟨p,h,rfl⟩,rfl⟩⟩,?_⟩
    obtain ⟨hf,he⟩ := mem_filter.mp h
    refine ⟨p.2.2, ?_, rfl⟩
    change (p.1,w,p.2.2) ∈ F
    simpa only [← he, Prod.eta] using hf
  have hthin (e : V × V) : ((P w).filter (fun p ↦ φ p = e)).card ≤ B := by
    refine (card_le_card_of_injOn (t := CriticalFamily.fibre Good j w e.2)
      (fun p : V × V × List V ↦ p.2.2) ?_ ?_).trans (hcap w e.2)
    · intro p hp
      obtain ⟨hm,he⟩ := mem_filter.mp hp
      obtain ⟨_,hs,hg⟩ := hrow p hm
      exact CriticalFamily.mem_fibre.mpr ⟨hs.length_eq,hg,congrArg Prod.snd he⟩
    · intro a ha b hb he
      obtain ⟨ha,hφa⟩ := mem_filter.mp ha
      obtain ⟨hb,hφb⟩ := mem_filter.mp hb
      have hfirst := congrArg Prod.fst (hφa.trans hφb.symm)
      exact Prod.ext hfirst
        (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he)
  have hEcard : E.card = ∑ x ∈ X, (Y.filter (R x)).card := by
    simp only [E, card_eq_sum_ones, sum_filter, sum_product]
  refine ⟨w,X,Y,R,rfl,hY,hp.trans ?_,fun _ _ h ↦ h⟩
  calc
    _ = ∑ e ∈ E, ((P w).filter (fun p ↦ φ p = e)).card := card_eq_sum_card_fiberwise hE
    _ ≤ ∑ _e ∈ E, B := sum_le_sum (fun e _ ↦ hthin e)
    _ = _ := by simp [hEcard, Nat.mul_comm]

/-- From mass `Δ*N/C` upon a right support of size at most `N`, retain a left
reservoir of size at least `Δ/(2C)` with all right degrees at least `N/(2C)`. -/
theorem exists_trim_left (R : V → V → Prop) (X Y : Finset V) {Δ N C : ℕ}
    (hN : 0 < N) (hX : X.card ≤ Δ) (hY : Y.card ≤ N)
    (hm : Δ*N ≤ C * ∑ x ∈ X, (Y.filter (R x)).card) :
    ∃ X' : Finset V, X' ⊆ X ∧ Δ ≤ (2*C) * X'.card ∧
      ∀ x ∈ X', N ≤ (2*C) * (Y.filter (R x)).card := by
  let deg (x : V) := (Y.filter (R x)).card
  let good (x : V) := N ≤ (2*C) * deg x
  let A := X.filter good
  let B := X.filter (fun x ↦ ¬ good x)
  have hA : (2*C) * ∑ x ∈ A, deg x ≤ (2*C) * A.card * N := calc
    _ ≤ (2*C) * ∑ _x ∈ A, N := Nat.mul_le_mul_left _ (sum_le_sum
      (fun _ _ ↦ (card_le_card (filter_subset _ _)).trans hY))
    _ = _ := by simp [Nat.mul_assoc]
  have hB : (2*C) * ∑ x ∈ B, deg x ≤ Δ*N := calc
    _ = ∑ x ∈ B, (2*C) * deg x := mul_sum ..
    _ ≤ ∑ _x ∈ B, N := sum_le_sum fun x hx ↦ le_of_not_ge (mem_filter.mp hx).2
    _ = B.card * N := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans hX)
  have hsplit : (2*C) * ∑ x ∈ X, deg x =
      ((2*C) * ∑ x ∈ A, deg x) + (2*C) * ∑ x ∈ B, deg x := by
    rw [← Nat.mul_add]
    exact congrArg (fun n : ℕ ↦ (2*C)*n) (sum_filter_add_sum_filter_not X good deg).symm
  have htwice := Nat.mul_le_mul_left 2 hm
  rw [← Nat.mul_assoc 2 C (∑ x ∈ X, deg x), hsplit,
    show 2 * (Δ*N) = Δ*N + Δ*N by ring] at htwice
  refine ⟨A,filter_subset _ _,Nat.le_of_mul_le_mul_right ?_ hN,fun _ hx ↦ (mem_filter.mp hx).2⟩
  omega

/-- Composes the pivot count, left trimming, and local pinning. The threshold
`cut` is imposed on the full admissible endpoint fibre of each input path.
The resulting relation is ready for the shrub factory and also carries the
interior-avoidance oracle for the final lifting step. -/
theorem exists_of_many_critical {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {Good : ℕ → V → List V → Prop} {j Δ B C m cut M Wmax : ℕ}
    (hj : 0 < j) (hΔ₀ : 0 < Δ) (hΔ : ∀ v, G.degree v ≤ Δ)
    (hcap : ∀ k, 0 < k → k < j+1 → ∀ x y, (CriticalFamily.fibre Good k x y).card ≤ B)
    (F : Finset (V × V × List V)) (hF : F.Nonempty)
    (hcritical : ∀ p ∈ F, CriticalFamily.Admissible G Good (j+1) p.1 (p.2.1 :: p.2.2) ∧
      cut < (CriticalFamily.fibre (CriticalFamily.Admissible G Good) (j+1)
        p.1 (p.2.2.getLastD p.2.1)).card)
    (hmass : Fintype.card V * m ≤ F.card) (hscale : Δ^(j+1) ≤ C*m)
    (hM : M ≤ cut) (hW : Wmax * j * B^2 ≤ cut) :
    ∃ w : V, ∃ X Y : Finset V, ∃ R : V → V → Prop,
      X ⊆ G.neighborFinset w ∧ Δ ≤ (2*(C*B)) * X.card ∧ Y.card ≤ Δ^j ∧
      (∀ x ∈ X, Δ^j ≤ (2*(C*B)) * (Y.filter (R x)).card) ∧
      (∀ x y, R x y → ∃ P : Finset (List V), M ≤ P.card ∧
        (∀ p ∈ P, PathFrom G x (j+1) p ∧ p.getLastD x = y) ∧
        (∀ W : Finset V, W.card ≤ Wmax → ∃ p ∈ P, Disjoint (CriticalFamily.interior p) W)) := by
  have hdata (p : V × V × List V) (hp : p ∈ F) :
      G.Adj p.1 p.2.1 ∧ PathFrom G p.2.1 j p.2.2 ∧ Good j p.2.1 p.2.2 := by
    obtain ⟨hpath,hsub⟩ := (hcritical p hp).1
    obtain ⟨ha,_,hs⟩ := PathFrom.cons_iff.mp hpath
    have hg := hsub [p.2.1] p.2.2 [] (by simp)
    have heq := hs.length_eq
    refine ⟨ha,hs,?_⟩
    simpa only [hs.length_eq, List.getLastD_cons, List.getLastD_nil] using hg (by omega) (by omega)
  obtain ⟨w,X₀,Y,R,rfl,hY,hm,hlink⟩ := exists_pivot hΔ F hF hdata hmass
    (hcap j hj (Nat.lt_succ_self _))
  have htrim : Δ*(Δ^j) ≤ (C*B) * ∑ x ∈ G.neighborFinset w, (Y.filter (R x)).card := calc
    _ = Δ^(j+1) := (pow_succ' _ _).symm
    _ ≤ C*m := hscale
    _ ≤ C*(B * ∑ x ∈ G.neighborFinset w, (Y.filter (R x)).card) := Nat.mul_le_mul_left _ hm
    _ = _ := (Nat.mul_assoc _ _ _).symm
  obtain ⟨X,hX,hsize,hmin⟩ := exists_trim_left R (G.neighborFinset w) Y
    (Nat.pow_pos hΔ₀) ((G.card_neighborFinset_eq_degree w).le.trans (hΔ w)) hY htrim
  refine ⟨w,X,Y,R,hX,hsize,hY,hmin,?_⟩
  intro x y hr
  obtain ⟨q,hq,he⟩ := hlink x y hr
  let P := CriticalFamily.fibre (CriticalFamily.Admissible G Good) (j+1) x y
  have hc : cut < P.card := by simpa only [P, ← he] using (hcritical (x,w,q) hq).2
  have hP (p : List V) (hp : p ∈ P) :
      CriticalFamily.Admissible G Good (j+1) x p ∧ p.getLastD x = y :=
    (CriticalFamily.mem_fibre.mp hp).2
  refine ⟨P,hM.trans hc.le,fun p hp ↦ ⟨(hP p hp).1.1,(hP p hp).2⟩,?_⟩
  intro W hW'
  apply CriticalFamily.exists_avoiding_of_large_fibre hP hcap W
  rw [Nat.add_sub_cancel]
  exact (((Nat.mul_le_mul_right (B^2) (Nat.mul_le_mul_right j hW')).trans hW).trans_lt hc)


end BadRelation

end Apex
