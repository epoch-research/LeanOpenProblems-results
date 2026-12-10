import Submission.Scratch7Core.ConnectedSelection7
import Mathlib

/-!
# Finitely many active incidence components

A countable Borel family of finite marked supports gives a Borel connectivity
relation, with no dummy singleton components. Positive line-clock rate yields
a linear number of partners of each fixed active label in a common linearly
bounded roster. This suffices for finitely many components, WITHOUT requiring
a threshold uniformly valid for all the lines at once.
-/

open Set MeasureTheory Filter Relation
open scoped BigOperators Topology
namespace Erdos101.ComponentSelection

variable {Ω : Type*} [MeasurableSpace Ω]

namespace Connectivity

/-- Existence of a nonempty path with `n+1` successive coedge steps. -/
private def steps (r : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | 0, a, b => r a b
  | n+1, a, b => ∃ k, steps r n a k ∧ r k b

private theorem transGen_iff {r : ℕ → ℕ → Prop} {a b} :
    TransGen r a b ↔ ∃ n, steps r n a b := by
  constructor
  · intro h
    induction h with
    | single h => exact ⟨0,h⟩
    | tail _ h ih => rcases ih with ⟨n,hn⟩; exact ⟨n+1,_,hn,h⟩
  · rintro ⟨n,hn⟩
    induction n generalizing b with
    | zero => exact .single hn
    | succ n ih => rcases hn with ⟨k,hk,hb⟩; exact .tail (ih hk) hb

/-- The partial equivalence relation is generated using at least one step:
a label is active iff it belongs to some actual marked support. -/
def make (adj : Ω → ℕ → ℕ → Prop) (hm : ∀ i j, MeasurableSet {x | adj x i j})
    (hsym : ∀ x i j, adj x i j → adj x j i) : RelField Ω where
  rel x := TransGen (adj x)
  measurable_rel a b := by
    have h (n a b : ℕ) : Measurable fun x => steps (adj x) n a b := by
      induction n generalizing a b with
      | zero => exact measurableSet_setOfPred.mp (hm a b)
      | succ n ih => exact Measurable.exists fun k => (ih a k).and (measurableSet_setOfPred.mp (hm k b))
    simpa only [transGen_iff] using (Measurable.exists (fun n => h n a b)).setOf
  symm {x i j} h := by
    induction h with
    | single h => exact .single (hsym _ _ _ h)
    | tail _ h ih => exact .head (hsym _ _ _ h) ih
  trans ha hb := ha.trans hb

/-- Co-membership in an actual active finite event. -/
def sibling {K J : Type*} (E : Ω → J → Prop) (edge : Ω → J → K → ℕ) (w : Ω) (i j : ℕ) : Prop :=
  ∃ e, E w e ∧ (∃ k, edge w e k = i) ∧ ∃ l, edge w e l = j

/-- Connectivity of a measurably enumerated, possibly infinite event roster. -/
def rowGraph {K J : Type*} [Countable K] [Countable J]
    (E : Ω → J → Prop) (edge : Ω → J → K → ℕ) (hE : ∀ e, MeasurableSet {x | E x e})
    (hedge : ∀ e k, Measurable (fun w => edge w e k)) : RelField Ω :=
  make (sibling E edge) (by
    intro i j
    exact (Measurable.exists (fun e => (measurableSet_setOfPred.mp (hE e)).and
      ((Measurable.exists (fun k => (measurableSet_setOfPred.mp
        (measurableSet_eq_fun (hedge e k) measurable_const)))).and
       (Measurable.exists (fun k => measurableSet_setOfPred.mp
        (measurableSet_eq_fun (hedge e k) measurable_const)))))).setOf)
    (fun _ _ _ ⟨e,he,hi,hj⟩ => ⟨e,he,hj,hi⟩)

theorem rowGraph_active {K J : Type*} [Countable K] [Countable J]
    {E : Ω → J → Prop} {edge : Ω → J → K → ℕ} (hE hedge) (w : Ω) (i : ℕ) :
    i ∈ (rowGraph E edge hE hedge).active w ↔ ∃ e, E w e ∧ ∃ k, edge w e k = i := by
  change TransGen (sibling E edge w) i i ↔ _
  constructor
  · rintro h
    obtain ⟨_,⟨e,he,hi,_⟩,_⟩ := TransGen.head'_iff.mp h
    exact ⟨e,he,hi⟩
  · rintro ⟨e,he,hi⟩
    exact .single ⟨e,he,hi,hi⟩

theorem related_slots {K J : Type*} [Countable K] [Countable J]
    {E : Ω → J → Prop} {edge : Ω → J → K → ℕ} (hE hedge) {w : Ω} {e : J} (he : E w e) (k l : K) :
    (rowGraph E edge hE hedge).rel w (edge w e k) (edge w e l) :=
  TransGen.single ⟨e,he,⟨k,rfl⟩,⟨l,rfl⟩⟩
/-- Ambient label equivalence transporting all actual coedges also transports
the partial equivalence relation, including all active components. -/
theorem transport_of_sibling_iff {K J K' J' : Type*} [Countable K] [Countable J]
    [Countable K'] [Countable J'] {Ω' : Type*} [MeasurableSpace Ω']
    {E : Ω → J → Prop} {edge : Ω → J → K → ℕ} (hE hedge)
    {E' : Ω' → J' → Prop} {edge' : Ω' → J' → K' → ℕ} (hE' hedge')
    (w : Ω) (w' : Ω') (e : ℕ ≃ ℕ)
    (hs : ∀ i j, sibling E' edge' w' (e i) (e j) ↔ sibling E edge w i j) :
    (rowGraph E edge hE hedge).Transport (rowGraph E' edge' hE' hedge') w w' e := by
  apply RelField.Transport.of_equiv e
  intro i j
  constructor
  · intro h
    have H : ∀ a b, sibling E' edge' w' a b → sibling E edge w (e.symm a) (e.symm b) := by
      intro a b hab
      exact (hs _ _).mp (by simpa using hab)
    exact e.symm_apply_apply i ▸ e.symm_apply_apply j ▸ (TransGen.lift e.symm H _ _ h)
  · exact TransGen.lift e (fun i j => (hs i j).2) _ _

omit [MeasurableSpace Ω] in
/-- Ordered quartets are enough to verify the coedge equivalence; the two
enumerations need agree only on the active event names. -/
theorem sibling_iff_of_event_maps {K J K' : Type*} {Ω' : Type*}
    {E : Ω → J → Prop} {edge : Ω → J → K → ℕ}
    {E' : Ω' → K' → Prop} {edge' : Ω' → K' → K → ℕ}
    (w : Ω) (w' : Ω') (e : ℕ ≃ ℕ) (u : J → K')
    (hmap : MapsTo u {a | E w a} {b | E' w' b})
    (hsur : SurjOn u {a | E w a} {b | E' w' b})
    (hslot : ∀ a, E w a → ∀ k, edge' w' (u a) k = e (edge w a k))
    (i j : ℕ) : sibling E' edge' w' (e i) (e j) ↔ sibling E edge w i j := by
  constructor
  · rintro ⟨b,hb,⟨k,hk⟩,l,hl⟩
    obtain ⟨a,ha,rfl⟩ := hsur hb
    exact ⟨a,ha,⟨k,e.injective ((hslot a ha k).symm.trans hk)⟩,
      l,e.injective ((hslot a ha l).symm.trans hl)⟩
  · rintro ⟨a,ha,⟨k,rfl⟩,l,rfl⟩
    exact ⟨u a,hmap ha,⟨k,hslot a ha k⟩,l,hslot a ha l⟩

/-- When selecting a component, its particular event mark may be any one
true slot. Selection keeps EVERY event incident to ANY selected true label;
it does not reduce its clock rate. -/
theorem select_slot_iff {K J : Type*} [Countable K] [Countable J]
    {E : Ω → J → Prop} {edge : Ω → J → K → ℕ} (hE hedge) {w : Ω} {e : J}
    (he : E w e) (r : ℕ) (k l : K) :
    (rowGraph E edge hE hedge).rel w (edge w e k) r ↔
    (rowGraph E edge hE hedge).rel w (edge w e l) r :=
  ⟨fun h => (rowGraph E edge hE hedge).trans (related_slots hE hedge he l k) h,
    fun h => (rowGraph E edge hE hedge).trans (related_slots hE hedge he k l) h⟩

end Connectivity

namespace RelField
variable (R : RelField Ω)

open Classical in
/-- If every component has positive linear load `c` in rosters of total load
at most `C`, there are at most `C/c` components. Eventuality may depend on
the named representative; no uniform assertion over infinitely many names. -/
theorem finite_components (w : Ω) (S : ℕ → Finset ℕ) {c C : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ n in atTop, ((S n).card : ℝ) ≤ C * n)
    (hr : ∀ i ∈ R.active w, ∀ᶠ n in atTop, c * n ≤
      (((S n).filter (fun j => R.rel w i j)).card : ℝ)) :
    (R.reps.fiber w).Finite ∧ (R.reps.fiber w).ncard * c ≤ C := by
  have all' (W : Finset ℕ) (hW : (W : Set ℕ) ⊆ R.reps.fiber w) :
      (W.card : ℝ) * c ≤ C := by
    have h := (W.eventually_all).mpr fun i hi => hr i (hW hi).1
    obtain ⟨n,hn,htop,hbot⟩ := ((eventually_gt_atTop 0).and (hS.and h)).exists
    let A (i : ℕ) := (S n).filter (fun j => R.rel w i j)
    have h1 : (W : Set ℕ).PairwiseDisjoint A := by
      intro i hi j hj hij
      apply Finset.disjoint_left.mpr
      intro a hia hja
      have : R.rel w i j := R.trans (Finset.mem_filter.mp hia).2 (R.symm (Finset.mem_filter.mp hja).2)
      exact hij <| le_antisymm ((hW hi).2 _ this) ((hW hj).2 _ (R.symm this))
    have h2 : W.biUnion A ⊆ S n := fun x hx => by
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hi).1
    have b : (W.card * c) * n ≤ C * n := calc
      _ = ∑ _i ∈ W, c * n := by simp; ring
      _ ≤ ∑ i ∈ W, ((A i).card : ℝ) := Finset.sum_le_sum fun i hi => hbot i hi
      _ = ((W.biUnion A).card : ℝ) := by rw [Finset.card_biUnion h1]; norm_cast
      _ ≤ ((S n).card : ℝ) := by exact_mod_cast Finset.card_le_card h2
      _ ≤ _ := htop
    exact le_of_mul_le_mul_right b (Nat.cast_pos.mpr hn)
  have fin : (R.reps.fiber w).Finite := by
    by_contra hi
    obtain ⟨k,hk⟩ := exists_nat_gt (C / c)
    obtain ⟨s,hs,hsk⟩ := Set.Infinite.exists_subset_card_eq hi k
    have h := all' s hs
    rw [hsk] at h
    exact ((div_lt_iff₀ hc).mp hk).not_ge h
  refine ⟨fin,?_⟩
  simpa only [Set.ncard_eq_toFinset_card _ fin] using all' fin.toFinset (by simp)

/-- An even simpler criterion if a finite ruler has already been built:
every named line is related to a seed (the input follows by induction on a
ruler tree), so the number of components never exceeds the number of seeds. -/
theorem finite_components_of_seed (w : Ω) (S : Finset ℕ)
    (hS : ∀ i ∈ R.active w, ∃ j ∈ S, R.rel w i j) :
    (R.reps.fiber w).Finite ∧ (R.reps.fiber w).ncard ≤ S.card := by
  classical
  have incl : R.reps.fiber w ⊆ ↑(S.image (R.least w)) := by
    intro i hi
    obtain ⟨j,hj,hr⟩ := hS i hi.1
    exact Finset.mem_image.mpr ⟨j,hj,(R.least_eq_of_rel (R.symm hr)).trans (R.least_eq_self hi)⟩
  exact ⟨(S.image (R.least w)).finite_toSet.subset incl,
    (Set.ncard_le_ncard incl).trans (by simpa only [Set.ncard_coe_finset] using Finset.card_image_le (f := R.least w) (s := S))⟩

/-- A nonempty event or a single active label suffices for the sampler's
nonempty-fiber condition. -/
theorem reps_nonempty_of_active {w : Ω} (h : (R.active w).Nonempty) :
    (R.reps.fiber w).Nonempty := ⟨_, R.least_mem h.choose_spec⟩

end RelField

namespace Connectivity
variable {J : Type*} [Countable J]

/-- Coefficients of any lines meeting in the time window `[0,n]` are linked
by an explicit intercept estimate. -/
theorem intercept_bound {m m' b b' t y M n : ℝ} (hm : |m| ≤ M) (hm' : |m'| ≤ M)
    (ht : 0 ≤ t) (ht' : t ≤ n) (hb : |b| ≤ n) (h : m*t+b=y) (h' : m'*t+b'=y) :
    |b'| ≤ (1 + 2*M)*n := by
  have e : b' = b+(m-m')*t := by linarith only [h,h', sub_mul m m' t]
  calc |b'| = |b+(m-m')*t| := congrArg abs e
    _ ≤ |b|+|(m-m')*t| := abs_add_le _ _
    _ ≤ n+(M+M)*n := by
      rw [abs_mul, abs_of_nonneg ht]
      exact add_le_add hb (mul_le_mul ((abs_sub _ _).trans (add_le_add hm hm')) ht' ht
        (add_nonneg ((abs_nonneg m).trans hm) ((abs_nonneg m).trans hm)))
    _ = _ := by ring

/-- The finite-component criterion applied to actual four-slot line-clock
events: `D` is a common finite roster on slabs enlarged by `1+2M`, `H i n`
is the finite list of retained events on `i` in a positive-time interval.
Different labels need NOT acquire their asymptotic rate uniformly. -/
theorem good_of_four_clock {E : Ω → J → Prop} {edge : Ω → J → Fin 4 → ℕ}
    (hE hedge) (w : Ω) (m b : ℕ → ℝ) (t y : J → ℝ) (H : ℕ → ℕ → Finset J)
    (D : ℕ → Finset ℕ) {c C M : ℝ} (hc : 0 < c)
    (hdraw : ∀ e, E w e → ∀ k, m (edge w e k)*t e + b (edge w e k) = y e)
    (hm : ∀ e, E w e → ∀ k, |m (edge w e k)| ≤ M)
    (hne : ∀ e, E w e → edge w e 0 ≠ edge w e 1)
    (hpair : ∀ e f, E w e → E w f → ∀ i ∈ range (edge w e), i ∈ range (edge w f) →
      ∀ j ∈ range (edge w e), j ∈ range (edge w f) → i ≠ j → e = f)
    (hH : ∀ i n, ∀ e ∈ H i n, E w e ∧ i ∈ range (edge w e) ∧ 0 ≤ t e ∧ t e ≤ n)
    (hr : ∀ i ∈ (rowGraph E edge hE hedge).active w, ∀ᶠ n in atTop,
      c * n ≤ ((H i n).card : ℝ)) (hD : ∀ᶠ n in atTop, ((D n).card : ℝ) ≤ C*n)
    (hband : ∀ (n i : ℕ), i ∈ (rowGraph E edge hE hedge).active w → |b i| ≤ (1+2*M)*n → i ∈ D n)
    (hex : ∃ e, E w e) :
    (rowGraph E edge hE hedge).reps.Good w ∧
      ((rowGraph E edge hE hedge).reps.fiber w).ncard * c ≤ C := by
  classical
  let R := rowGraph E edge hE hedge
  have loads (i : ℕ) (hi : i ∈ R.active w) :
      ∀ᶠ n in atTop, c * n ≤ (((D n).filter (fun j => R.rel w i j)).card : ℝ) := by
    filter_upwards [hr i hi, eventually_ge_atTop (⌈|b i|⌉₊)] with n hrate hn
    have hb : |b i| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
    apply hrate.trans
    exact_mod_cast (show (H i n).card ≤ ((D n).filter (fun j => R.rel w i j)).card from by
      let j (e : J) := if edge w e 0 = i then edge w e 1 else edge w e 0
      have aux (e : J) (he : e ∈ H i n) : j e ∈ range (edge w e) ∧ i ≠ j e := by
        obtain ⟨hact,_⟩ := hH i n e he
        dsimp [j]
        split_ifs with hz
        · exact ⟨mem_range_self _,hz ▸ hne e hact⟩
        · exact ⟨mem_range_self _,Ne.symm hz⟩
      apply Finset.card_le_card_of_injOn j
      · intro e he
        obtain ⟨hact,⟨k,hk⟩,ht,ht'⟩ := hH i n e he
        obtain ⟨l,hl⟩ := (aux e he).1
        have rel : R.rel w i (j e) := by rw [←hk, ←hl]; exact related_slots hE hedge hact k l
        refine Finset.mem_filter.mpr ⟨hband _ _ (R.active_right rel) ?_,rel⟩
        rw [←hk] at hb
        rw [←hl]
        exact intercept_bound (hm _ hact k) (hm _ hact l) ht ht' hb (hdraw _ hact k) (hdraw _ hact l)
      · intro e he f hf h
        obtain ⟨ea,ei,_⟩ := hH i n e he
        obtain ⟨fa,fi,_⟩ := hH i n f hf
        exact hpair e f ea fa i ei fi (j e) (aux e he).1 (h ▸ (aux f hf).1) (aux e he).2)
  obtain ⟨hfin,hbound⟩ := R.finite_components w D hc hD loads
  obtain ⟨e,he⟩ := hex
  exact ⟨⟨hfin, R.reps_nonempty_of_active
    ⟨edge w e 0,(rowGraph_active hE hedge w _).mpr ⟨e,he,⟨0,rfl⟩⟩⟩⟩,hbound⟩

end Connectivity
end Erdos101.ComponentSelection
