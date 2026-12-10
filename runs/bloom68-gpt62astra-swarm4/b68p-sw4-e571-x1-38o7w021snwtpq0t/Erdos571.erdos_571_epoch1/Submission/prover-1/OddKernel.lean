import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-!
# A finite kernel for the first half of an odd path transition

Work in a fixed host `G`. A row of `Rows G s h rich` is **one** oriented path,
encoded by its stem `(w,a)` and its whole length-`h` suffix. With `s = .one`
the suffix starts at `w`; with `s = .two` it starts at the next vertex `v`.
Thus `i = s.extra + 1`, `j = s.extra + h + 1`. Only the witnesses have to
be clean; `rich` (e.g. admitting C disjoint lifts in G) is not restricted to them.

`Rows.kernel` gives a dense actual edge subgraph and `Reservoir`s. A reservoir
has both a scale lower bound and a positive fraction of the full simple-path
sphere (`Reservoir.fraction_in_gamma`), and has high red degree there
(`Reservoir.red_degree_in_gamma` uses the small sphere). `Rows.two_edge_bounds`
specializes the bounded kernel to two-edge paths, and `Rows.select_groups` is
an optional mixed-child selection step.

All density statements use natural reciprocal denominators. The constants
never inspect `rich`. There is no hypothesis about densities at individual
stems or about intersections of neighborhoods.
-/

namespace Erdos571.OddKernel
open Finset
noncomputable section

/-! ## Two finite counting tools -/

private theorem scaled_fibers {α β : Type*} [DecidableEq β] (X : Finset α) (Y : Finset β) (f : α → β)
    {D q : ℕ} (maps : ∀ x ∈ X, f x ∈ Y)
    (cap : ∀ y ∈ Y, D * #(X.filter fun x ↦ f x = y) ≤ q) : D * #X ≤ #Y * q := by
  calc
    D * #X = ∑ y ∈ Y, D * #(X.filter fun x ↦ f x = y) := by
      rw [← mul_sum, ← card_eq_sum_card_fiberwise maps]
    _ ≤ ∑ _y ∈ Y, q := sum_le_sum cap
    _ = _ := by simp

/-- If a deleted part costs at most half the target scale, density in the
complement loses at most a factor two. The multiplier `c` avoids Nat division. -/
private theorem half_mass {scale D c total keep drop : ℕ} (hc : 0 < c)
    (mass : scale ≤ D * total) (split : keep + drop = total)
    (cost : (2*D*c) * drop ≤ c * scale) : scale ≤ 2*D * keep := by
  have hc' : c * (2*D*drop) ≤ c * scale := by simpa only [mul_left_comm, mul_assoc, mul_comm] using cost
  have := Nat.le_of_mul_le_mul_left hc' hc
  rw [← split, mul_add] at mass
  nlinarith only [mass, this]

/-- Number of large-degree left samples sufficient to retain `m`. Here the
right universe is bounded by `H * scale` and each left sample sees at least
`scale / L` in cross-multiplied form. -/
def samples (m H L : ℕ) : ℕ := 2 * (m+1) * H * L

/-- Common right neighbors of a finite set, in the given universe. -/
def commonSet {α β : Type*} (R : Finset β) (rel : α → β → Prop)
    [∀ a b, Decidable (rel a b)] (S : Finset α) := R.filter fun b ↦ ∀ x ∈ S, rel x b

theorem commonSet_subset {α β : Type*} (R : Finset β) (rel : α → β → Prop)
    [∀ a b, Decidable (rel a b)] (S : Finset α) : commonSet R rel S ⊆ R := filter_subset _ _

theorem mem_commonSet {α β : Type*} {R : Finset β} {rel : α → β → Prop}
    [∀ a b, Decidable (rel a b)] {S : Finset α} {b : β} :
    b ∈ commonSet R rel S ↔ b ∈ R ∧ ∀ x ∈ S, rel x b := mem_filter

/-- The bounded-sample version of the Jensen step. Only **some** `m`-set
is asserted to have a positive fraction of *all* right rows. -/
theorem common_fraction {α β : Type*} (X : Finset α) (R : Finset β) (rel : α → β → Prop)
    [∀ a b, Decidable (rel a b)] {m H L scale : ℕ} (hH : 0 < H) (hL : 0 < L) (hx : #X = samples m H L)
    (hR : #R ≤ H * scale) (deg : ∀ x ∈ X, scale ≤ L * #(R.filter (rel x))) :
    ∃ S ⊆ X, #S = m ∧ scale ≤ (2 * L * (#X).choose m) * #(commonSet R rel S) := by
  classical
  let below := fun b ↦ X.bipartiteBelow rel b
  let high := R.filter (fun b ↦ m ≤ #(below b))
  let common := fun (S : Finset α) ↦ R.filter (fun b ↦ ∀ x ∈ S, rel x b)
  have tot : #X * scale ≤ L * ∑ b ∈ R, #(below b) := calc
    _ = ∑ _x ∈ X, scale := by simp
    _ ≤ ∑ x ∈ X, L * #(R.bipartiteAbove rel x) := sum_le_sum deg
    _ = _ := by rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  have le (b) (hb : b ∈ R) : #(below b) ≤ m + if b ∈ high then #X else 0 := by
    by_cases h : m ≤ #(below b)
    · simp only [high, mem_filter, hb, h, and_self, if_true]
      exact (card_le_card (filter_subset _ X)).trans (Nat.le_add_left ..)
    · simp [high, hb, h, (not_le.mp h).le]
  have hsum : (∑ b ∈ R, #(below b)) ≤ #R * m + #high * #X := calc
    _ ≤ ∑ b ∈ R, (m + if b ∈ high then #X else 0) := sum_le_sum le
    _ = _ := by
      have sub : high ⊆ R := filter_subset _ _
      rw [sum_add_distrib, sum_ite_mem, inter_eq_right.mpr sub]; simp
  have hsmall : 2*L*(#R*m) ≤ #X*scale := calc
    _ ≤ 2*L*((H*scale)*(m+1)) := by gcongr; omega
    _ = _ := by rw [hx]; unfold samples; ring
  have hboth := tot.trans (Nat.mul_le_mul_left L hsum)
  have hX : 0 < #X := by rw [hx]; dsimp [samples]; positivity
  have hhigh : scale ≤ 2 * L * #high := by
    apply Nat.le_of_mul_le_mul_left (c := #X) _ hX
    nlinarith only [hsmall, hboth]
  have hmX : m ≤ #X := by
    rw [hx]; exact (show m ≤ 2*(m+1) by omega).trans
      ((Nat.le_mul_of_pos_right _ hH).trans (Nat.le_mul_of_pos_right _ hL))
  obtain ⟨S, hS, best⟩ := exists_max_image (X.powersetCard m) (fun S ↦ #(common S))
    (powersetCard_nonempty.mpr hmX)
  have cover : high ⊆ (X.powersetCard m).biUnion common := by
    intro b hb
    obtain ⟨hbR, hbdeg⟩ := mem_filter.mp hb
    obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hbdeg
    exact mem_biUnion.mpr ⟨T, mem_powersetCard.mpr ⟨hT.trans (filter_subset _ _), hc⟩,
      mem_filter.mpr ⟨hbR, fun x hx ↦ ((mem_bipartiteBelow rel).mp (hT hx)).2⟩⟩
  have hc := (card_le_card cover).trans (card_biUnion_le_card_mul _ common _ best)
  rw [card_powersetCard] at hc
  exact ⟨S, (mem_powersetCard.mp hS).1, (mem_powersetCard.mp hS).2,
    (hhigh.trans (Nat.mul_le_mul_left (2*L) hc)).trans_eq (mul_assoc ..).symm⟩

/-! ## Row encoding and primitive counting hypotheses -/

inductive Split where
  | one | two
  deriving DecidableEq, Repr

def Split.extra : Split → ℕ | .one => 0 | .two => 1
abbrev Stem (V : Type*) := V × V
abbrev Tail (V : Type*) (h : ℕ) := Fin (h+1) → V
abbrev Label (V : Type*) (h : ℕ) := Stem V × Tail V h

def pivot {V : Type*} {h : ℕ} (r : Tail V h) : V := r 0
def tip {V : Type*} {h : ℕ} (r : Tail V h) : V := r (Fin.last h)
open scoped Classical in
/-- The whole continuation off `w`, including the new pivot for split two. -/
def foot {V : Type*} {h : ℕ} (w : V) (r : Tail V h) : Finset V := (univ.image r).erase w

def Split.At {V : Type*} (s : Split) (G : SimpleGraph V) (w v : V) : Prop :=
  match s with | .one => v = w | .two => G.Adj w v

/-- A finite set of simple path labels, oriented from the `shore` endpoint of
its stem. These local orientation hypotheses suffice; global bipartiteness of
the host is not needed for the counting argument. -/
structure Rows {V : Type*} (G : SimpleGraph V) (s : Split) (h : ℕ) (rich : V → V → Prop) where
  shore : Finset V
  paths : Finset (Label V h)
  oriented : ∀ p ∈ paths, p.1.1 ∉ shore ∧ p.1.2 ∈ shore
  stem_adj : ∀ p ∈ paths, G.Adj p.1.1 p.1.2
  split_at : ∀ p ∈ paths, s.At G p.1.1 (pivot p.2)
  tail_adj : ∀ p ∈ paths, ∀ k : Fin h, G.Adj (p.2 k.castSucc) (p.2 k.succ)
  tail_inj : ∀ p ∈ paths, Function.Injective p.2
  off_rep : ∀ p ∈ paths, ∀ k, p.2 k ≠ p.1.2
  off_hub : ∀ p ∈ paths, ∀ k, s = .two ∨ k.val ≠ 0 → p.2 k ≠ p.1.1
  red : ∀ p ∈ paths, rich p.1.2 (tip p.2)

variable {V : Type*} {G : SimpleGraph V} {s : Split} {h : ℕ} {rich : V → V → Prop}
namespace Rows
variable (I : Rows G s h rich)

open scoped Classical in
def stems : Finset (Stem V) := I.paths.image Prod.fst
open scoped Classical in
def tails : Finset (Tail V h) := I.paths.image Prod.snd
open scoped Classical in
def tailsAt (v : V) := I.tails.filter (fun r ↦ pivot r = v)
open scoped Classical in
def prefixes (v : V) := (I.paths.filter (fun p ↦ pivot p.2 = v)).image Prod.fst
open scoped Classical in
def smallEnds (v : V) := (I.prefixes v).image Prod.snd
open scoped Classical in
def largeEnds (v : V) := (I.tailsAt v).image tip
open scoped Classical in
def atHub (w : V) := (I.paths.filter (fun p ↦ p.1.1 = w)).image Prod.snd
open scoped Classical in
/-- Red degree is tested in the **original split witness** relation, not in
an assumed oracle of eligible choices and not recursively in the pruned rows. -/
def choices (v y : V) :=
  (I.paths.filter (fun p ↦ pivot p.2 = v ∧ tip p.2 = y)).image (fun p ↦ p.1.2)

theorem choices_spec {v y a : V} (ha : a ∈ I.choices v y) : a ∈ I.smallEnds v ∧ rich a y := by
  classical
  obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
  obtain ⟨hp, hv, hy⟩ := mem_filter.mp hp
  exact ⟨mem_image_of_mem Prod.snd (mem_image_of_mem Prod.fst (mem_filter.mpr ⟨hp, hv⟩)), hy ▸ I.red p hp⟩

/-- The potentially smaller cleaned projection on the long side of the split.
`largeEnds_sub_gamma` later puts all of it in the ambient simple-path sphere. -/
theorem mem_largeEnds {v y : V} : y ∈ I.largeEnds v ↔ ∃ r ∈ I.tails, pivot r = v ∧ tip r = y := by
  classical
  simp [largeEnds, tailsAt, and_assoc]

theorem mem_atHub {w : V} {r : Tail V h} : r ∈ I.atHub w ↔ ∃ a, ((w,a),r) ∈ I.paths := by
  classical
  constructor
  · intro hr
    obtain ⟨⟨⟨w',a⟩,r'⟩, hp, eq⟩ := mem_image.mp hr
    obtain ⟨hp, eq'⟩ := mem_filter.mp hp
    exact ⟨a, eq' ▸ eq ▸ hp⟩
  · rintro ⟨a, ha⟩; exact mem_image.mpr ⟨((w,a),r), mem_filter.mpr ⟨ha, rfl⟩, rfl⟩

end Rows

open scoped Classical in
/-- Primitive upper bounds for projections of the witness table. The other
prefix bound (at most `(K*d)^i` in total per pivot) follows from host degrees.
`hit` counts suffix labels at one hub, not all witnesses through a vertex. -/
structure Bounds [Fintype V] (I : Rows G s h rich) (K d Mi Mh B : ℕ) : Prop where
  degree : ∀ w, G.degree w ≤ K*d
  prefix_mult : ∀ v a, #((I.prefixes v).filter fun e ↦ e.2 = a) ≤ Mi
  tail_cap : ∀ v, #(I.tailsAt v) ≤ (K*d)^h
  tail_mult : ∀ v y, #((I.tailsAt v).filter fun r ↦ tip r = y) ≤ Mh
  hit : ∀ w z, z ≠ w → #((I.atHub w).filter fun r ↦ z ∈ foot w r) ≤ B*d^(s.extra+h-1)

variable [Fintype V]

open scoped Classical in
/-- The ambient `Γ_k(x)`: all endpoints of *simple* length-`k` paths in the
host, not only those that occur among the witnesses. -/
def gamma (G : SimpleGraph V) (k : ℕ) (x : V) : Finset V := univ.filter fun y ↦
  ∃ r : Tail V k, pivot r = x ∧ tip r = y ∧ Function.Injective r ∧ ∀ i : Fin k, G.Adj (r i.castSucc) (r i.succ)

theorem mem_gamma {k : ℕ} {x y : V} : y ∈ gamma G k x ↔ ∃ r : Tail V k, pivot r = x ∧ tip r = y ∧
    Function.Injective r ∧ ∀ i : Fin k, G.Adj (r i.castSucc) (r i.succ) := by simp [gamma]

open scoped Classical in
theorem card_gamma {D : ℕ} (degree : ∀ w, G.degree w ≤ D) (k : ℕ) (x : V) : #(gamma G k x) ≤ D^k := by
  induction k generalizing x with
  | zero =>
    have sub : gamma G 0 x ⊆ {x} := by
      intro y hy; obtain ⟨r, hx, he, _, _⟩ := mem_gamma.mp hy
      exact mem_singleton.mpr (he.symm.trans hx)
    simpa using card_le_card sub
  | succ k ih =>
    have sub : gamma G (k+1) x ⊆ (G.neighborFinset x).biUnion (gamma G k) := by
      intro y hy; obtain ⟨r, hx, he, inj, adj⟩ := mem_gamma.mp hy
      let q : Tail V k := fun i ↦ r i.succ
      refine mem_biUnion.mpr ⟨pivot q, (G.mem_neighborFinset _ _).mpr (hx ▸ adj 0),
        mem_gamma.mpr ⟨q, rfl, he, inj.comp (Fin.succ_injective _), fun i ↦ adj i.succ⟩⟩
    calc
      _ ≤ #(G.neighborFinset x) * D^k := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ fun z _ ↦ ih z)
      _ ≤ D * D^k := Nat.mul_le_mul_right _ (degree x)
      _ = _ := (pow_succ' ..).symm

omit [Fintype V] in
private theorem inj_pair {a b : V} (hab : a ≠ b) : Function.Injective ![a,b] := by
  intro x y eq; fin_cases x <;> fin_cases y <;> simp_all

omit [Fintype V] in
private theorem inj_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Function.Injective ![a,b,c] := by
  intro x y eq; fin_cases x <;> fin_cases y <;> simp_all

open scoped Classical in
theorem gamma_one (x : V) : gamma G 1 x = G.neighborFinset x := by
  ext y; rw [mem_gamma, G.mem_neighborFinset]
  constructor
  · rintro ⟨r, rfl, rfl, _, adj⟩; exact adj 0
  · intro he; refine ⟨![x,y], rfl, rfl, inj_pair he.ne, ?_⟩; intro i; fin_cases i; exact he

namespace Rows
variable (I : Rows G s h rich)

theorem largeEnds_sub_gamma (v : V) : I.largeEnds v ⊆ gamma G h v := by
  classical
  intro y hy
  obtain ⟨r, hr, hv, he⟩ := I.mem_largeEnds.mp hy
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
  exact mem_gamma.mpr ⟨p.2, hv, he, I.tail_inj p hp, I.tail_adj p hp⟩

theorem smallEnds_sub_gamma (v : V) : I.smallEnds v ⊆ gamma G (s.extra+1) v := by
  classical
  intro z hz
  obtain ⟨e, he, rfl⟩ := mem_image.mp hz
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  obtain ⟨hp, eq⟩ := mem_filter.mp hp
  have va : v ≠ p.1.2 := eq ▸ I.off_rep p hp 0
  have wa := I.stem_adj p hp
  have atv : s.At G p.1.1 v := eq ▸ I.split_at p hp
  cases s with
  | one =>
    have hw : v = p.1.1 := atv
    refine mem_gamma.mpr ⟨![v,p.1.2], rfl, rfl, inj_pair va, ?_⟩
    intro i; fin_cases i; exact hw ▸ wa
  | two =>
    have vw : G.Adj v p.1.1 := SimpleGraph.Adj.symm atv
    refine mem_gamma.mpr ⟨![v,p.1.1,p.1.2], rfl, rfl, inj_triple vw.ne va wa.ne, ?_⟩
    intro i; fin_cases i
    · exact vw
    · exact wa
end Rows

open scoped Classical in
/-- Possible pivot locations as viewed from the hub (or vice versa). -/
def Split.locations (s : Split) (G : SimpleGraph V) (w : V) : Finset V :=
  match s with | .one => {w} | .two => G.neighborFinset w

theorem Split.mem_locations {v w : V} : v ∈ s.locations G w ↔ s.At G w v := by
  classical
  cases s <;> simp [Split.locations, Split.At]

omit [Fintype V] in
theorem Split.at_symm {v w : V} (hv : s.At G w v) : s.At G v w := by
  cases s with | one => exact Eq.symm hv | two => exact SimpleGraph.Adj.symm hv

namespace Rows
variable (I : Rows G s h rich) {K d Mi Mh B : ℕ} (bnd : Bounds I K d Mi Mh B)

omit [Fintype V] in
/-- Obtain the host edge and its orientation, even after forgetting the row. -/
theorem stem_spec {e : Stem V} (he : e ∈ I.stems) :
    G.Adj e.1 e.2 ∧ e.1 ∉ I.shore ∧ e.2 ∈ I.shore := by
  classical
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  exact ⟨I.stem_adj p hp, I.oriented p hp⟩

include bnd in
theorem card_locations (w : V) : #(s.locations G w) ≤ (K*d)^s.extra := by
  classical
  cases s with
  | one => simp [Split.locations, Split.extra]
  | two => simpa [Split.locations, Split.extra] using bnd.degree w

include bnd in
open scoped Classical in
private theorem stem_fiber {Q : Finset (Stem V)} (hQ : Q ⊆ I.stems) (w : V) :
    #(Q.filter fun e ↦ e.1 = w) ≤ K*d := by
  apply le_trans _ (bnd.degree w)
  change _ ≤ #(G.neighborFinset w)
  apply card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨he, eq⟩ := mem_filter.mp he
    exact (G.mem_neighborFinset _ _).mpr (eq ▸ (I.stem_spec (hQ he)).1)
  · intro e he e' he' eq
    exact Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) eq

include bnd in
theorem card_stems : #I.stems ≤ Fintype.card V * (K*d) := by
  classical
  simpa [mul_comm] using card_le_mul_card_image_of_maps_to (t := univ) (f := Prod.fst)
    (fun e (_ : e ∈ I.stems) ↦ mem_univ e.1) (K*d) (fun w _ ↦ I.stem_fiber bnd Subset.rfl w)

include bnd in
/-- Per pivot there are at most `(K*d)^i` oriented prefixes, with multiplicity. -/
theorem card_prefixes (v : V) : #(I.prefixes v) ≤ (K*d)^(s.extra+1) := by
  classical
  have maps (e) (he : e ∈ I.prefixes v) : e.1 ∈ s.locations G v := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨hp, eq⟩ := mem_filter.mp hp
    exact Split.mem_locations.mpr (eq ▸ Split.at_symm (I.split_at p hp))
  have sub : I.prefixes v ⊆ I.stems := image_subset_image (filter_subset _ _)
  calc
    _ ≤ (K*d) * #(s.locations G v) := card_le_mul_card_image_of_maps_to maps _ (fun w _ ↦ I.stem_fiber bnd sub w)
    _ ≤ (K*d) * (K*d)^s.extra := Nat.mul_le_mul_left _ (I.card_locations bnd v)
    _ = _ := (pow_succ' ..).symm

include bnd in
theorem card_tails : #I.tails ≤ Fintype.card V * (K*d)^h := by
  classical
  simpa [mul_comm] using card_le_mul_card_image_of_maps_to (t := univ) (f := pivot)
    (fun r (_ : r ∈ I.tails) ↦ mem_univ (pivot r)) ((K*d)^h) (fun v _ ↦ bnd.tail_cap v)

theorem hub_pivot {w : V} {r : Tail V h} (hr : r ∈ I.atHub w) : pivot r ∈ s.locations G w := by
  obtain ⟨a, ha⟩ := I.mem_atHub.mp hr
  exact Split.mem_locations.mpr (I.split_at ((w,a),r) ha)

omit [Fintype V] in
open scoped Classical in
theorem hub_tails (w : V) : I.atHub w ⊆ I.tails := image_subset_image (filter_subset _ _)

include bnd in
theorem card_atHub (w : V) : #(I.atHub w) ≤ (K*d)^(s.extra+h) := by
  classical
  have cap (v : V) (_ : v ∈ s.locations G w) : #((I.atHub w).filter fun r ↦ pivot r = v) ≤ (K*d)^h :=
    (card_le_card (filter_subset_filter _ (I.hub_tails w))).trans (bnd.tail_cap v)
  calc
    _ ≤ (K*d)^h * #(s.locations G w) := card_le_mul_card_image_of_maps_to (fun _ ↦ I.hub_pivot) _ cap
    _ ≤ (K*d)^h * (K*d)^s.extra := Nat.mul_le_mul_left _ (I.card_locations bnd w)
    _ = _ := by rw [pow_add, mul_comm]

/-- The high-small-degree preclean. `θ` is a denominator. -/
def clean (d θ : ℕ) := I.paths.filter (fun p ↦ d^(s.extra+1) ≤ θ * #(I.choices (pivot p.2) (tip p.2)))

open scoped Classical in
/-- Continuation fibers, with the fixed stem removed; forgetting it is lossless. -/
def continuations (P : Finset (Label V h)) (e : Stem V) := (P.filter (fun p ↦ p.1 = e)).image Prod.snd

omit [Fintype V] in
theorem mem_continuations {P : Finset (Label V h)} {e : Stem V} {r : Tail V h} :
    r ∈ continuations P e ↔ (e,r) ∈ P := by
  classical
  constructor
  · intro hr
    obtain ⟨⟨e',r'⟩, hp, eq⟩ := mem_image.mp hr
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    exact he ▸ eq ▸ hp
  · intro hp; exact mem_image.mpr ⟨(e,r), mem_filter.mpr ⟨hp, rfl⟩, rfl⟩

omit [Fintype V] in
open scoped Classical in
theorem card_continuations (P : Finset (Label V h)) (e : Stem V) :
    #(continuations P e) = #(P.filter fun p ↦ p.1 = e) :=
  card_image_of_injOn fun _ hp _ hq eq ↦ Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) eq

omit [Fintype V] in
theorem continuations_sub_hub {P : Finset (Label V h)} (hP : P ⊆ I.paths) (e : Stem V) :
    continuations P e ⊆ I.atHub e.1 := fun _ hr ↦ I.mem_atHub.mpr ⟨e.2, hP (mem_continuations.mp hr)⟩

def highStems (d θ γ : ℕ) := I.stems.filter (fun e ↦ d^(s.extra+h) ≤ γ * #(continuations (I.clean d θ) e))

include bnd in
open scoped Classical in
/-- The unpruned number of labels with a given suffix is controlled by the
*actual number of eligible starts* for its ends and the clean prefix multiplicity. -/
theorem suffix_fiber (r : Tail V h) :
    #(I.paths.filter fun p ↦ p.2 = r) ≤ Mi * #(I.choices (pivot r) (tip r)) := by
  let Q := I.paths.filter (fun p ↦ p.2 = r)
  have maps (p) (hp : p ∈ Q) : p.1.2 ∈ I.choices (pivot r) (tip r) := by
    obtain ⟨hp, hr⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, congrArg pivot hr, congrArg tip hr⟩, rfl⟩
  apply card_le_mul_card_image_of_maps_to maps Mi
  intro a _
  apply le_trans _ (bnd.prefix_mult (pivot r) a)
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨hp, ha⟩ := mem_filter.mp hp
    obtain ⟨hp, hr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, congrArg pivot hr⟩, rfl⟩, ha⟩
  · intro p hp q hq eq
    exact Prod.ext eq ((mem_filter.mp (mem_filter.mp hp).1).2.trans (mem_filter.mp (mem_filter.mp hq).1).2.symm)

end Rows

/-- Denominator for the high degree in the split relation at the pivot. -/
def degreeDen (P Mi K h : ℕ) := 2*P*(Mi*K^h)
/-- Denominator for the number of eligible continuation rows on each retained stem. -/
def stemDen (P K : ℕ) := 4*P*K
/-- Denominator for density of the actual stem edges in units of `n*d`. -/
def edgeDen (P K : ℕ) (s : Split) (h : ℕ) := 4*P*K^(s.extra+h)

namespace Rows
variable (I : Rows G s h rich) {K d Mi Mh B P : ℕ} (bnd : Bounds I K d Mi Mh B)
include bnd

/-- Preclean by fixing the suffix and charging each low-degree endpoint only
`Mi` times per eligible start. In split two the cutoff is on the `d²` scale. -/
theorem preclean_mass (hK : 0 < K) (hi : 0 < Mi)
    (mass : Fintype.card V * d^(s.extra+h+1) ≤ P * #I.paths) :
    Fintype.card V * d^(s.extra+h+1) ≤ 2*P * #(I.clean d (degreeDen P Mi K h)) := by
  classical
  let θ := degreeDen P Mi K h
  let bad := I.paths.filter (fun p ↦ ¬ d^(s.extra+1) ≤ θ * #(I.choices (pivot p.2) (tip p.2)))
  apply half_mass (c := Mi*K^h) (drop := #bad) (by positivity) mass (card_filter_add_card_filter_not _)
  have cap (r : Tail V h) (_ : r ∈ I.tails) : θ * #(bad.filter fun p ↦ p.2 = r) ≤ Mi*d^(s.extra+1) := by
    by_cases hn : (bad.filter fun p ↦ p.2 = r).Nonempty
    · obtain ⟨p, hp⟩ := hn
      obtain ⟨hp, eq⟩ := mem_filter.mp hp
      have low := (mem_filter.mp hp).2
      rw [eq] at low
      have sub := filter_subset_filter (fun p : Label V h ↦ p.2 = r) (show bad ⊆ I.paths from filter_subset _ _)
      calc
        _ ≤ θ * (Mi * #(I.choices (pivot r) (tip r))) := Nat.mul_le_mul_left _ ((card_le_card sub).trans (I.suffix_fiber bnd r))
        _ = Mi * (θ * #(I.choices (pivot r) (tip r))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (not_le.mp low).le
    · simp [not_nonempty_iff_eq_empty.mp hn]
  calc
    θ * #bad ≤ #I.tails * (Mi*d^(s.extra+1)) := scaled_fibers bad I.tails Prod.snd
      (fun _ hp ↦ mem_image_of_mem _ (mem_filter.mp hp).1) (fun r hr ↦ by simpa only using cap r hr)
    _ ≤ (Fintype.card V * (K*d)^h) * (Mi*d^(s.extra+1)) := Nat.mul_le_mul_right _ (I.card_tails bnd)
    _ = _ := by rw [mul_pow, show s.extra+h+1 = (s.extra+1)+h by omega, pow_add d (s.extra+1) h]; ring

/-- The second pruning charges stems with small continuation fibers. Each
retained stem can carry at most `(K*d)^(j-1)` labels, so there really are
many *distinct edges*, not just many witnesses on a few edges. -/
theorem dense_stems (hK : 0 < K) (hd : 0 < d) (hi : 0 < Mi)
    (mass : Fintype.card V * d^(s.extra+h+1) ≤ P * #I.paths) :
    Fintype.card V * d ≤ edgeDen P K s h * #(I.highStems d (degreeDen P Mi K h) (stemDen P K)) := by
  classical
  let θ := degreeDen P Mi K h
  let γ := stemDen P K
  let E := I.highStems d θ γ
  let Q := I.clean d θ
  let keep := Q.filter (fun p ↦ p.1 ∈ E)
  let drop := Q.filter (fun p ↦ p.1 ∉ E)
  have qsub : Q ⊆ I.paths := filter_subset _ _
  have hQ : Fintype.card V * d^(s.extra+h+1) ≤ 2*P * #Q := I.preclean_mass bnd hK hi mass
  have cap (e : Stem V) (he : e ∈ I.stems) : γ * #(drop.filter fun p ↦ p.1 = e) ≤ d^(s.extra+h) := by
    by_cases hn : (drop.filter fun p ↦ p.1 = e).Nonempty
    · obtain ⟨p, hp⟩ := hn
      obtain ⟨hp, eq⟩ := mem_filter.mp hp
      have ne : e ∉ E := eq ▸ (mem_filter.mp hp).2
      have lo : γ * #(continuations Q e) < d^(s.extra+h) := Nat.lt_of_not_ge fun hcut ↦ ne (mem_filter.mpr ⟨he, hcut⟩)
      rw [card_continuations] at lo
      exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (filter_subset _ Q)))).trans lo.le
    · simp [not_nonempty_iff_eq_empty.mp hn]
  have cost : (2*(2*P)*K)*#drop ≤ K * (Fintype.card V * d^(s.extra+h+1)) := calc
    _ = γ * #drop := by dsimp [γ, stemDen]; ring
    _ ≤ #I.stems * d^(s.extra+h) := scaled_fibers drop I.stems Prod.fst
      (fun _ hp ↦ mem_image_of_mem _ (qsub (mem_filter.mp hp).1)) (fun e he ↦ by simpa only using cap e he)
    _ ≤ (Fintype.card V * (K*d))*d^(s.extra+h) := Nat.mul_le_mul_right _ (I.card_stems bnd)
    _ = _ := by rw [pow_succ]; ring
  have kept := half_mass (keep := #keep) hK hQ (card_filter_add_card_filter_not _) cost
  have hk : #keep ≤ (K*d)^(s.extra+h) * #E := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun _ hp ↦ (mem_filter.mp hp).2)
    intro e _
    rw [← card_continuations]
    exact (card_le_card (I.continuations_sub_hub ((filter_subset _ Q).trans qsub) e)).trans (I.card_atHub bnd e.1)
  apply Nat.le_of_mul_le_mul_left (c := d^(s.extra+h)) _ (pow_pos hd _)
  calc
    _ = Fintype.card V * d^(s.extra+h+1) := by rw [pow_succ]; ring
    _ ≤ (2*(2*P)) * ((K*d)^(s.extra+h) * #E) := kept.trans (Nat.mul_le_mul_left _ hk)
    _ = _ := by dsimp only [edgeDen]; rw [mul_pow]; ring

end Rows
/-! ## Taboo deletion and extraction of a common block of suffix labels -/

/-- Input multiplicity for an `m`-layer output. -/
def inputCount (s : Split) (h m K γ : ℕ) := samples m (K^(s.extra+h)) (2*γ)
/-- Reciprocal density of the common continuation rows at `w`. -/
def rowDen (s : Split) (h m K γ : ℕ) := 2*(2*γ)*(inputCount s h m K γ).choose m
/-- Reciprocal density at one pivot **after** projecting rows to distinct tips. -/
def endpointDen (s : Split) (h m K γ Mh : ℕ) := rowDen s h m K γ * K^s.extra * Mh

theorem endpointDen_pos (s : Split) (h m : ℕ) {K γ Mh : ℕ} (hK : 0 < K) (hγ : 0 < γ) (hMh : 0 < Mh) :
    0 < endpointDen s h m K γ Mh := by
  have enough : m ≤ inputCount s h m K γ := (show m ≤ 2*(m+1) by omega).trans
    ((Nat.le_mul_of_pos_right _ (pow_pos hK _)).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2*γ)))
  have := Nat.choose_pos enough
  dsimp only [endpointDen, rowDen]; positivity

namespace Rows
variable (I : Rows G s h rich) {K d Mi Mh B θ γ m : ℕ} (bnd : Bounds I K d Mi Mh B)
include bnd

open scoped Classical in
/-- A taboo can contain the old hub. It is only intersections *off* that hub
that are charged. The estimate is for distinct continuation rows at a fixed hub. -/
theorem taboo_cost (w : V) (W : Finset V) :
    #((I.atHub w).filter fun r ↦ ¬ Disjoint (foot w r) W) ≤ #W * (B*d^(s.extra+h-1)) := by
  let hit := fun z ↦ (I.atHub w).filter (fun r ↦ z ∈ foot w r)
  have cap (z) (_ : z ∈ W) : #(hit z) ≤ B*d^(s.extra+h-1) := by
    by_cases hz : z = w
    · simp [hit, foot, hz]
    · exact bnd.hit w z hz
  apply le_trans _ (card_biUnion_le_card_mul W hit _ cap)
  apply card_le_card
  intro r hr
  obtain ⟨hr, hf⟩ := mem_filter.mp hr
  obtain ⟨z, hz, hW⟩ := not_disjoint_iff.mp hf
  exact mem_biUnion.mpr ⟨z, hW, mem_filter.mpr ⟨hr, hz⟩⟩

open scoped Classical in
/-- Each high stem still supports a constant fraction of rows after a bounded
taboo. For `s=.one, h=1`, each vertex costs only `B*d^0`. -/
theorem safe_fiber (hh : 0 < h) {e : Stem V} (he : e ∈ I.highStems d θ γ)
    (W : Finset V) (budget : 2*γ*#W*B ≤ d) :
    d^(s.extra+h) ≤ 2*γ * #((continuations (I.clean d θ) e).filter fun r ↦ Disjoint (foot e.1 r) W) := by
  let Q := continuations (I.clean d θ) e
  let drop := Q.filter (fun r ↦ ¬ Disjoint (foot e.1 r) W)
  have mass : d^(s.extra+h) ≤ γ * #Q := (mem_filter.mp he).2
  have sub : Q ⊆ I.atHub e.1 := I.continuations_sub_hub (filter_subset _ _) e
  have charged : #drop ≤ #W * (B*d^(s.extra+h-1)) :=
    (card_le_card (filter_subset_filter _ sub)).trans (I.taboo_cost bnd e.1 W)
  apply half_mass (c := 1) (drop := #drop) Nat.zero_lt_one mass (card_filter_add_card_filter_not _)
  simp only [mul_one, one_mul]
  calc
    _ ≤ 2*γ * (#W * (B*d^(s.extra+h-1))) := Nat.mul_le_mul_left _ charged
    _ = (2*γ*#W*B) * d^(s.extra+h-1) := by ring
    _ ≤ d * d^(s.extra+h-1) := Nat.mul_le_mul_right _ budget
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]

open scoped Classical in
/-- Before selecting a pivot, get a full-size common block at `w`. A member
of the block is **the same suffix label** for all retained representatives.
Enlarging the forbidden set by those representatives comes for free by simplicity. -/
theorem common_rows (hK : 0 < K) (hγ : 0 < γ) (hm : 0 < m) (hh : 0 < h)
    (w : V) (A W : Finset V) (enough : inputCount s h m K γ ≤ #A)
    (state : ∀ a ∈ A, (w,a) ∈ I.highStems d θ γ) (budget : 2*γ*#W*B ≤ d) :
    ∃ S ⊆ A, #S = m ∧ ∃ U ⊆ I.atHub w, d^(s.extra+h) ≤ rowDen s h m K γ * #U ∧
      ∀ r ∈ U, Disjoint (foot w r) (W ∪ S) ∧ ∀ a ∈ S, ((w,a),r) ∈ I.clean d θ := by
  obtain ⟨X, hXA, hX⟩ := exists_subset_card_eq enough
  let Q := I.clean d θ
  let R := I.atHub w
  let safe := fun a ↦ (continuations Q (w,a)).filter (fun r ↦ Disjoint (foot w r) W)
  let rel := fun a r ↦ r ∈ safe a
  have memR (a) : safe a ⊆ R := (filter_subset _ _).trans (I.continuations_sub_hub (filter_subset _ _) (w,a))
  have eq (a) : R.filter (rel a) = safe a := by ext r; exact mem_filter.trans (and_iff_right_of_imp (fun hr ↦ memR a hr))
  have cap : #R ≤ K^(s.extra+h)*d^(s.extra+h) := (I.card_atHub bnd w).trans_eq (mul_pow ..)
  have deg (a) (ha : a ∈ X) : d^(s.extra+h) ≤ (2*γ)*#(R.filter (rel a)) := by
    rw [eq]; exact I.safe_fiber bnd hh (state a (hXA ha)) W budget
  obtain ⟨S, hSX, hc, many⟩ := common_fraction X R rel (pow_pos hK _) (by positivity) hX cap deg
  let U := commonSet R rel S
  refine ⟨S, hSX.trans hXA, hc, U, commonSet_subset R rel S, ?_, ?_⟩
  · simpa only [rowDen, hX] using many
  · intro r hr
    have safeAll := (mem_commonSet.mp hr).2
    have lift (a) (ha : a ∈ S) : ((w,a),r) ∈ I.clean d θ := mem_continuations.mp (mem_filter.mp (safeAll a ha)).1
    obtain ⟨a, ha⟩ := card_pos.mp (hc ▸ hm : 0 < #S)
    refine ⟨disjoint_union_right.mpr ⟨(mem_filter.mp (safeAll a ha)).2, disjoint_left.mpr ?_⟩, lift⟩
    intro z hz hzS
    obtain ⟨k, _, eq⟩ := mem_image.mp (mem_of_mem_erase hz)
    exact I.off_rep ((w,z),r) (mem_filter.mp (lift z hzS)).1 k eq

end Rows
/-! ## One pivot, common distinct endpoints -/

open scoped Classical in
/-- Local output. `common_tail` is a joint certificate: at each tip there is
one taboo-safe suffix that completes **every** kept stem to an original path.
`degree` counts distinct red choices of the correct shore with an actual prefix
at this pivot (not necessarily from a retained stem). -/
structure Reservoir (I : Rows G s h rich) (w : V) (A W S : Finset V) (v : V) (Y : Finset V)
    (d m θ η : ℕ) : Prop where
  reps_subset : S ⊆ A
  reps_card : #S = m
  location : s.At G w v
  pivot_fresh : s = .two → v ∉ W ∪ S
  endpoints : Y ⊆ I.largeEnds v
  ends_fresh : Disjoint Y (insert v (insert w (W ∪ S)))
  size : d^h ≤ η * #Y
  degree : ∀ y ∈ Y, d^(s.extra+1) ≤ θ * #(I.choices v y)
  common_tail : ∀ y ∈ Y, ∃ r ∈ I.tailsAt v, tip r = y ∧ Disjoint (foot w r) (W ∪ S) ∧
    ∀ a ∈ S, ((w,a),r) ∈ I.paths

namespace Reservoir
variable {I : Rows G s h rich} {w A W S v Y d m θ η} (R : Reservoir I w A W S v Y d m θ η)
include R
omit [Fintype V] in
theorem rich_to {a y : V} (ha : a ∈ S) (hy : y ∈ Y) : rich a y := by
  obtain ⟨r, _, eq, _, all⟩ := R.common_tail y hy
  exact eq ▸ I.red ((w,a),r) (all a ha)

omit [Fintype V] in
open scoped Classical in
theorem red_degree {y : V} (hy : y ∈ Y) : d^(s.extra+1) ≤ θ * #((I.smallEnds v).filter fun a ↦ rich a y) :=
  (R.degree y hy).trans (Nat.mul_le_mul_left _ (card_le_card (fun _ ha ↦ mem_filter.mpr (I.choices_spec ha))))

theorem subset_gamma : Y ⊆ gamma G h v := R.endpoints.trans (I.largeEnds_sub_gamma v)

open scoped Classical in
theorem red_degree_in_gamma {y : V} (hy : y ∈ Y) : d^(s.extra+1) ≤ θ * #((gamma G (s.extra+1) v).filter fun a ↦ rich a y) :=
  (R.red_degree hy).trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (I.smallEnds_sub_gamma v))))

open scoped Classical in
/-- In particular the retained tips comprise a positive fraction of the *full*
ambient sphere, not just a positive fraction relative to the cleaned table. -/
theorem fraction_in_gamma {K : ℕ} (degree : ∀ w, G.degree w ≤ K*d) : #(gamma G h v) ≤ (K^h*η)*#Y := calc
  _ ≤ (K*d)^h := card_gamma degree h v
  _ = K^h*d^h := mul_pow ..
  _ ≤ K^h*(η*#Y) := Nat.mul_le_mul_left _ R.size
  _ = _ := (mul_assoc ..).symm
end Reservoir

namespace Rows
variable (I : Rows G s h rich) {K d Mi Mh B θ γ m : ℕ} (bnd : Bounds I K d Mi Mh B)
include bnd

open scoped Classical in
/-- Average among at most `(Kd)^extra` compatible pivots, then project the
selected label fiber to its tips (cost at most `Mh` per tip). -/
theorem project_pivot (hd : 0 < d) {w : V} {U : Finset (Tail V h)} {L : ℕ}
    (sub : U ⊆ I.atHub w) (large : d^(s.extra+h) ≤ L * #U) :
    ∃ v ∈ s.locations G w, ∃ Q ⊆ U, Q.Nonempty ∧ Q ⊆ I.tailsAt v ∧ d^h ≤ L*K^s.extra*Mh * #(Q.image tip) := by
  have hn : U.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hd _).trans_le large))
  let loc := U.image pivot
  let fiber := fun v ↦ U.filter (fun r ↦ pivot r = v)
  obtain ⟨v, hv, best⟩ := exists_max_image loc (fun v ↦ #(fiber v)) (hn.image pivot)
  have incl : loc ⊆ s.locations G w := image_subset_iff.mpr (fun _ hr ↦ I.hub_pivot (sub hr))
  have cap : #U ≤ #(fiber v) * (K*d)^s.extra := (card_le_mul_card_image U _ best).trans
    (Nat.mul_le_mul_left _ ((card_le_card incl).trans (I.card_locations bnd w)))
  have tailSub : fiber v ⊆ I.tailsAt v := filter_subset_filter _ (sub.trans (I.hub_tails w))
  have mult : #(fiber v) ≤ Mh * #((fiber v).image tip) := card_le_mul_card_image _ Mh
    (fun y _ ↦ (card_le_card (filter_subset_filter _ tailSub)).trans (bnd.tail_mult v y))
  obtain ⟨r, hr, eq⟩ := mem_image.mp hv
  refine ⟨v, incl hv, fiber v, filter_subset _ _, ⟨r, mem_filter.mpr ⟨hr, eq⟩⟩, tailSub, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := d^s.extra) _ (pow_pos hd _)
  calc
    _ = d^(s.extra+h) := (pow_add ..).symm
    _ ≤ L * (#(fiber v) * (K*d)^s.extra) := large.trans (Nat.mul_le_mul_left _ cap)
    _ ≤ L * ((Mh * #((fiber v).image tip)) * (K*d)^s.extra) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ mult)
    _ = _ := by rw [mul_pow]; ring

/-- The local kernel at an arbitrary star in the dense stem refinement. -/
theorem extract (hK : 0 < K) (hd : 0 < d) (hγ : 0 < γ) (hh : 0 < h) (hm : 0 < m)
    (w : V) (A W : Finset V) (enough : inputCount s h m K γ ≤ #A)
    (state : ∀ a ∈ A, (w,a) ∈ I.highStems d θ γ) (budget : 2*γ*#W*B ≤ d) :
    ∃ S v Y, Reservoir I w A W S v Y d m θ (endpointDen s h m K γ Mh) := by
  classical
  obtain ⟨S, hS, hc, U, hu, large, all⟩ := I.common_rows bnd hK hγ hm hh w A W enough state budget
  obtain ⟨v, hv, Q, hQ, hn, at_v, many⟩ := I.project_pivot bnd hd hu large
  obtain ⟨a, ha⟩ := card_pos.mp (hc ▸ hm : 0 < #S)
  have path {r} (hr : r ∈ Q) : ((w,a),r) ∈ I.paths := (mem_filter.mp ((all r (hQ hr)).2 a ha)).1
  have eqv {r} (hr : r ∈ Q) : pivot r = v := (mem_filter.mp (at_v hr)).2
  have has (r : Tail V h) (k) (off : r k ≠ w) : r k ∈ foot w r :=
    mem_erase.mpr ⟨off, mem_image_of_mem r (mem_univ k)⟩
  refine ⟨S, v, Q.image tip, hS, hc, Split.mem_locations.mp hv, ?_, image_subset_image at_v, ?_, many, ?_, ?_⟩
  · intro hs
    obtain ⟨r, hr⟩ := hn
    rw [← eqv hr]
    exact disjoint_left.mp (all r (hQ hr)).1 (has r 0 (I.off_hub _ (path hr) 0 (Or.inl hs)))
  · apply disjoint_left.mpr
    intro y hy
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
    have off := I.off_hub _ (path hr) (Fin.last h) (Or.inr hh.ne')
    have avoid := disjoint_left.mp (all r (hQ hr)).1 (has r (Fin.last h) off)
    have nev : tip r ≠ v := by
      rw [← eqv hr]; intro e
      exact hh.ne' (congrArg Fin.val (I.tail_inj _ (path hr) e))
    intro hz
    rcases mem_insert.mp hz with eq | hz
    · exact nev eq
    · rcases mem_insert.mp hz with eq | hz
      · exact off eq
      · exact avoid hz
  · intro y hy
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
    exact eqv hr ▸ (mem_filter.mp ((all r (hQ hr)).2 a ha)).2
  · intro y hy
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
    exact ⟨r, at_v hr, rfl, (all r (hQ hr)).1, fun x hx ↦ (mem_filter.mp ((all r (hQ hr)).2 x hx)).1⟩
end Rows

/-! ## Conversion to an actual edge refinement and the combined kernel -/

open scoped Classical in
/-- Forgetting the direction of stem edges. -/
def edgesOf (E : Finset (Stem V)) : Finset (Sym2 V) := E.image (fun e ↦ s(e.1,e.2))
def graphOf (E : Finset (Stem V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (edgesOf E)

namespace Rows
variable (I : Rows G s h rich)

open scoped Classical in
/-- With a specified orientation, forgetting directions loses **no** edges. -/
theorem graphOf_spec {E : Finset (Stem V)} (sub : E ⊆ I.stems) : graphOf E ≤ G ∧
    #(graphOf E).edgeFinset = #E ∧ ∀ w a, (graphOf E).Adj w a ∧ a ∈ I.shore ↔ (w,a) ∈ E := by
  have host : (edgesOf E : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact G.mem_edgeSet.mpr (I.stem_spec (sub hp)).1
  have eq : (graphOf E).edgeFinset = edgesOf E := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, graphOf, SimpleGraph.edgeSet_fromEdgeSet]
    exact and_iff_left_of_imp fun he ↦ G.not_isDiag_of_mem_edgeSet (host he)
  refine ⟨G.fromEdgeSet_le.mpr (fun _ he ↦ host he.1), eq ▸ ?_, ?_⟩
  · apply card_image_of_injOn
    intro p hp q hq he
    obtain h | h := Sym2.mk_eq_mk_iff.mp he
    · exact h
    · exact False.elim ((I.stem_spec (sub hp)).2.1 (h ▸ (I.stem_spec (sub hq)).2.2))
  · intro w a
    constructor
    · rintro ⟨ha, hshore⟩
      obtain ⟨e, he, h⟩ := mem_image.mp ((SimpleGraph.fromEdgeSet_adj _).mp ha).1
      obtain ⟨h₁, h₂⟩ | ⟨h₁, _⟩ := Sym2.eq_iff.mp h
      · exact (Prod.ext h₁ h₂ : e = (w,a)) ▸ he
      · exact False.elim ((I.stem_spec (sub he)).2.1 (h₁ ▸ hshore))
    · intro he
      have H := I.stem_spec (sub he)
      exact ⟨(SimpleGraph.fromEdgeSet_adj _).mpr ⟨mem_image.mpr ⟨(w,a), he, rfl⟩, H.1.ne⟩, H.2.2⟩

open scoped Classical in
/-- **Quantitative first half of an odd transition**. Starting from global
witness mass with reciprocal density `P`, choose an actual dense subgraph of
the *same* host, before the hub, taboo, layer set or desired multiplicity are
given. The budget holds uniformly for `#W ≤ b` once `d ≥ 2*γ*b*B`.

Use split `.one` with `h=j-1` (including `j=2`) or `.two` with `h=j-2`.
The density denominators and input multiplicity depend only on `P,K,Mi,Mh,h,s,m`,
not on the eventual richness amplitude or the order or degree of the host.
The collision coefficient `B` and the taboo size enter only into the budget on `d`. -/
theorem kernel {K d Mi Mh B P : ℕ} (bnd : Bounds I K d Mi Mh B) (hP : 0 < P)
    (hK : 0 < K) (hd : 0 < d) (hi : 0 < Mi) (hh : 0 < h)
    (mass : Fintype.card V * d^(s.extra+h+1) ≤ P * #I.paths) :
    let θ := degreeDen P Mi K h
    let γ := stemDen P K
    ∃ H : SimpleGraph V, H ≤ G ∧ Fintype.card V * d ≤ edgeDen P K s h * #H.edgeFinset ∧
      (∀ w a, H.Adj w a ∧ a ∈ I.shore ↔ (w,a) ∈ I.highStems d θ γ) ∧
      ∀ (m : ℕ), 0 < m → ∀ (w : V) (A W : Finset V), inputCount s h m K γ ≤ #A →
        (∀ a ∈ A, H.Adj w a ∧ a ∈ I.shore) → 2*γ*#W*B ≤ d →
        ∃ S v Y, Reservoir I w A W S v Y d m θ (endpointDen s h m K γ Mh) := by
  let θ := degreeDen P Mi K h
  let γ := stemDen P K
  let E := I.highStems d θ γ
  obtain ⟨host, edges, orient⟩ := I.graphOf_spec (show E ⊆ I.stems from filter_subset _ _)
  refine ⟨graphOf E, host, edges ▸ I.dense_stems bnd hK hd hi mass, orient, ?_⟩
  intro m hm w A W enough state budget
  have hγ : 0 < γ := by dsimp [γ, stemDen]; positivity
  exact I.extract bnd hK hd hγ hh hm w A W enough (fun a ha ↦ (orient w a).mp (state a ha)) budget

end Rows
/-! ## The boundary case `k=3, j=2`, split one -/

namespace Rows

omit [Fintype V] in
open scoped Classical in
/-- A one-edge prefix has no multiplicity at all, regardless of the suffix length. -/
theorem one_prefix_bound (I : Rows G .one h rich) (v a : V) : #((I.prefixes v).filter fun e ↦ e.2 = a) ≤ 1 := by
  have fst {e} (he : e ∈ I.prefixes v) : e.1 = v := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    obtain ⟨hp, eq⟩ := mem_filter.mp hp
    exact (I.split_at p hp : pivot p.2 = p.1.1).symm.trans eq
  exact card_le_one.mpr fun e he e' he' ↦ Prod.ext
    ((fst (mem_filter.mp he).1).trans (fst (mem_filter.mp he').1).symm) ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm)

open scoped Classical in
/-- For a two-edge witness no clean multiplicity or taboo-count input is
needed beyond the maximum degree. The row/obstacle bound is `1*d^0`. -/
theorem two_edge_bounds (I : Rows G .one 1 rich) {K d : ℕ} (degree : ∀ w, G.degree w ≤ K*d) :
    Bounds I K d 1 1 1 := by
  have mult (v y : V) : #((I.tailsAt v).filter fun r ↦ tip r = y) ≤ 1 := by
    apply card_le_one.mpr; intro r hr q hq
    funext k; fin_cases k
    · exact (mem_filter.mp (mem_filter.mp hr).1).2.trans (mem_filter.mp (mem_filter.mp hq).1).2.symm
    · exact (mem_filter.mp hr).2.trans (mem_filter.mp hq).2.symm
  refine ⟨degree, I.one_prefix_bound, ?_, mult, ?_⟩
  · intro v
    have maps (r) (hr : r ∈ I.tailsAt v) : tip r ∈ G.neighborFinset v := by
      obtain ⟨ht, eq⟩ := mem_filter.mp hr
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
      exact (G.mem_neighborFinset _ _).mpr (eq ▸ I.tail_adj p hp 0)
    have hc := card_le_mul_card_image_of_maps_to maps 1 (fun y _ ↦ mult v y)
    simpa using hc.trans (Nat.mul_le_mul_left 1 (degree v))
  · intro w z hw
    have sub : (I.atHub w).filter (fun r ↦ z ∈ foot w r) ⊆ (I.tailsAt w).filter (fun r ↦ tip r = z) := by
      intro r hrow
      obtain ⟨hr, hz⟩ := mem_filter.mp hrow
      have eqv : pivot r = w := Split.mem_locations.mp (I.hub_pivot hr)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨I.hub_tails w hr, eqv⟩, ?_⟩
      obtain ⟨k, _, eq⟩ := mem_image.mp (mem_of_mem_erase hz)
      fin_cases k
      · exact False.elim (hw (eq.symm.trans eqv))
      · exact eq
    simpa [Split.extra] using (card_le_card sub).trans (mult w z)

end Rows

/-! ## Optional: choose child groups on the small side of the split

This is a postprocessing step for §§4–5, separate from `Rows.kernel`.
A `true` demand asks for a fresh tooth and `m` private neighbors (split two);
a `false` demand asks for a naked singleton (either split). No uniformity of
the relation on left vertices, or regularity on successive right subsets,
is assumed. At every step we use the *original* degree of each surviving tip.
-/

/-- Many left values still have large degree into **this** right set. -/
private theorem many_left {α β : Type*} (X : Finset α) (Y : Finset β) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] {scale θ H : ℕ} (hH : 0 < H) (hn : Y.Nonempty)
    (cap : #X ≤ H*scale) (deg : ∀ y ∈ Y, scale ≤ θ * #(X.bipartiteBelow r y)) :
    scale ≤ 2*θ * #(X.filter fun x ↦ #Y ≤ (2*θ*H) * #(Y.bipartiteAbove r x)) := by
  classical
  let f := fun x ↦ #(Y.bipartiteAbove r x)
  let high := X.filter (fun x ↦ #Y ≤ (2*θ*H) * f x)
  let low := X.filter (fun x ↦ ¬ #Y ≤ (2*θ*H) * f x)
  have mass : #Y*scale ≤ θ * ∑ x ∈ X, f x := calc
    _ = ∑ _y ∈ Y, scale := by simp
    _ ≤ ∑ y ∈ Y, θ * #(X.bipartiteBelow r y) := sum_le_sum deg
    _ = _ := by rw [← mul_sum, ← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  have cost : 2*θ*H * (∑ x ∈ low, f x) ≤ H * (#Y*scale) := calc
    _ = ∑ x ∈ low, 2*θ*H * f x := mul_sum ..
    _ ≤ ∑ _x ∈ low, #Y := sum_le_sum (fun _ hx ↦ (not_le.mp (mem_filter.mp hx).2).le)
    _ = #low * #Y := by simp
    _ ≤ (H*scale)*#Y := Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ X)).trans cap)
    _ = _ := by ring
  have kept := half_mass (keep := ∑ x ∈ high, f x) hH mass (sum_filter_add_sum_filter_not ..) cost
  have le : (∑ x ∈ high, f x) ≤ #high * #Y := calc
    _ ≤ ∑ _x ∈ high, #Y := sum_le_sum (fun x _ ↦ card_filter_le Y (r x))
    _ = _ := by simp
  apply Nat.le_of_mul_le_mul_left (c := #Y) _ (card_pos.mpr hn)
  exact (kept.trans (Nat.mul_le_mul_left _ le)).trans_eq (by ring)

open scoped Classical in
/-- A set on the two-step scale cannot be covered by boundedly many forbidden
hubs of degree `D` and at most `D` other hubs with fewer than `M` fresh leaves. -/
private theorem fresh_star {D M : ℕ} (N X W : Finset V) (hn : #N ≤ D)
    (hd : ∀ b ∈ N, G.degree b ≤ D) (cover : ∀ z ∈ X, ∃ b ∈ N, G.Adj b z)
    (room : #W + #W*D + D*M < #X) : ∃ b ∈ N, b ∉ W ∧ M ≤ #((X \ W).filter (G.Adj b)) := by
  by_contra! no
  let used := (N ∩ W).biUnion (fun b ↦ G.neighborFinset b)
  let fresh := (N \ W).biUnion (fun b ↦ (X \ W).filter (G.Adj b))
  have incl : X ⊆ W ∪ used ∪ fresh := by
    intro z hz
    by_cases hw : z ∈ W
    · exact mem_union_left _ (mem_union_left _ hw)
    obtain ⟨b, hb, he⟩ := cover z hz
    by_cases hu : b ∈ W
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨b, mem_inter.mpr ⟨hb, hu⟩, (G.mem_neighborFinset _ _).mpr he⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨b, mem_sdiff.mpr ⟨hb, hu⟩, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hz, hw⟩, he⟩⟩)
  have old : #used ≤ #W*D := (card_biUnion_le_card_mul _ _ D (fun b hb ↦ hd b (mem_inter.mp hb).1)).trans
    (Nat.mul_le_mul_right _ (card_le_card inter_subset_right))
  have young : #fresh ≤ D*M := (card_biUnion_le_card_mul _ _ M (fun b hb ↦
    (no b (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2).le)).trans
      (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hn))
  have tot := (card_le_card incl).trans (card_union_le ..)
  have hu := card_union_le W used
  omega

/-- A terminal has one representative and no tooth. For a nonterminal the
representatives are private and the tooth is shared. -/
structure Group (V : Type*) where
  reps : Finset V
  tooth : Option V

namespace Group
variable (g : Group V)
open scoped Classical in
def labels := g.reps ∪ g.tooth.toFinset
/-- All chosen stems belong to the ambient graph `G`, with the requested `a`
shore. `true` is the request for an actual star. -/
def Fits (I : Rows G s h rich) (v : V) (m : ℕ) (rooted : Bool) : Prop :=
  g.reps ⊆ I.smallEnds v ∧ match rooted with
  | false => g.tooth = none ∧ #g.reps = 1
  | true => ∃ b, g.tooth = some b ∧ G.Adj v b ∧ b ∉ I.shore ∧ #g.reps = m ∧ ∀ z ∈ g.reps, G.Adj b z
end Group

/-- Denominators and auxiliary sample size for one group. -/
def leftDen (s : Split) (K θ : ℕ) := 2*θ*K^(s.extra+1)
def groupSample (s : Split) (m K θ : ℕ) := samples m 1 (leftDen s K θ)
def groupDen (s : Split) (m K θ : ℕ) := leftDen s K θ + 2*leftDen s K θ*(groupSample s m K θ).choose m

namespace Rows
variable (I : Rows G s h rich) {K d Mi Mh B θ m : ℕ} (bnd : Bounds I K d Mi Mh B)

omit [Fintype V] in
theorem small_spec {v z : V} (hz : z ∈ I.smallEnds v) :
    z ∈ I.shore ∧ ∃ b, s.At G b v ∧ G.Adj b z ∧ b ∉ I.shore := by
  classical
  obtain ⟨e, he, rfl⟩ := mem_image.mp hz
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  obtain ⟨hp, eq⟩ := mem_filter.mp hp
  exact ⟨(I.oriented p hp).2, p.1.1, eq ▸ I.split_at p hp, I.stem_adj p hp, (I.oriented p hp).1⟩

include bnd in
/-- Select one child group. Roots of a second-position star come from actual
two-step prefixes. A first-position kernel is asked only for singletons here. -/
theorem pick_group (hK : 0 < K) (hθ : 0 < θ)
    (rooted : Bool) (hs : rooted = true → s = .two) (v : V) (W Y : Finset V) (hn : Y.Nonempty)
    (degree : ∀ y ∈ Y, d^(s.extra+1) ≤ θ * #(I.choices v y))
    (room : 2*θ*(#W + K*(#W + groupSample s m K θ)) < d) :
    ∃ (g : Group V) (Z : Finset V), g.Fits I v m rooted ∧ Disjoint g.labels W ∧ #g.labels ≤ m+1 ∧
      Z ⊆ Y ∧ #Y ≤ groupDen s m K θ * #Z ∧ ∀ z ∈ g.reps, ∀ y ∈ Z, rich z y := by
  classical
  let r := fun z y ↦ z ∈ I.choices v y
  let X := I.smallEnds v
  let L := leftDen s K θ
  let M := groupSample s m K θ
  let high := X.filter (fun z ↦ #Y ≤ L * #(Y.bipartiteAbove r z))
  have cap : #X ≤ K^(s.extra+1)*d^(s.extra+1) :=
    (card_image_le.trans (I.card_prefixes bnd v)).trans_eq (mul_pow ..)
  have deg (y) (hy : y ∈ Y) : d^(s.extra+1) ≤ θ * #(X.bipartiteBelow r y) := (degree y hy).trans
    (Nat.mul_le_mul_left _ (card_le_card (fun z hz ↦ (mem_bipartiteBelow r).mpr ⟨(I.choices_spec hz).1, hz⟩)))
  have many : d^(s.extra+1) ≤ 2*θ*#high := many_left X Y r (pow_pos hK _) hn cap deg
  have hL : 0 < L := by dsimp [L, leftDen]; positivity
  cases rooted with
  | false =>
    have lt : #W < #high := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2*θ)
      exact (Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans_lt (room.trans_le ((Nat.le_pow (Nat.succ_pos _)).trans many))
    obtain ⟨z, hz, hw⟩ := exists_mem_notMem_of_card_lt_card lt
    refine ⟨⟨{z}, none⟩, Y.bipartiteAbove r z, ⟨singleton_subset_iff.mpr (mem_filter.mp hz).1, rfl, card_singleton _⟩,
      by simpa [Group.labels] using hw, by simp [Group.labels], filter_subset _ _, ?_, ?_⟩
    · exact (mem_filter.mp hz).2.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    · intro x hx y hy; rw [mem_singleton.mp hx]; exact (I.choices_spec ((mem_bipartiteAbove r).mp hy).2).2
  | true =>
    obtain rfl := hs rfl
    let N := G.neighborFinset v \ I.shore
    have covers (z) (hz : z ∈ high) : ∃ b ∈ N, G.Adj b z := by
      obtain ⟨_, b, he, hadj, hout⟩ := I.small_spec (mem_filter.mp hz).1
      exact ⟨b, mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (SimpleGraph.Adj.symm he), hout⟩, hadj⟩
    have hd : 0 < d := (Nat.zero_le _).trans_lt room
    have lt : #W + #W*(K*d) + (K*d)*M < #high := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2*θ)
      calc
        _ ≤ 2*θ*(#W*d + #W*(K*d) + (K*d)*M) := by gcongr; exact Nat.le_mul_of_pos_right _ hd
        _ = (2*θ*(#W + K*(#W+M)))*d := by ring
        _ < d*d := Nat.mul_lt_mul_of_pos_right room hd
        _ = d^(Split.two.extra+1) := by simp [Split.extra, pow_two]
        _ ≤ _ := many
    obtain ⟨b, hb, fresh, star⟩ := fresh_star N high W ((card_le_card sdiff_subset).trans (bnd.degree v))
      (fun b _ ↦ bnd.degree b) covers lt
    obtain ⟨T, ht, hc⟩ := exists_subset_card_eq star
    have highT {z} (hz : z ∈ T) : z ∈ high := (mem_sdiff.mp (mem_filter.mp (ht hz)).1).1
    obtain ⟨S, hS, hcard, common⟩ := common_fraction T Y r (H := 1) Nat.zero_lt_one hL hc
      (by simp) (fun _ hz ↦ (mem_filter.mp (highT hz)).2)
    refine ⟨⟨S, some b⟩, commonSet Y r S, ⟨fun _ hz ↦ (mem_filter.mp (highT (hS hz))).1,
      b, rfl, (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hb).1, (mem_sdiff.mp hb).2, hcard,
      fun _ hz ↦ (mem_filter.mp (ht (hS hz))).2⟩, ?_, ?_, commonSet_subset Y r S, ?_, ?_⟩
    · apply disjoint_left.mpr; intro z hz
      rcases mem_union.mp hz with hz | hz
      · exact (mem_sdiff.mp (mem_filter.mp (ht (hS hz))).1).2
      · have eq : z = b := mem_singleton.mp (show z ∈ ({b} : Finset V) from hz)
        exact eq ▸ fresh
    · exact (card_union_le _ _).trans (by simp [hcard])
    · rw [hc] at common
      exact common.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    · intro z hz y hy; exact (I.choices_spec ((mem_commonSet.mp hy).2 z hz)).2
end Rows
open scoped Classical in
/-- Each request gets a group; their *whole* label sets (teeth included) are
mutually disjoint, avoid the taboo and the common right set. -/
structure GroupBox (I : Rows G s h rich) (v : V) (m : ℕ) (requests : List Bool)
    (W Z : Finset V) (groups : List (Group V)) : Prop where
  fits : List.Forall₂ (fun rooted g ↦ g.Fits I v m rooted) requests groups
  separated : groups.Pairwise (fun g g' ↦ Disjoint g.labels g'.labels)
  avoids : ∀ g ∈ groups, Disjoint g.labels (W ∪ Z)
  red : ∀ g ∈ groups, ∀ x ∈ g.reps, ∀ y ∈ Z, rich x y

namespace Rows
variable (I : Rows G s h rich) {K d Mi Mh B θ m : ℕ} (bnd : Bounds I K d Mi Mh B)
include bnd

/-- Mixed fresh groups with a positive fraction of the original `Y` common
to *all* their representatives. `f` bounds all vertices that will have been
used. Both size thresholds are constants when the transition is scheduled.
For a kernel reservoir, supply its `degree` field and take `d` large enough
for the fixed `big` test using its `size` field. Put previous vertices in `W`.
- `true`: a new shared tooth adjacent to `v`, with `m` private neighbors;
- `false`: one new terminal (also usable for the true tooth singleton in §5).
-/
theorem select_groups (hK : 0 < K) (hθ : 0 < θ) (v : V) {f : ℕ}
    (room : 2*θ*(f + K*(f + groupSample s m K θ)) < d)
    (requests : List Bool) (hs : true ∈ requests → s = .two) (W Y : Finset V)
    (space : #W + requests.length*(m+1) ≤ f)
    (big : (2*groupDen s m K θ)^requests.length * (m+1) ≤ #Y)
    (degree : ∀ y ∈ Y, d^(s.extra+1) ≤ θ * #(I.choices v y)) :
    ∃ Z ⊆ Y, #Y ≤ (2*groupDen s m K θ)^requests.length * #Z ∧
      ∃ groups, GroupBox I v m requests W Z groups := by
  classical
  let D := groupDen s m K θ
  let L := 2*D
  have hL : 0 < L := by dsimp [L, D, groupDen, leftDen]; positivity
  induction requests generalizing W Y with
  | nil => exact ⟨Y, Subset.rfl, by simp, [], .nil, .nil, by simp, by simp⟩
  | cons b bs ih =>
    have hlen : (b::bs).length*(m+1) = (m+1) + bs.length*(m+1) := by simp [Nat.succ_mul, add_comm]
    have hF : #W ≤ f := (Nat.le_add_right ..).trans space
    have hsize : L*(L^bs.length*(m+1)) ≤ #Y := by
      change L^(bs.length+1)*(m+1) ≤ #Y at big
      rwa [pow_succ', mul_assoc] at big
    have roomY : L*(m+1) ≤ #Y := (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pow_pos hL _))).trans hsize
    have hd' : 2*θ*(#W + K*(#W + groupSample s m K θ)) < d := by apply lt_of_le_of_lt _ room; gcongr
    obtain ⟨g, X, fit, fresh, small, xy, many, reds⟩ := I.pick_group bnd hK hθ b
      (fun hb ↦ hs (List.mem_cons.mpr (Or.inl hb.symm))) v W Y (card_pos.mp ((by positivity : 0 < L*(m+1)).trans_le roomY)) degree hd'
    let Y₁ := X \ g.labels
    have charge : L * #(X ∩ g.labels) ≤ #Y := (Nat.mul_le_mul_left _ ((card_le_card inter_subset_right).trans small)).trans roomY
    have keep : #Y ≤ L * #Y₁ := half_mass (c := 1) Nat.zero_lt_one many (card_sdiff_add_card_inter ..) (by simpa using charge)
    have space' : #(W ∪ g.labels) + bs.length*(m+1) ≤ f := calc
      _ ≤ (#W + (m+1)) + bs.length*(m+1) := by gcongr; exact (card_union_le ..).trans (Nat.add_le_add_left small _)
      _ = #W + (b::bs).length*(m+1) := by rw [hlen, add_assoc]
      _ ≤ _ := space
    obtain ⟨Z, z₁, frac, gs, box⟩ := ih (fun hi ↦ hs (List.mem_cons_of_mem _ hi))
      (W ∪ g.labels) Y₁ space' (Nat.le_of_mul_le_mul_left (hsize.trans keep) hL)
      (fun y hy ↦ degree y (xy (sdiff_subset hy)))
    have yz : Z ⊆ X := z₁.trans sdiff_subset
    refine ⟨Z, yz.trans xy, ?_, g::gs, .cons fit box.fits, List.pairwise_cons.mpr ⟨?_, box.separated⟩,
      List.forall_mem_cons.mpr ⟨disjoint_union_right.mpr ⟨fresh, disjoint_of_subset_right z₁ disjoint_sdiff⟩, ?_⟩,
      List.forall_mem_cons.mpr ⟨fun x hx y hy ↦ reds x hx y (yz hy), box.red⟩⟩
    · rw [List.length_cons, pow_succ', mul_assoc]; exact keep.trans (Nat.mul_le_mul_left L frac)
    · intro g' hg'; exact (disjoint_of_subset_right (subset_union_right.trans subset_union_left) (box.avoids g' hg')).symm
    · intro g' hg'; exact disjoint_of_subset_right (union_subset_union_left subset_union_left) (box.avoids g' hg')

end Rows
end
end Erdos571.OddKernel
