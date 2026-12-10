import Submission.OddSubSelection

/-!
# The split-two subcritical odd step (§4)

The L children are chosen before the bush, inside the oriented `smallEnds` of
one pivot. After protecting their **whole** label set, pack actual `r`-suffixes
of common rows, with one slot for every incidence in every retained layer.
There is no rich lift or abundance assumption in this module: the promises in
`OddStep` have precisely the ambient relation of the input rows.
-/

namespace Erdos571.OddSubcritical
open Finset Function OddBush OddBush.StemPath
noncomputable section
universe u
variable {V : Type*} {G : SimpleGraph V} {rel : V → V → Prop} {h r d t q θ η K wmax : ℕ}
  {w v : V} {A Wres W S Y Z : Finset V} {I : OddKernel.Rows G .two h rel}

/-- Scale for a full pair. Even if `W` does not already contain the `t`
retained parents, we reserve them. The bush pays for all `t+1+q` new L labels,
not for the pivot (which can be the R tooth). -/
def pairThreshold (K θ η h r t q wmax : ℕ) :=
  let b := wmax + t
  max (childThreshold K θ t q b)
    (tipDen K θ η t q * (fanCost (b + ((t+1)+q)) h r t (q+2) * K^(h-1)) + 1)

/-- No loss to child selection is needed when closing a single naked child. -/
def nakedThreshold (K η h r t wmax : ℕ) := η * (nakedCost (wmax+t) h r t * K^(h-1)) + 1

open Classical in
private def bushTaboo (U : Finset V) (lab : LeftPlace t q ↪ V) := U ∪ univ.map lab

private theorem old_blocked (U : Finset V) (lab : LeftPlace t q ↪ V) : U ⊆ bushTaboo U lab := by
  classical exact subset_union_left

private theorem left_blocked (U : Finset V) (lab : LeftPlace t q ↪ V) (i) : lab i ∈ bushTaboo U lab := by
  classical exact mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

open Classical in
/-- Choose the labelled children and feed exactly one actual row per surviving
endpoint to the bush. `U` is the old protected set, before adding the L labels. -/
private theorem select_bush [Fintype V] (H : OddKernel.Reservoir I w A Wres S v Y d t θ η)
    (degree : ∀ x, G.degree x ≤ K*d) (U : Finset V) (bound : #U ≤ wmax+t)
    (pos : 0 < r) (fit : r+1 ≤ h) (fresh : h = r+1 → v ∉ U)
    (large : pairThreshold K θ η h r t q wmax ≤ d) :
    ∃ Z ⊆ Y, ∃ (L : LeftSelection I v U Z t q) (P : Finset (SP.Path G h)),
      (∀ p ∈ P, CommonRow I w Wres S v p) ∧
      Nonempty (Fan P v Z (bushTaboo U L.lab) (h-(r+1)) r t (q+2)) := by
  classical
  obtain ⟨children,room⟩ := max_le_iff.mp large
  obtain ⟨Z, sub, many, ⟨L⟩⟩ := select_left H degree U bound children
  obtain ⟨P, card, rows⟩ := common_rows H sub
  have size : #(bushTaboo U L.lab) ≤ (wmax+t) + ((t+1)+q) := calc
    _ ≤ #U + #(univ.map L.lab) := card_union_le ..
    _ = #U + ((t+1)+q) := by simp [LeftPlace]
    _ ≤ _ := Nat.add_le_add_right bound _
  have clean : h-(r+1) = 0 → v ∉ bushTaboo U L.lab := by
    intro hs hv
    obtain hu | hl := mem_union.mp hv
    · exact fresh (by omega) hu
    · obtain ⟨i, _, eq⟩ := mem_map.mp hl
      apply L.fresh i; rw [eq]; exact mem_insert_self ..
  have enough : tipDen K θ η t q * (fanCost (#(bushTaboo U L.lab)) h r t (q+2) * K^(h-1)) < d := by
    apply lt_of_le_of_lt _ (Nat.lt_of_succ_le room); unfold fanCost; gcongr
  exact ⟨Z, sub, L, P, fun p hp ↦ (rows p hp).1, fan_of_mass degree P v Z (bushTaboo U L.lab)
    (by omega) pos (fun p hp ↦ (rows p hp).1.start) (fun p hp ↦ (rows p hp).2) clean
    (mass_of_denominator (by omega) enough (card.symm ▸ many))⟩

/-- In addition to the `OddStep` promises, the tips are in the input reservoir
and the chosen paths are literally final blocks of its simultaneous suffix rows. -/
structure RowTrails {E : Type*} (I : OddKernel.Rows G .two h rel) (w : V) (Wres S : Finset V)
    (v : V) (Y : Finset V) (path : E → SP.Path G r) : Prop where
  tips : ∀ e, (path e).finish ∈ Y
  realized : ∀ e, ∃ (p : SP.Path G h) (hr : r ≤ h), CommonRow I w Wres S v p ∧
    StemPath.suffix p r hr = path e

/-- Extra membership and pivot certificates for the paired step. In particular,
we retain the actual small-end membership rather than assuming a phase. -/
structure PairFacts {parent : Fin t → V} (I : OddKernel.Rows G .two h rel) (w : V) (Wres S : Finset V)
    (v : V) (Y : Finset V) (B : OddStep.Pair G I.shore W parent rel r q) : Prop
    extends RowTrails I w Wres S v Y B.trails.path where
  small_rep : ∀ i, B.lab (OddStep.lRep i) ∈ I.smallEnds v
  small_leaf : ∀ a, B.lab (OddStep.leaf a) ∈ I.smallEnds v
  left_tooth_edge : G.Adj v (B.lab OddStep.lTooth)
  right_prefix : ∃ p : SP.Path G (h-(r+1)), p.start = v ∧ p.finish = B.lab OddStep.rTooth
  at_boundary : h = r+1 → B.lab OddStep.rTooth = v

/-- A naked start occurs one step farther down the common prefix; it requires
no tooth and all layers' actual tails start there. -/
structure NakedFacts {parent : Fin t → V} (I : OddKernel.Rows G .two h rel) (w : V) (Wres S : Finset V)
    (v : V) (Y : Finset V) (N : OddStep.Naked G W parent rel r) : Prop
    extends RowTrails I w Wres S v Y N.trails.path where
  child_prefix : ∃ p : SP.Path G (h-r), p.start = v ∧ p.finish = N.child

private theorem certify {E : Type*} {s : ℕ} {pre : SP.Path G s} {P : Finset (SP.Path G h)}
    {U : Finset V} {path : E → SP.Path G r} (rows : ∀ p ∈ P, CommonRow I w Wres S v p)
    (sub : Z ⊆ Y) (spec : ∀ i, TailSpec P Z U pre (path i)) : RowTrails I w Wres S v Y path where
  tips i := sub (spec i).in_Y
  realized i := by
    obtain ⟨p,hp,_,hr,_,_,eq⟩ := (spec i).realized
    exact ⟨p,hr,rows p hp,eq⟩

private theorem tip_vertex {s : ℕ} (p : StemPath G s) : p.tip ∈ p.vertices := by
  classical exact mem_image_of_mem _ (mem_univ (Fin.last s))

private theorem parent_mem (parent : Fin t ↪ V) (enumerates : Set.range parent = (S : Set V)) (i : Fin t) :
    parent i ∈ S := by
  change parent i ∈ (S : Set V); rw [← enumerates]; exact ⟨i,rfl⟩

/-- Arbitrary numbering of the `q+2` incidences. All the tips are good for all
destinations, but a *different* tail must be used for every (layer,incidence). -/
private def slot (t q : ℕ) : (Fin t × OddStep.Arm q) ↪ Fin t × Fin (q+2) :=
  (Embedding.refl _).prodMap (Fintype.equivFinOfCardEq (by simp [OddStep.Arm]; omega)).toEmbedding

open Classical in
/-- Explicit-scale bridge for any `0 < r`, `r+1 ≤ h`. The routing taboo may
have changed since extraction. Only at `h=r+1` must the pivot still be fresh
in that taboo. No separate condition is ever needed on its freshness from
the children: the child selector avoids it. -/
theorem pair_at [Fintype V] (H : OddKernel.Reservoir I w A Wres S v Y d t θ η)
    (degree : ∀ x, G.degree x ≤ K*d) (bound : #W ≤ wmax) (pos : 0 < r) (fit : r+1 ≤ h)
    (fresh : h = r+1 → v ∉ W) (large : pairThreshold K θ η h r t q wmax ≤ d)
    (parent : Fin t ↪ V) (enumerates : Set.range parent = (S : Set V)) :
    ∃ B : OddStep.Pair G I.shore W parent rel r q, PairFacts I w Wres S v Y B := by
  classical
  let U := W ∪ S
  have cap : #U ≤ wmax+t := (card_union_le ..).trans (Nat.add_le_add bound H.reps_card.le)
  have clear : h = r+1 → v ∉ U := fun eq ↦ notMem_union.mpr
    ⟨fresh eq, notMem_mono subset_union_right (H.pivot_fresh rfl)⟩
  obtain ⟨Z, sub, L, P, rows, ⟨F⟩⟩ := select_bush H degree U cap pos fit clear large
  let right := Fin.Embedding.cons F.stem (a := F.pre.tip) (by
    rintro ⟨i,eq⟩; apply F.stem_off_prefix i; rw [eq]; exact tip_vertex F.pre)
  have safeR (i) : right i ∉ bushTaboo U L.lab := by
    cases i using Fin.cases with
    | zero => exact F.anchor_fresh
    | succ i => exact F.stem_fresh i
  let lab : OddStep.Place t q ↪ V := ⟨Sum.elim right L.lab, right.injective.sumElim L.lab.injective
    (fun i b eq ↦ safeR i (eq ▸ left_blocked U L.lab b))⟩
  have old : W ⊆ bushTaboo U L.lab := subset_union_left.trans (old_blocked U L.lab)
  have newLab (b) : lab b ∉ W := by
    rcases b with i|a
    · exact fun hi ↦ safeR i (old hi)
    · exact fun ha ↦ L.fresh a (mem_insert_of_mem (mem_union_left _ ha))
  let path (e : Fin t × OddStep.Arm q) := F.tail (slot t q e)
  have off (e) {z} (hz : z ∈ (path e).foot) (b : OddStep.Place t q) : z ≠ lab b := by
    rcases b with i|a
    · cases i using Fin.cases with
      | zero => exact disjoint_iff_ne.mp (F.spec _).off_prefix _ hz _ (tip_vertex F.pre)
      | succ i => exact fun eq ↦ F.off_stems (slot t q e) i (eq ▸ hz)
    · exact disjoint_iff_ne.mp (F.spec _).clean _ hz _ (left_blocked U L.lab a)
  let T : OddStep.Trails G r W lab (fun z : Fin t × OddStep.Arm q ↦ lab (OddStep.rRep z.1)) := {
    path := path, start := fun e ↦ F.rooted (slot t q e),
    fresh := fun e i hi hw ↦ disjoint_left.mp (F.spec (slot t q e)).clean
      ((path e).vertex_mem_foot i hi) (old hw),
    off := fun e i hi b ↦ off e ((path e).vertex_mem_foot i hi) b,
    sep := fun {e f} ne i k hi hk ↦ disjoint_iff_ne.mp (F.separated ((slot t q).injective.ne ne)) _
      ((path e).vertex_mem_foot i hi) _ ((path f).vertex_mem_foot k hk) }
  have tip (e) : (path e).tip ∈ Z := (F.spec (slot t q e)).in_Y
  let B : OddStep.Pair G I.shore W parent rel r q := {
    lab := lab, fresh := newLab, right := F.adjacent, left := L.adjacent,
    phase := fun i ↦ (I.small_spec (L.small_rep i)).1, trails := T, red := by
      rintro ⟨i,(a|a|b)⟩
      · exact H.rich_to (parent_mem parent enumerates i) (sub (tip (i,.inl a)))
      · exact L.red_rep i _ (tip (i,.inr (.inl a)))
      · exact L.red_leaf b _ (tip (i,.inr (.inr b))) }
  exact ⟨B,{ toRowTrails := certify rows sub (fun e ↦ F.spec (slot t q e)),
             small_rep := L.small_rep, small_leaf := L.small_leaf, left_tooth_edge := L.tooth,
             right_prefix := ⟨F.pre,F.prefix_root,rfl⟩,
             at_boundary := fun eq ↦ F.toCleanPrefix.anchor_eq_pivot (by omega) }⟩

open Classical in
/-- Closing a naked R child with its own common start and `t` separated tails.
No child selection, no phase hypothesis and no freshness test on the pivot in
the routing taboo. The latter may in particular contain an earlier R tooth. -/
theorem naked_at [Fintype V] (H : OddKernel.Reservoir I w A Wres S v Y d t θ η)
    (degree : ∀ x, G.degree x ≤ K*d) (bound : #W ≤ wmax) (pos : 0 < r) (fit : r+1 ≤ h)
    (large : nakedThreshold K η h r t wmax ≤ d)
    (parent : Fin t ↪ V) (enumerates : Set.range parent = (S : Set V)) :
    ∃ N : OddStep.Naked G W parent rel r, NakedFacts I w Wres S v Y N := by
  classical
  let U := W ∪ S
  have cap : #U ≤ wmax+t := (card_union_le ..).trans (Nat.add_le_add bound H.reps_card.le)
  obtain ⟨P, card, rows⟩ := common_rows H (Z := Y) Subset.rfl
  have enough : η * (nakedCost (#U) h r t * K^(h-1)) < d := by
    apply lt_of_le_of_lt _ (Nat.lt_of_succ_le large); unfold nakedCost; gcongr
  obtain ⟨F⟩ := naked_of_mass degree P v Y U (s := h-r) (by omega) pos (fun p hp ↦ (rows p hp).1.start)
    (fun p hp ↦ (rows p hp).2) (fun he ↦ by omega) (mass_of_denominator (by omega) enough (card.symm ▸ H.size))
  let T : OddStep.Trails G r W (fun _ : Unit ↦ F.pre.tip) (fun _ : Fin t ↦ F.pre.tip) := {
    path := F.tail, start := F.rooted,
    fresh := fun e i hi hw ↦ disjoint_left.mp (F.spec e).clean ((F.tail e).vertex_mem_foot i hi) (mem_union_left _ hw),
    off := fun e i hi _ ↦ disjoint_iff_ne.mp (F.spec e).off_prefix _ ((F.tail e).vertex_mem_foot i hi) _ (tip_vertex F.pre),
    sep := fun {e f} ne i k hi hk ↦ disjoint_iff_ne.mp (F.separated ne) _ ((F.tail e).vertex_mem_foot i hi) _
      ((F.tail f).vertex_mem_foot k hk) }
  let N : OddStep.Naked G W parent rel r := {
    child := F.pre.tip, fresh := fun hw ↦ F.anchor_fresh (mem_union_left _ hw), trails := T,
    red := fun i ↦ H.rich_to (parent_mem parent enumerates i) (F.spec i).in_Y }
  exact ⟨N,{ toRowTrails := certify (fun p hp ↦ (rows p hp).1) Subset.rfl F.spec,
             child_prefix := ⟨F.pre,F.prefix_root,rfl⟩ }⟩

/-- In particular, `OddChildren.enumerate H.reps_card` is an admissible
parent labelling. A caller with its own layer order can pass that instead. -/
theorem range_enumerate (card : #S = t) : Set.range (OddChildren.enumerate card) = (S : Set V) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩; exact OddChildren.enumerate_mem card i
  · intro hx
    refine ⟨S.equivFinOfCardEq card ⟨x,hx⟩,?_⟩
    exact congrArg Subtype.val ((S.equivFinOfCardEq card).symm_apply_apply ⟨x,hx⟩)

open Classical in
/-- Uniform §4 paired step. Just the two length inequalities suffice: no
parity or ambient bipartition assumption enters this local bridge. All new
labels and positive coordinates avoid `W` (and we reserve `S` internally).
In particular `W` is free to include the old hub. -/
theorem pair (j k K θ η t q wmax : ℕ) (lo : j < k) (hi : k ≤ 2*j-3) :
    ∃ d₀ : ℕ, ∀ {d : ℕ}, d₀ ≤ d → ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      {rel : V → V → Prop} (I : OddKernel.Rows G .two (j-2) rel) {w v : V} {A W S Y : Finset V},
      OddKernel.Reservoir I w A W S v Y d t θ η → (∀ x, G.degree x ≤ K*d) → #W ≤ wmax →
      ∀ parent : Fin t ↪ V, Set.range parent = (S : Set V) →
        Nonempty (OddStep.Pair G I.shore W parent rel (k-j) q) := by
  classical
  refine ⟨pairThreshold K θ η (j-2) (k-j) t q wmax,?_⟩
  intro d hd V inst G rel I w v A W S Y H deg hw parent en
  obtain ⟨B,_⟩ := pair_at H deg hw (by omega : 0 < k-j) (by omega)
    (fun _ ↦ notMem_mono subset_union_left (H.pivot_fresh rfl)) hd parent en
  exact ⟨B⟩

open Classical in
/-- Uniform closing step. Unlike the zero-prefix case for the paired tooth,
a naked child has positive prefix length, so the routing taboo can be enlarged
arbitrarily within the budget, even to contain the pivot. -/
theorem naked (j k K θ η t wmax : ℕ) (lo : j < k) (hi : k ≤ 2*j-3) :
    ∃ d₀ : ℕ, ∀ {d : ℕ}, d₀ ≤ d → ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      {rel : V → V → Prop} (I : OddKernel.Rows G .two (j-2) rel) {w v : V} {A Wres S Y W : Finset V},
      OddKernel.Reservoir I w A Wres S v Y d t θ η → (∀ x, G.degree x ≤ K*d) → #W ≤ wmax →
      ∀ parent : Fin t ↪ V, Set.range parent = (S : Set V) → Nonempty (OddStep.Naked G W parent rel (k-j)) := by
  refine ⟨nakedThreshold K η (j-2) (k-j) t wmax,?_⟩
  intro d hd V inst G rel I w v A Wres S Y W H deg hw parent en
  obtain ⟨N,_⟩ := naked_at H deg hw (by omega : 0 < k-j) (by omega) hd parent en
  exact ⟨N⟩

open Classical in
/-- One threshold for both alternatives, retaining the common-row and pivot
certificates. `rel` is quantified *after* the threshold and may for instance
be `SP.Rich G j amp` for any final amplitude. -/
theorem steps (j k K θ η t q wmax : ℕ) (lo : j < k) (hi : k ≤ 2*j-3) :
    ∃ d₀ : ℕ, ∀ {d : ℕ}, d₀ ≤ d → ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
      {rel : V → V → Prop} (I : OddKernel.Rows G .two (j-2) rel) {w v : V} {A W S Y : Finset V},
      OddKernel.Reservoir I w A W S v Y d t θ η → (∀ x, G.degree x ≤ K*d) → #W ≤ wmax →
      ∀ parent : Fin t ↪ V, Set.range parent = (S : Set V) →
        (∃ B : OddStep.Pair G I.shore W parent rel (k-j) q, PairFacts I w W S v Y B) ∧
        (∃ N : OddStep.Naked G W parent rel (k-j), NakedFacts I w W S v Y N) := by
  classical
  refine ⟨max (pairThreshold K θ η (j-2) (k-j) t q wmax) (nakedThreshold K η (j-2) (k-j) t wmax),?_⟩
  intro d hd V inst G rel I w v A W S Y H deg hw parent en
  obtain ⟨hp,hn⟩ := max_le_iff.mp hd
  have pos : 0 < k-j := by omega
  have fit : (k-j)+1 ≤ j-2 := by omega
  exact ⟨pair_at H deg hw pos fit (fun _ ↦ notMem_mono subset_union_left (H.pivot_fresh rfl)) hp parent en,
         naked_at H deg hw pos fit hn parent en⟩

end
end Erdos571.OddSubcritical
