import Submission.OddCriticalPacking
import Submission.OddStep

/-!
# The critical `k = 2j-1` routing step

`buffer` and `naked` take a split-one reservoir of height `j-1` and actual
`SP.Rich` promises. They return checked `OddStep` objects with exact-length
simple suffixes and all label/coordinate separation obligations. Only the rich
hops are deferred. The thresholds are uniform over hosts and over *larger*
amplitudes; in particular, the degree threshold does not grow with the final
richness budget. `buffer_with_facts` also certifies the singleton stem edges,
reservoir membership of every tip, the actual buffered scaffolds, and
avoidance of the auxiliary hub. The routing taboo `W` may be enlarged after
reservoir extraction: no identity with its own `Wres` parameter is needed.
-/

namespace Erdos571.OddCritical
open Finset Function OddBush OddBush.StemPath
noncomputable section
universe u
variable {V : Type*} {G : SimpleGraph V} {m q r : ℕ} {w : V} {W Y : Finset V} {R : V → V → Prop}

/-- Facts about the auxiliary bucket hub and the chosen true singletons not
required as fields by `OddStep.Buffer`. There is *no* assertion `hub ∉ W`. -/
structure BufferFacts {shore W₀ : Finset V} {parent : Fin m → V} (w : V) (Y : Finset V)
    (B : OddStep.Buffer G shore W₀ parent R r q) : Prop where
  tooth_edge : G.Adj w (B.lab (.inl 0))
  naked_edges : ∀ a, G.Adj w (B.lab (.inr a))
  tips : ∀ z, (B.trails.path z).finish ∈ Y
  hub_prefix : ∃ p : SP.Path G (r-1), p.start = w ∧ p.finish = B.hub
  scaffolded : ∀ i : Fin m, ScaffoldAt G (r-1) w B.hub (B.trails.path (i,.inr (.inl ()))).finish
  hub_off_labels : ∀ b, B.lab b ≠ B.hub
  hub_off_trails : ∀ z i, 0 < i.val → (B.trails.path z).val i ≠ B.hub

private abbrev Extra (m q : ℕ) := Fin m × Option (Fin q)

/-- Change the `Buffer.lab` layout to private representatives + singleton choices. -/
private def labelKey (m q : ℕ) : (Fin (m+1) ⊕ Fin q) ↪ (Fin m ⊕ Fin (q+1)) := by
  let f : (Fin (m+1) ⊕ Fin q) → (Fin m ⊕ Fin (q+1)) :=
    Sum.elim (Fin.cases (.inr 0) Sum.inl) (fun a ↦ .inr a.succ)
  let g : (Fin m ⊕ Fin (q+1)) → (Fin (m+1) ⊕ Fin q) :=
    Sum.elim (fun i ↦ .inl i.succ) (Fin.cases (.inl 0) Sum.inr)
  refine ⟨f,(show LeftInverse g f from ?_).injective⟩
  rintro (i|a)
  · cases i using Fin.cases <;> rfl
  · rfl

/-- Change the `Buffer.trails` layout to buffered slots + ordinary slots. -/
private def routeKey (m q : ℕ) : (Fin m × OddStep.Arm q) ↪ (Fin m ⊕ Extra m q) := by
  let f : (Fin m × OddStep.Arm q) → (Fin m ⊕ Extra m q) := fun (i,z) ↦
    match z with
    | .inl _ => .inr (i,none)
    | .inr (.inl _) => .inl i
    | .inr (.inr a) => .inr (i,some a)
  let g : (Fin m ⊕ Extra m q) → (Fin m × OddStep.Arm q)
    | .inl i => (i,.inr (.inl ()))
    | .inr (i,none) => (i,.inl ())
    | .inr (i,some a) => (i,.inr (.inr a))
  refine ⟨f,(show LeftInverse g f from ?_).injective⟩
  rintro ⟨i,(⟨⟩|⟨⟩|a)⟩ <;> rfl

private theorem old_mem {q : ℕ} {b : V} {a : Fin (q+1) ↪ V} : W ⊆ protectedSet W b a := by
  classical
  exact fun _ h ↦ mem_insert_of_mem (mem_union_left _ h)

private theorem pick_mem {q : ℕ} {b : V} (a : Fin (q+1) ↪ V) (i : Fin (q+1)) :
    a i ∈ protectedSet W b a := by
  classical
  exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))

private theorem hub_mem {q : ℕ} {b : V} {a : Fin (q+1) ↪ V} : b ∈ protectedSet W b a := by
  classical
  exact mem_insert_self ..

/-- Assemble a buffer using a different actual suffix for every required slot.
Only the middle suffix at each private representative needs to reach the hub's
bucket; all other suffixes have their endpoints in the common rich set. -/
private theorem as_buffer (F : Packed G w W Y R r m q (fun z : Extra m q ↦ z.1))
    (shore W₀ : Finset V) (old : W₀ ⊆ W) (phase : Y ⊆ shore) (parent : Fin m → V)
    (parents : ∀ i, ∀ y ∈ Y, R (parent i) y) :
    ∃ B : OddStep.Buffer G shore W₀ parent R r q, BufferFacts w Y B := by
  classical
  let x := fun i ↦ (F.middle i).root
  have cleanX (i) : x i ∉ protectedSet W F.hub F.pick := disjoint_left.mp (F.middle_clear i) (root_mem _)
  have distinct (i a) : x i ≠ F.pick a := fun e ↦ cleanX i (e ▸ pick_mem F.pick a)
  have inj : Injective x := by
    intro i k eq; by_contra ne
    exact disjoint_iff_ne.mp (F.middle_sep ne) _ (root_mem _) _ (root_mem _) eq
  let whole : (Fin m ⊕ Fin (q+1)) ↪ V := ⟨Sum.elim x F.pick, by
    rintro (i|a) (k|b) eq
    · exact congrArg Sum.inl (inj eq)
    · exact (distinct i b eq).elim
    · exact (distinct k a eq.symm).elim
    · exact congrArg Sum.inr (F.pick.injective eq)⟩
  let lab := (labelKey m q).trans whole
  have newLab (b) : whole b ∉ W₀ := by
    rcases b with i | a
    · exact fun h ↦ cleanX i (old_mem (old h))
    · exact fun h ↦ F.pick_fresh a (old h)
  have noHub (b) : whole b ≠ F.hub := by
    rcases b with i | a
    · exact fun e ↦ cleanX i (e ▸ hub_mem)
    · exact F.hub_distinct a
  let p : (Fin m ⊕ Extra m q) → StemPath G r := Sum.elim F.middle F.extra
  have tips (z) : (p z).tip ∈ F.common := by
    rcases z with i|e
    · exact F.middle_tip i
    · exact F.extra_tip e
  have clear (z) : Disjoint (p z).foot (protectedSet W F.hub F.pick) := by
    rcases z with i|e
    · exact disjoint_of_subset_left (pos_sub _) (F.middle_clear i)
    · exact F.extra_clear e
  have noX (z) (k) : x k ∉ (p z).foot := by
    rcases z with i|e
    · by_cases he : i = k
      · subst k; exact root_off _
      · exact fun h ↦ disjoint_left.mp (F.middle_sep he) (pos_sub _ h) (root_mem _)
    · exact fun h ↦ disjoint_left.mp (F.extra_middle e k) h (root_mem _)
  have sep : Pairwise (fun a b ↦ Disjoint (p a).foot (p b).foot) := by
    rintro (i|e) (k|f) ne
    · exact (F.middle_sep (fun h ↦ ne (congrArg Sum.inl h))).mono (pos_sub _) (pos_sub _)
    · exact disjoint_of_subset_left (pos_sub _) (F.extra_middle f i).symm
    · exact disjoint_of_subset_right (pos_sub _) (F.extra_middle e k)
    · exact F.extra_sep (fun h ↦ ne (congrArg Sum.inr h))
  let key := routeKey m q
  have rooted (z : Fin m × OddStep.Arm q) : (p (key z)).root = x z.1 := by
    rcases z with ⟨i,(a|a|b)⟩
    · exact F.rooted (i,none)
    · rfl
    · exact F.rooted (i,some b)
  have off (z) {v} (hv : v ∈ (p z).foot) (b) : v ≠ whole b := by
    rcases b with i|a
    · exact fun e ↦ noX z i ((show v = x i from e) ▸ hv)
    · exact fun e ↦ disjoint_left.mp (clear z) hv (e ▸ pick_mem F.pick a)
  let T : OddStep.Trails G r W₀ lab (fun z : Fin m × OddStep.Arm q ↦ lab (.inl z.1.succ)) := {
    path := fun z ↦ p (key z)
    start := rooted
    fresh := fun z i hi h ↦ disjoint_left.mp (clear _) ((p (key z)).vertex_mem_foot i hi) (old_mem (old h))
    off := fun z i hi b ↦ off _ ((p (key z)).vertex_mem_foot i hi) (labelKey m q b)
    sep := fun {e f} ne i k hi hk ↦ disjoint_iff_ne.mp (sep (key.injective.ne ne)) _
      ((p (key e)).vertex_mem_foot i hi) _ ((p (key f)).vertex_mem_foot k hk) }
  let B : OddStep.Buffer G shore W₀ parent R r q := {
    lab := lab, fresh := fun b ↦ newLab (labelKey m q b), right := F.middle_link,
    trails := T, hub := F.hub, hub_adj := F.buffered,
    phase := fun i ↦ phase (F.common_sub (F.middle_tip i)),
    red_parent := fun i ↦ parents i _ (F.common_sub (F.extra_tip (i,none))),
    red_leaf := fun i a ↦ F.red a.succ _ (F.extra_tip (i,some a)) }
  exact ⟨B,F.neighbor 0,fun a ↦ F.neighbor a.succ,fun z ↦ F.common_sub (tips (key z)),
    F.hub_prefix,F.scaffolded,fun b ↦ noHub (labelKey m q b),fun z i hi e ↦ disjoint_left.mp (clear _) ((p (key z)).vertex_mem_foot i hi)
      (e ▸ hub_mem)⟩

/-- A naked child is a single high first neighbor. Every parent slot uses the
same start and a separate actual suffix, with separated positive coordinates. -/
private theorem as_naked (F : Packed G w W Y R r 1 0 (fun _ : Fin m ↦ 0)) (W₀ : Finset V)
    (old : W₀ ⊆ W) (parent : Fin m → V) (parents : ∀ i, ∀ y ∈ Y, R (parent i) y) :
    Nonempty (OddStep.Naked G W₀ parent R r) := by
  let x := (F.middle 0).root
  let T : OddStep.Trails G r W₀ (fun _ : Unit ↦ x) (fun _ : Fin m ↦ x) := {
    path := F.extra, start := F.rooted,
    fresh := fun e i hi h ↦ disjoint_left.mp (F.extra_clear e) ((F.extra e).vertex_mem_foot i hi) (old_mem (old h)),
    off := fun e i hi _ ↦ disjoint_iff_ne.mp (F.extra_middle e 0) _ ((F.extra e).vertex_mem_foot i hi) _ (root_mem _),
    sep := fun {e f} ne i k hi hk ↦ disjoint_iff_ne.mp (F.extra_sep ne) _ ((F.extra e).vertex_mem_foot i hi)
      _ ((F.extra f).vertex_mem_foot k hk) }
  exact ⟨{ child := x, fresh := fun h ↦ disjoint_left.mp (F.middle_clear 0) (root_mem _) (old_mem (old h)),
           trails := T, red := fun i ↦ parents i _ (F.common_sub (F.extra_tip i)) }⟩

open Classical in
/-- Feed the concrete row degrees and reachability from the reservoir into
`pack`, always reserving the retained representatives in addition to `W`. -/
private theorem from_reservoir (n K η θ wmax m l q M : ℕ) :
    ∃ d₀ amp₀ : ℕ, ∀ {d amp : ℕ}, d₀ ≤ d → amp₀ ≤ amp →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
        (I : OddKernel.Rows G .one (n+1) (SP.Rich G (n+2) amp)) {w v : V} {A Wres S Y W : Finset V},
        OddKernel.Reservoir I w A Wres S v Y d m θ η → (∀ x, G.degree x ≤ K*d) → #W ≤ wmax →
        ∀ {E : Type} [Fintype E] (idx : E → Fin l), Fintype.card E ≤ M →
          Nonempty (Packed G w (W ∪ S) Y (SP.Rich G (n+2) amp) (n+1) l q idx) := by
  classical
  obtain ⟨d₀,amp₀,go⟩ := pack n K η θ (wmax+m) l q M
  refine ⟨d₀,amp₀,?_⟩
  intro d amp hd ha V inst G I w v A Wres S Y W H deg hw E instE idx slots
  obtain rfl : v = w := H.location
  exact go hd ha G v (W ∪ S) Y deg ((card_union_le ..).trans (Nat.add_le_add hw H.reps_card.le)) H.subset_gamma H.size
    (fun y hy ↦ by simpa only [OddKernel.Split.extra,zero_add,pow_one,OddKernel.gamma_one] using H.red_degree_in_gamma hy)
    idx slots

open Classical in
/-- Critical buffer, including the extra certificates `BufferFacts`. `parent`
need only take its values in `S` (so any enumeration of `S` works). The same
constants work on *all* finite hosts, including at the boundary `j=2`. -/
theorem buffer_with_facts (j K η θ m q wmax : ℕ) (hj : 2 ≤ j) :
    ∃ d₀ amp₀ : ℕ, ∀ {d amp : ℕ}, d₀ ≤ d → amp₀ ≤ amp →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
        (I : OddKernel.Rows G .one (j-1) (SP.Rich G j amp)) {w v : V} {A Wres S Y W : Finset V},
        OddKernel.Reservoir I w A Wres S v Y d m θ η → (∀ x, G.degree x ≤ K*d) → #W ≤ wmax →
        Y ⊆ I.shore → ∀ parent : Fin m → V, (∀ i, parent i ∈ S) →
          ∃ B : OddStep.Buffer G I.shore W parent (SP.Rich G j amp) (j-1) q, BufferFacts w Y B := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, j = n+2 := ⟨j-2,by omega⟩
  obtain ⟨d₀,amp₀,go⟩ := from_reservoir n K η θ wmax m m q (m*(q+1))
  refine ⟨d₀,amp₀,?_⟩
  intro d amp hd ha V inst G I w v A Wres S Y W H deg hw phase parent hp
  obtain ⟨F⟩ := go hd ha G I H deg hw (fun z : Extra m q ↦ z.1) (by simp [Extra])
  exact as_buffer F _ W subset_union_left phase parent (fun i _ hy ↦ H.rich_to (hp i) hy)

open Classical in
/-- Uniform §5 bridge from a split-one reservoir to the shared `OddStep.Buffer`
API at `k=2j-1`. There is no degree test involving the final amplitude `amp`. -/
theorem buffer (j K η θ m q wmax : ℕ) (hj : 2 ≤ j) :
    ∃ d₀ amp₀ : ℕ, ∀ {d amp : ℕ}, d₀ ≤ d → amp₀ ≤ amp →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
        (I : OddKernel.Rows G .one (j-1) (SP.Rich G j amp)) {w v : V} {A Wres S Y W : Finset V},
        OddKernel.Reservoir I w A Wres S v Y d m θ η → (∀ x, G.degree x ≤ K*d) → #W ≤ wmax →
        Y ⊆ I.shore → ∀ parent : Fin m → V, (∀ i, parent i ∈ S) →
          Nonempty (OddStep.Buffer G I.shore W parent (SP.Rich G j amp) (j-1) q) := by
  obtain ⟨d₀,amp₀,go⟩ := buffer_with_facts j K η θ m q wmax hj
  refine ⟨d₀,amp₀,?_⟩
  intro d amp hd ha V inst G I w v A Wres S Y W H deg hw phase parent hp
  obtain ⟨B,-⟩ := go hd ha G I H deg hw phase parent hp
  exact ⟨B⟩

open Classical in
/-- Uniform naked-child bridge for the same critical length. Uses one high
first neighbor (the removed tooth is auxiliary) and `m` separated tails to
the common rich set. This closing step does not need `Y ⊆ I.shore`. -/
theorem naked (j K η θ m wmax : ℕ) (hj : 2 ≤ j) :
    ∃ d₀ amp₀ : ℕ, ∀ {d amp : ℕ}, d₀ ≤ d → amp₀ ≤ amp →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V)
        (I : OddKernel.Rows G .one (j-1) (SP.Rich G j amp)) {w v : V} {A Wres S Y W : Finset V},
        OddKernel.Reservoir I w A Wres S v Y d m θ η → (∀ x, G.degree x ≤ K*d) → #W ≤ wmax →
        ∀ parent : Fin m → V, (∀ i, parent i ∈ S) →
          Nonempty (OddStep.Naked G W parent (SP.Rich G j amp) (j-1)) := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, j = n+2 := ⟨j-2,by omega⟩
  obtain ⟨d₀,amp₀,go⟩ := from_reservoir n K η θ wmax m 1 0 m
  refine ⟨d₀,amp₀,?_⟩
  intro d amp hd ha V inst G I w v A Wres S Y W H deg hw parent hp
  obtain ⟨F⟩ := go hd ha G I H deg hw (fun _ : Fin m ↦ 0) (by simp)
  exact as_naked F W subset_union_left parent (fun i _ hy ↦ H.rich_to (hp i) hy)

end
end Erdos571.OddCritical
