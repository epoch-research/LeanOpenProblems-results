import FormalConjecturesUtil

/-! # Lifting a seeded subdivision core through a finite dummy reservoir

`lift` assigns the vertices of the one-sided port compiler in an ordinary host graph. The
analytic construction of the pools and the extraction of the root core are NOT assumptions about
the compiler itself: their finite output is represented by `Seed` and explicit reservoir bounds.
`lift_of_choices` also works directly with two local choice lemmas. No `Fintype V`, choice of a
default host vertex, or lower bound on the number of incident lines/slots is needed.
-/

open Finset Function
open scoped Classical

namespace Erdos713.ReservoirLift

variable {P T V : Type*} {m : ℕ}

abbrev Flag (inc : P → T → Prop) := {e : P × T // inc e.1 e.2}

/-- The union of the selected lists over the whole dummy reservoir, not just the final dummies. -/
noncomputable def mask (D : V → Finset V) (W : V → V → V → Finset V) (a x : V) : Finset V :=
  (D a).biUnion (W a x)

/-- Ordinary-host root core: roots and incident ports are all different, even across sorts. -/
structure Seed (inc : P → T → Prop) (G : SimpleGraph V) (U : V → Finset V)
    (M : V → V → Finset V) where
  anchor : P → V
  line : T → V
  port : Flag inc → V
  inj : Injective (Sum.elim (Sum.elim anchor line) port)
  port_mem : ∀ e, port e ∈ U (anchor e.1.1)
  port_line : ∀ e, G.Adj (port e) (line e.1.2)
  apart : ∀ e f, e.1.1 = f.1.1 → e ≠ f →
    Disjoint (M (anchor e.1.1) (port e)) (M (anchor f.1.1) (port f))

/-- Faithful to the four vertex constructors, but independent of any particular compiler module. -/
inductive Label (P T : Type*) (m : ℕ) where
  | port (p : P) (side : Bool) (i : Fin m)
  | anchor (p : P)
  | line (l : T)
  | mark (p : P) (i j : Fin m) (k : Fin 5)
  deriving DecidableEq, Fintype

abbrev BaseKey (P T : Type*) (m : ℕ) := (P ⊕ T) ⊕ (P × Fin m)
abbrev PacketKey (m : ℕ) := Fin m ⊕ (Fin m × Fin m × Fin 5)

/-- Regroup the roles in the order used in the proof: roots and actives first, then one
    packet of dummies and markers per point. -/
def Label.keys : Label P T m ≃ (BaseKey P T m ⊕ (P × PacketKey m)) where
  toFun
    | .anchor p => .inl (.inl (.inl p))
    | .line l => .inl (.inl (.inr l))
    | .port p true i => .inl (.inr (p,i))
    | .port p false j => .inr (p,.inl j)
    | .mark p i j k => .inr (p,.inr (i,j,k))
  invFun
    | .inl (.inl (.inl p)) => .anchor p
    | .inl (.inl (.inr l)) => .line l
    | .inl (.inr (p,i)) => .port p true i
    | .inr (p,.inl j) => .port p false j
    | .inr (p,.inr (i,j,k)) => .mark p i j k
  left_inv
    | .anchor _ | .line _ | .port _ true _ | .port _ false _ | .mark _ _ _ _ => rfl
  right_inv
    | .inl (.inl (.inl _)) | .inl (.inl (.inr _)) | .inl (.inr (_,_)) |
      .inr (_,.inl _) | .inr (_,.inr (_,_,_)) => rfl

def baseSize (P T : Type*) [Fintype P] [Fintype T] (m : ℕ) : ℕ := Fintype.card (BaseKey P T m)
def graphSize (P T : Type*) [Fintype P] [Fintype T] (m : ℕ) : ℕ :=
  baseSize P T m + Fintype.card P * Fintype.card (PacketKey m)

lemma graphSize_eq [Fintype P] [Fintype T] : graphSize P T m = Fintype.card (Label P T m) := by
  rw [Fintype.card_congr (Label.keys (P := P) (T := T) (m := m))]; simp [graphSize, baseSize]

lemma graphSize_formula [Fintype P] [Fintype T] : graphSize P T m =
    (Fintype.card P + Fintype.card T + Fintype.card P * m) +
      Fintype.card P * (m + m * (m * 5)) := by simp [graphSize, baseSize, BaseKey, PacketKey]

/-- An injection and *all* required port-anchor, designated port-line, and marker-port edges. -/
structure Output (inc : P → T → Prop) (slot : P → T → Fin m) (G : SimpleGraph V) where
  val : Label P T m ↪ V
  port_anchor : ∀ p side i, G.Adj (val (.port p side i)) (val (.anchor p))
  port_line : ∀ p l, inc p l → G.Adj (val (.port p true (slot p l))) (val (.line l))
  mark_active : ∀ p i j k, G.Adj (val (.mark p i j k)) (val (.port p true i))
  mark_dummy : ∀ p i j k, G.Adj (val (.mark p i j k)) (val (.port p false j))

namespace Output
variable {inc : P → T → Prop} {slot : P → T → Fin m} {G : SimpleGraph V}
variable (o : Output inc slot G)
abbrev anchor (p : P) := o.val (.anchor p)
abbrev line (l : T) := o.val (.line l)
abbrev port (p : P) (side : Bool) (i : Fin m) := o.val (.port p side i)
abbrev mark (p : P) (i j : Fin m) (k : Fin 5) := o.val (.mark p i j k)

/-- Vertex-inequality predicate usable directly by a different encoding of the role labels. -/
lemma vertex_ne {u v : Label P T m} (h : u ≠ v) : o.val u ≠ o.val v := o.val.injective.ne h
@[simp] lemma val_eq_iff {u v : Label P T m} : o.val u = o.val v ↔ u = v := o.val.injective.eq_iff
end Output

/-- Exactly the four generating edge families, in one orientation. -/
inductive Step (inc : P → T → Prop) (slot : P → T → Fin m) : Label P T m → Label P T m → Prop where
  | port_anchor (p s i) : Step inc slot (.port p s i) (.anchor p)
  | port_line (p l) (h : inc p l) : Step inc slot (.port p true (slot p l)) (.line l)
  | mark_active (p i j k) : Step inc slot (.mark p i j k) (.port p true i)
  | mark_dummy (p i j k) : Step inc slot (.mark p i j k) (.port p false j)

/-- Undirected compiler graph on the abstract labels. -/
def graph (inc : P → T → Prop) (slot : P → T → Fin m) : SimpleGraph (Label P T m) where
  Adj u v := Step inc slot u v ∨ Step inc slot v u
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨by intro v h; rcases h with h|h <;> cases h⟩

variable {inc : P → T → Prop} {slot : P → T → Fin m} {G : SimpleGraph V}

lemma Output.map_step (o : Output inc slot G) {u v} (h : Step inc slot u v) : G.Adj (o.val u) (o.val v) := by
  cases h with
  | port_anchor => apply o.port_anchor
  | port_line _ _ h => exact o.port_line _ _ h
  | mark_active => apply o.mark_active
  | mark_dummy => apply o.mark_dummy

def Output.copy (o : Output inc slot G) : (graph inc slot).Copy G where
  toHom := ⟨o.val, fun h ↦ h.elim o.map_step (fun h' ↦ (o.map_step h').symm)⟩
  injective' := o.val.injective

/-- Adapter for another compiler vertex type: decode distinct labels and check its edges are among
    the four undirected generating families. No induced/nonedge condition is required. -/
def Output.copyOf {S : Type*} (o : Output inc slot G) (H : SimpleGraph S) (decode : S ↪ Label P T m)
    (edges : ∀ {v w}, H.Adj v w → (graph inc slot).Adj (decode v) (decode w)) : H.Copy G :=
  o.copy.comp ⟨⟨decode, edges⟩, decode.injective⟩

/-- The output preserves the preselected core, and records the provenance of the chosen labels. -/
structure Realizes {U D : V → Finset V} {W : V → V → V → Finset V}
    (s : Seed inc G U (mask D W)) (o : Output inc slot G) : Prop where
  anchor_eq : ∀ p, o.anchor p = s.anchor p
  line_eq : ∀ l, o.line l = s.line l
  port_eq : ∀ e : Flag inc, o.port e.1.1 true (slot e.1.1 e.1.2) = s.port e
  active_mem : ∀ p i, o.port p true i ∈ U (s.anchor p)
  dummy_mem : ∀ p j, o.port p false j ∈ D (s.anchor p)
  mark_mem : ∀ p i j k, o.mark p i j k ∈ W (s.anchor p) (o.port p true i) (o.port p false j)

/- ## A finite extension lemma

The partial assignment may start nonempty. `Good` contains all prescribed-value constraints;
`Rel` is a symmetric compatibility test (it can include inequality). No ambient vertex is needed
when a type of roles is empty.
-/
private theorem fill {I A : Type*} [Fintype I] (Good : I → A → Prop) (Rel : I → A → I → A → Prop)
    (sym : ∀ {i x j y}, Rel i x j y → Rel j y i x)
    (start : Finset I) (f₀ : start → A) (g₀ : ∀ i, Good i.1 (f₀ i))
    (r₀ : ∀ i j, i ≠ j → Rel i.1 (f₀ i) j.1 (f₀ j))
    (next : ∀ (t : Finset I), start ⊆ t → ∀ (f : t → A), (∀ i, Good i.1 (f i)) →
      (∀ i j, i ≠ j → Rel i.1 (f i) j.1 (f j)) → ∀ i ∉ t,
      ∃ x, Good i x ∧ ∀ j, Rel i x j.1 (f j)) :
    ∃ f : I → A, (∀ i, Good i (f i)) ∧ ∀ i j, i ≠ j → Rel i (f i) j (f j) := by
  classical
  let Can (t : Finset I) := ∃ f : t → A, (∀ i, Good i.1 (f i)) ∧
    ∀ i j, i ≠ j → Rel i.1 (f i) j.1 (f j)
  have claim (e : Finset I) : Can (start ∪ e) := by
    induction e using Finset.induction_on with
    | empty => simpa using (show Can start from ⟨f₀, g₀, r₀⟩)
    | @insert i e _ ih =>
      rw [Finset.union_insert]
      let t := start ∪ e
      change Can (insert i t)
      by_cases hi : i ∈ t
      · simpa [Finset.insert_eq_of_mem hi] using ih
      obtain ⟨f, hg, hr⟩ := ih
      obtain ⟨x, hx, hrel⟩ := next t Finset.subset_union_left f hg hr i hi
      let f' (j : ↥(insert i t)) := if h : j.1 ∈ t then f ⟨j.1,h⟩ else x
      have cases' (j : ↥(insert i t)) : (∃ a : t, j.1 = a.1 ∧ f' j = f a) ∨ (j.1 = i ∧ f' j = x) := by
        by_cases h : j.1 ∈ t
        · exact .inl ⟨⟨j.1,h⟩,rfl, by simp [f',h]⟩
        · exact .inr ⟨(Finset.mem_insert.mp j.2).resolve_right h, by simp [f',h]⟩
      refine ⟨f', ?_, ?_⟩
      · intro j
        obtain ⟨a, h, hh⟩ | ⟨h, hh⟩ := cases' j
        · rw [h, hh]; exact hg a
        · rw [h, hh]; exact hx
      · intro j k hjk
        have ne : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
        obtain ⟨a, ha, hfa⟩ | ⟨ha, hfa⟩ := cases' j <;>
          obtain ⟨b, hb, hfb⟩ | ⟨hb, hfb⟩ := cases' k <;> rw [ha, hb, hfa, hfb]
        · exact hr a b (fun h ↦ ne (ha.trans ((congrArg Subtype.val h).trans hb.symm)))
        · exact sym (hrel a)
        · exact hrel b
        · exact (ne (ha.trans hb.symm)).elim
  have hall : start ∪ (univ : Finset I) = univ := by ext; simp
  obtain ⟨f,hg,hr⟩ : Can univ := hall ▸ claim univ
  exact ⟨fun i ↦ f ⟨i,mem_univ _⟩, fun i ↦ hg ⟨i,mem_univ _⟩,
    fun i j h ↦ hr ⟨i,mem_univ _⟩ ⟨j,mem_univ _⟩ (fun he ↦ h (congrArg Subtype.val he))⟩

/-- Single fresh active avoiding `B` and conflicting masks at the same anchor. -/
def ActiveChoice (m cap : ℕ) (U : V → Finset V) (M : V → V → Finset V) (a : V) : Prop :=
  ∀ B X : Finset V, B.card < cap → X ⊆ U a → X.card ≤ m →
    ∃ x ∈ U a, x ∉ B ∧ ∀ y ∈ X, Disjoint (M a x) (M a y)

/-- A conflict can include `x` itself. There is no condition on conflicts at different anchors. -/
noncomputable def conflicts (U : V → Finset V) (M : V → V → Finset V) (a y : V) : Finset V :=
  (U a).filter fun x ↦ ¬ Disjoint (M a x) (M a y)

lemma activeChoice_of_bound {U : V → Finset V} {M : V → V → Finset V} {a : V} {cap u : ℕ}
    (room : cap + m*u ≤ (U a).card) (load : ∀ y ∈ U a, (conflicts U M a y).card ≤ u) :
    ActiveChoice m cap U M a := by
  classical
  intro B X hB hX hc
  let bad := X.biUnion (conflicts U M a)
  have hd : bad.card ≤ X.card * u := card_biUnion_le_card_mul _ _ _ (fun y hy ↦ load y (hX hy))
  have hmu := Nat.mul_le_mul_right u hc
  have hu := card_union_le B bad
  obtain ⟨x,hx,hf⟩ := exists_mem_notMem_of_card_lt_card (s := B ∪ bad) (t := U a) (by omega)
  refine ⟨x,hx,fun hb ↦ hf (mem_union_left _ hb),?_⟩
  intro y hy
  by_contra h
  exact hf (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,h⟩⟩))

/-- The two pieces of a new point packet use actual dummies/lists. -/
def PacketOK (D : V → Finset V) (W : V → V → V → Finset V) (a : V) (x : Fin m → V)
    (f : PacketKey m ↪ V) : Prop :=
  (∀ j, f (.inl j) ∈ D a) ∧ ∀ i j k, f (.inr (i,j,k)) ∈ W a (x i) (f (.inl j))

/-- Local packet oracle; `B` includes every active in the host and all earlier packets. -/
def PacketChoice (m cap : ℕ) (U D : V → Finset V) (W : V → V → V → Finset V) (a : V) : Prop :=
  ∀ x : Fin m → V, (∀ i, x i ∈ U a) →
    (∀ i j, i ≠ j → Disjoint (mask D W a (x i)) (mask D W a (x j))) →
    ∀ B : Finset V, B.card ≤ cap → ∃ f : PacketKey m ↪ V, PacketOK D W a x f ∧ ∀ k, f k ∉ B

/-- Only the per-row clauses of cleanliness needed below. The additional condition `x ∉ D a`
    is harmless but unnecessary: the blocked set in the global construction includes all actives. -/
structure ListsAt (U D : V → Finset V) (W : V → V → V → Finset V) (a : V) : Prop where
  five : ∀ x ∈ U a, ∀ z ∈ D a, (W a x z).card = 5
  offD : ∀ x ∈ U a, ∀ z ∈ D a, Disjoint (W a x z) (D a)
  apart : ∀ x ∈ U a, ∀ z ∈ D a, ∀ z' ∈ D a, z ≠ z' → Disjoint (W a x z) (W a x z')

/-- All `z` hit by `B` itself or by a list through `B` have cardinality at most `(m+1)*#B`.
    This does not multiply the loss by the list length (five). -/
lemma fresh_dummies {D : Finset V} {W : Fin m → V → Finset V} (B : Finset V)
    (apart : ∀ i, ∀ z ∈ D, ∀ z' ∈ D, z ≠ z' → Disjoint (W i z) (W i z'))
    (room : m + (m+1)*B.card ≤ D.card) :
    ∃ z : Fin m ↪ V, (∀ j, z j ∈ D) ∧ (∀ j, z j ∉ B) ∧ ∀ i j, Disjoint (W i (z j)) B := by
  classical
  let hit (b : V) (i : Fin m) := D.filter fun z ↦ b ∈ W i z
  have hhit (b : V) (i : Fin m) : (hit b i).card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz z' hz'
    obtain ⟨hz,hw⟩ := mem_filter.mp hz
    obtain ⟨hz',hw'⟩ := mem_filter.mp hz'
    by_contra h
    exact Finset.disjoint_left.mp (apart i z hz z' hz' h) hw hw'
  let block (b : V) := univ.biUnion (hit b)
  have hblock (b : V) : (block b).card ≤ m := by
    simpa using card_biUnion_le_card_mul univ (hit b) 1 (fun i _ ↦ hhit b i)
  let bad := B ∪ B.biUnion block
  have hc : bad.card ≤ (m+1)*B.card := by
    have h₁ := card_union_le B (B.biUnion block)
    have h₂ := card_biUnion_le_card_mul B block m (fun b _ ↦ hblock b)
    change (B ∪ B.biUnion block).card ≤ _
    rw [Nat.succ_mul, Nat.mul_comm m]; omega
  have hd := le_card_sdiff bad D
  obtain ⟨Z,hZ,hcard⟩ := exists_subset_card_eq (s := D \ bad) (n := m) (by omega)
  let enum : Fin m ≃ Z := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let z : Fin m ↪ V := enum.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hz (j : Fin m) : z j ∈ D ∧ z j ∉ bad := mem_sdiff.mp (hZ (enum j).2)
  refine ⟨z,fun j ↦ (hz j).1, fun j h ↦ (hz j).2 (mem_union_left _ h), ?_⟩
  intro i j
  apply Finset.disjoint_left.mpr
  intro b hw hb
  exact (hz j).2 <| mem_union_right _ (mem_biUnion.mpr ⟨b,hb,
    mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨(hz j).1,hw⟩⟩⟩)

/-- Enumerate all five common neighbors independently. Different active rows are separated by
    their masks; different columns within a row by cleanliness; no marker lies in the reservoir. -/
lemma packetChoice_of_bound {U D : V → Finset V} {W : V → V → V → Finset V} {a : V} {cap : ℕ}
    (lists : ListsAt U D W a) (room : m + (m+1)*cap ≤ (D a).card) : PacketChoice m cap U D W a := by
  classical
  intro x hx hmask B hB
  have hr : m + (m+1)*B.card ≤ (D a).card := (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _).trans room
  obtain ⟨z,hz,hzB,hwB⟩ := fresh_dummies (W := fun i ↦ W a (x i)) B
    (fun i ↦ lists.apart _ (hx i)) hr
  let enum (i j : Fin m) : Fin 5 ≃ ↥(W a (x i) (z j)) :=
    Fintype.equivOfCardEq (by simpa using (lists.five (x i) (hx i) (z j) (hz j)).symm)
  let w (i j : Fin m) (k : Fin 5) : V := (enum i j k).1
  have hw (i j k) : w i j k ∈ W a (x i) (z j) := (enum i j k).2
  have hm (i j k) : w i j k ∈ mask D W a (x i) := mem_biUnion.mpr ⟨z j,hz j,hw i j k⟩
  let f (t : Fin m × Fin m × Fin 5) := w t.1 t.2.1 t.2.2
  have hf : Injective f := by
    rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ he
    change w i j k = w i' j' k' at he
    by_cases hi : i = i'
    · subst i'
      by_cases hj : j = j'
      · subst j'
        have he' : enum i j k = enum i j k' := Subtype.ext he
        rw [(enum i j).injective he']
      · exact (Finset.disjoint_left.mp (lists.apart _ (hx i) _ (hz j) _ (hz j') (z.injective.ne hj))
          (hw i j k) (he ▸ hw i j' k')).elim
    · exact (Finset.disjoint_left.mp (hmask i i' hi) (hm i j k) (he ▸ hm i' j' k')).elim
  let pack : PacketKey m ↪ V := ⟨Sum.elim z f, z.injective.sumElim hf (by
    rintro j ⟨i,j',k⟩ he
    change z j = w i j' k at he
    exact Finset.disjoint_left.mp (lists.offD _ (hx i) _ (hz j')) (hw i j' k) (he ▸ hz j))⟩
  refine ⟨pack, ⟨hz,hw⟩, ?_⟩
  rintro (j|⟨i,j,k⟩)
  · exact hzB j
  · exact fun h ↦ Finset.disjoint_left.mp (hwB i j) (hw i j k) h

/-- `slot` only has to separate *incident* lines at a fixed point. -/
def SlotsInjective (inc : P → T → Prop) (slot : P → T → Fin m) : Prop :=
  ∀ p l l', inc p l → inc p l' → slot p l = slot p l' → l = l'

/-- State after filling all active slots, but before allocating any dummy or marker. -/
structure Actives {U : V → Finset V} {M : V → V → Finset V} (s : Seed inc G U M)
    (slot : P → T → Fin m) where
  val : P × Fin m → V
  inj : Injective (Sum.elim (Sum.elim s.anchor s.line) val)
  mem : ∀ t, val t ∈ U (s.anchor t.1)
  keep : ∀ e : Flag inc, val (e.1.1,slot e.1.1 e.1.2) = s.port e
  apart : ∀ p i j, i ≠ j → Disjoint (M (s.anchor p) (val (p,i))) (M (s.anchor p) (val (p,j)))

/-- Fill unused slots globally, respecting all seeded equalities. Only the earlier actives in
    this one row consume conflict budget: their number is bounded by `m`, seeds included. -/
theorem fill_actives [Fintype P] [Fintype T] {U : V → Finset V} {M : V → V → Finset V}
    (s : Seed inc G U M) (slots : SlotsInjective inc slot)
    (pick : ∀ p, ActiveChoice m (baseSize P T m) U M (s.anchor p)) : Nonempty (Actives s slot) := by
  classical
  let key (e : Flag inc) : P × Fin m := (e.1.1, slot e.1.1 e.1.2)
  have hkey : Injective key := by
    rintro ⟨⟨p,l⟩,hp⟩ ⟨⟨q,l'⟩,hq⟩ he
    obtain rfl : p = q := congrArg Prod.fst he
    exact Subtype.ext (Prod.ext rfl (slots p l l' hp hq (congrArg Prod.snd he)))
  let start := univ.image key
  have start_mem (e) : key e ∈ start := mem_image_of_mem key (mem_univ _)
  have pre (t : start) : ∃ e, key e = t.1 := by
    obtain ⟨e,_,he⟩ := mem_image.mp t.2
    exact ⟨e,he⟩
  let get (t : start) := (pre t).choose
  have hk (t : start) : key (get t) = t.1 := (pre t).choose_spec
  have hp (t : start) : (get t).1.1 = t.1.1 := congrArg Prod.fst (hk t)
  have hget : Injective get := fun i j h ↦ Subtype.ext ((hk i).symm.trans ((congrArg key h).trans (hk j)))
  let root := Sum.elim s.anchor s.line
  have hin : Injective root ∧ Injective s.port ∧ ∀ r e, root r ≠ s.port e := Sum.elim_injective.mp s.inj
  let Good (t : P × Fin m) (v : V) := v ∈ U (s.anchor t.1) ∧ (∀ r, v ≠ root r) ∧
    ∀ e, key e = t → v = s.port e
  let Rel (t : P × Fin m) (v : V) (t' : P × Fin m) (w : V) := v ≠ w ∧
    (t.1 = t'.1 → Disjoint (M (s.anchor t.1) v) (M (s.anchor t'.1) w))
  have sym {i x j y} (h : Rel i x j y) : Rel j y i x := ⟨h.1.symm,fun e ↦ (h.2 e.symm).symm⟩
  let f₀ (t : start) := s.port (get t)
  have good₀ (t) : Good t.1 (f₀ t) := by
    refine ⟨?_,fun r ↦ (hin.2.2 r _).symm,fun e he ↦ congrArg s.port (hkey ((hk t).trans he.symm))⟩
    simpa only [hp t] using s.port_mem (get t)
  have rel₀ (i j) (h : i ≠ j) : Rel i.1 (f₀ i) j.1 (f₀ j) := by
    refine ⟨hin.2.1.ne (hget.ne h), ?_⟩
    intro e
    simpa only [hp i, hp j] using s.apart (get i) (get j) ((hp i).trans (e.trans (hp j).symm)) (hget.ne h)
  have next (t : Finset (P × Fin m)) (ht : start ⊆ t) (f : t → V) (good : ∀ i, Good i.1 (f i))
      (_ : ∀ i j, i ≠ j → Rel i.1 (f i) j.1 (f j)) (i : P × Fin m) (hi : i ∉ t) :
      ∃ v, Good i v ∧ ∀ j, Rel i v j.1 (f j) := by
    let B := univ.image root ∪ univ.image f
    have hB : B.card < baseSize P T m := by
      have ht' : t ⊂ univ := ssubset_univ_iff.mpr (fun h ↦ hi (h ▸ mem_univ _))
      have h₁ : (univ.image root).card ≤ Fintype.card (P ⊕ T) := card_image_le
      have h₂ : (univ.image f).card ≤ t.card := card_image_le.trans_eq (by simp)
      have h₃ := card_union_le (univ.image root) (univ.image f)
      have h₄ : t.card < Fintype.card (P × Fin m) := card_lt_card ht'
      change (univ.image root ∪ univ.image f).card < Fintype.card ((P ⊕ T) ⊕ (P × Fin m))
      rw [Fintype.card_sum]; omega
    let row := (univ : Finset (↥t)).filter fun j ↦ j.1.1 = i.1
    have hrow (j : row) : j.1.1.1 = i.1 := (mem_filter.mp j.2).2
    have small : row.card ≤ m := by
      have h : Injective (fun j : row ↦ j.1.1.2) := fun a b e ↦
        Subtype.ext (Subtype.ext (Prod.ext ((hrow a).trans (hrow b).symm) e))
      simpa using Fintype.card_le_of_injective _ h
    have sub : row.image f ⊆ U (s.anchor i.1) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      simpa only [(mem_filter.mp hj).2] using (good j).1
    obtain ⟨v,hv,hfree,hapart⟩ := pick i.1 B (row.image f) hB sub (card_image_le.trans small)
    refine ⟨v,⟨hv,?_,?_⟩,?_⟩
    · intro r he
      exact hfree (he ▸ mem_union_left _ (mem_image_of_mem root (mem_univ r)))
    · intro e he
      exact (hi (he ▸ ht (start_mem e))).elim
    · intro j
      refine ⟨fun he ↦ hfree (he ▸ mem_union_right _ (mem_image_of_mem f (mem_univ j))), ?_⟩
      intro e
      have hj : j ∈ row := mem_filter.mpr ⟨mem_univ _,e.symm⟩
      simpa only [← e] using hapart (f j) (mem_image_of_mem f hj)
  obtain ⟨f,hg,hr⟩ := fill Good Rel sym start f₀ good₀ rel₀ next
  have fi : Injective f := by intro i j he; by_contra h; exact (hr i j h).1 he
  refine ⟨⟨f, hin.1.sumElim fi (fun r t ↦ ((hg t).2.1 r).symm), fun t ↦ (hg t).1,
    fun e ↦ (hg (key e)).2.2 e rfl, ?_⟩⟩
  intro p i j hij
  exact (hr (p,i) (p,j) (fun he ↦ hij (congrArg Prod.snd he))).2 rfl

/-- Local adjacency properties, oriented as membership in ordinary neighbor sets. -/
structure EdgesAt (G : SimpleGraph V) (U D : V → Finset V) (W : V → V → V → Finset V) (a : V) : Prop where
  active : ∀ x ∈ U a, G.Adj a x
  dummy : ∀ z ∈ D a, G.Adj a z
  witness : ∀ x ∈ U a, ∀ z ∈ D a, ∀ w ∈ W a x z, G.Adj x w ∧ G.Adj z w

/-- Second phase: each point gets a full new packet, disjoint from every prior packet and all
    anchors, lines and actives (including actives at points yet to receive their dummies). -/
theorem lift_of_actives [Fintype P] [Fintype T] {U D : V → Finset V} {W : V → V → V → Finset V}
    (s : Seed inc G U (mask D W)) (A : Actives s slot)
    (edges : ∀ p, EdgesAt G U D W (s.anchor p))
    (pick : ∀ p, PacketChoice m (graphSize P T m) U D W (s.anchor p)) :
    ∃ o : Output inc slot G, Realizes s o := by
  classical
  let root := Sum.elim s.anchor s.line
  let base : BaseKey P T m → V := Sum.elim root A.val
  let F₀ := univ.image base
  let K := PacketKey m
  let Good (p : P) (f : K ↪ V) := PacketOK D W (s.anchor p) (fun i ↦ A.val (p,i)) f ∧ ∀ k, f k ∉ F₀
  let Rel (_p : P) (f : K ↪ V) (_q : P) (g : K ↪ V) := ∀ k k', f k ≠ g k'
  have sym {p f q g} (h : Rel p f q g) : Rel q g p f := fun k k' ↦ (h k' k).symm
  have next (t : Finset P) (_ : (∅ : Finset P) ⊆ t) (f : t → (K ↪ V)) (_ : ∀ j, Good j.1 (f j))
      (_ : ∀ j k, j ≠ k → Rel j.1 (f j) k.1 (f k)) (p : P) (_ : p ∉ t) :
      ∃ g, Good p g ∧ ∀ j, Rel p g j.1 (f j) := by
    let used (jk : (↥t) × K) := f jk.1 jk.2
    let B := F₀ ∪ univ.image used
    have hB : B.card ≤ graphSize P T m := by
      have hb : F₀.card ≤ baseSize P T m := card_image_le
      have hcur : (univ.image used).card ≤ t.card * Fintype.card K := card_image_le.trans_eq (by simp)
      have ht := Nat.mul_le_mul_right (Fintype.card K) (card_le_univ t)
      exact (card_union_le ..).trans (Nat.add_le_add hb (hcur.trans ht))
    obtain ⟨g,hg,hfresh⟩ := pick p (fun i ↦ A.val (p,i)) (fun i ↦ A.mem (p,i)) (A.apart p) B hB
    refine ⟨g,⟨hg,fun k h ↦ hfresh k (mem_union_left _ h)⟩,?_⟩
    intro j k k' he
    exact hfresh k (he ▸ mem_union_right _ (mem_image_of_mem used (mem_univ (j,k'))))
  let start := (∅ : Finset P)
  let init : start → (K ↪ V) := isEmptyElim
  obtain ⟨F,hF,hsep⟩ := fill Good Rel (fun {p f q g} h ↦ @sym p f q g h) start init (fun j ↦ isEmptyElim j) (fun j ↦ isEmptyElim j) next
  let pack (t : P × K) := F t.1 t.2
  have hp : Injective pack := by
    rintro ⟨p,i⟩ ⟨q,j⟩ he
    by_cases h : p=q
    · subst q; exact Prod.ext rfl ((F p).injective he)
    · exact (hsep p q h i j he).elim
  let emb : (BaseKey P T m ⊕ (P × K)) ↪ V := ⟨Sum.elim base pack, A.inj.sumElim hp (by
    rintro b ⟨p,k⟩ he
    change base b = F p k at he
    exact (hF p).2 k (he ▸ mem_image_of_mem base (mem_univ b)))⟩
  let val := (Label.keys (P := P) (T := T) (m := m)).toEmbedding.trans emb
  have wit (p i j k) := (edges p).witness _ (A.mem (p,i)) _ ((hF p).1.1 j) _ ((hF p).1.2 i j k)
  let o : Output inc slot G := {
    val := val
    port_anchor p side i := by
      cases side with
      | false => exact ((edges p).dummy _ ((hF p).1.1 i)).symm
      | true => exact ((edges p).active _ (A.mem _)).symm
    port_line p l h := by
      let e : Flag inc := ⟨(p,l),h⟩
      change G.Adj (A.val (p,slot p l)) (s.line l)
      rw [show A.val (p,slot p l) = s.port e from A.keep e]; exact s.port_line e
    mark_active p i j k := (wit p i j k).1.symm
    mark_dummy p i j k := (wit p i j k).2.symm }
  exact ⟨o,⟨fun _ ↦ rfl,fun _ ↦ rfl,A.keep,fun p i ↦ A.mem (p,i),
    fun p j ↦ (hF p).1.1 j, fun p i j k ↦ (hF p).1.2 i j k⟩⟩

/-- Black-box version: no counting hypotheses other than the two finite local choices. -/
theorem lift_of_choices [Fintype P] [Fintype T] {U D : V → Finset V} {W : V → V → V → Finset V}
    (s : Seed inc G U (mask D W)) (slots : SlotsInjective inc slot)
    (edges : ∀ p, EdgesAt G U D W (s.anchor p))
    (active : ∀ p, ActiveChoice m (baseSize P T m) U (mask D W) (s.anchor p))
    (packet : ∀ p, PacketChoice m (graphSize P T m) U D W (s.anchor p)) :
    ∃ o : Output inc slot G, Realizes s o :=
  (fill_actives s slots active).elim fun A ↦ lift_of_actives s A edges packet

/-- Concrete finite seeded lift, with bounds only at the anchors selected by `s`. -/
theorem lift [Fintype P] [Fintype T] {U D : V → Finset V} {W : V → V → V → Finset V} {u : ℕ}
    (s : Seed inc G U (mask D W)) (slots : SlotsInjective inc slot)
    (edges : ∀ p, EdgesAt G U D W (s.anchor p)) (lists : ∀ p, ListsAt U D W (s.anchor p))
    (active_room : ∀ p, baseSize P T m + m*u ≤ (U (s.anchor p)).card)
    (load : ∀ p x, x ∈ U (s.anchor p) → (conflicts U (mask D W) (s.anchor p) x).card ≤ u)
    (dummy_room : ∀ p, m + (m+1)*graphSize P T m ≤ (D (s.anchor p)).card) :
    ∃ o : Output inc slot G, Realizes s o :=
  lift_of_choices s slots edges (fun p ↦ activeChoice_of_bound (active_room p) (load p))
    (fun p ↦ packetChoice_of_bound (lists p) (dummy_room p))

end Erdos713.ReservoirLift
