import Submission.NonFano.Gadget

/-! Projecting a gadget copy out of a nine-fold clone of a graph with unique
common neighbors. All fiber bounds count explicitly indexed roles in the copy. -/

namespace NonFano.Gadget
open SimpleGraph Function

variable {V : Type*} {Q : SimpleGraph V}

private abbrev InClone (Q : SimpleGraph V) := SimpleGraph.Copy graph (clone Q 9)
private abbrev Thin (Q : SimpleGraph V) : Prop :=
  ∀ {x y a b}, x ≠ y → Q.Adj x a → Q.Adj y a → Q.Adj x b → Q.Adj y b → a = b

private abbrev base (g : InClone Q) (v : Vertex) := (g v).1
private abbrev ptLeaf (g : InClone Q) (v : Leaf) := base g (leaf v)
private abbrev ptCenter (g : InClone Q) (v : Center) := base g (center v)
private abbrev Over (g : InClone Q) (d : Demand) (x : V) :=
  ∀ j, base g (priv d j) = x

/-- Disjoint packs of gadget roles may be counted together. -/
private def sumPack {A B : Type*} (u : A ↪ Vertex) (v : B ↪ Vertex)
    (h : ∀ i j, u i ≠ v j) : A ⊕ B ↪ Vertex :=
  ⟨Sum.elim u v, u.injective.sumElim v.injective h⟩

private def privPack (d : Demand) : Fin d.size ↪ Vertex :=
  ((Embedding.sigmaMk (β := fun e : Demand => Fin e.size) d).trans Embedding.inr).trans Embedding.inr

private lemma privPack_ne {d e : Demand} (hne : d ≠ e) (i : Fin d.size) (j : Fin e.size) :
    privPack d i ≠ privPack e j := by
  intro h
  have hp : (⟨d, i⟩ : Priv) = ⟨e, j⟩ := Sum.inr.inj (Sum.inr.inj h)
  exact hne (congrArg Sigma.fst hp)

/-- Inside one base fiber, the clone coordinate distinguishes every role. -/
private lemma fiber_bound (g : InClone Q) {A : Type*} [Fintype A] (u : A ↪ Vertex)
    {x : V} (h : ∀ i, base g (u i) = x) : Fintype.card A ≤ 9 := by
  have hI : Injective (fun i => (g (u i)).2) := fun i j hij =>
    u.injective (g.injective (Prod.ext ((h i).trans (h j).symm) hij))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hI

private lemma combined_bound (g : InClone Q) {A B : Type*} [Fintype A] [Fintype B]
    (u : A ↪ Vertex) (v : B ↪ Vertex) (hne : ∀ i j, u i ≠ v j) {x : V}
    (hu : ∀ i, base g (u i) = x) (hv : ∀ j, base g (v j) = x) :
    Fintype.card A + Fintype.card B ≤ 9 := by
  apply (Fintype.card_sum (α := A) (β := B)) ▸ fiber_bound g (sumPack u v hne) (x := x)
  rintro (i | j)
  · exact hu i
  · exact hv j

private lemma two_priv_bound (g : InClone Q) {d e : Demand} (hne : d ≠ e) {x : V}
    (hd : Over g d x) (he : Over g e x) : d.size + e.size ≤ 9 := by
  simpa only [Fintype.card_fin] using
    combined_bound g (privPack d) (privPack e) (privPack_ne hne) hd he

private lemma center_priv_bound (g : InClone Q) (c : Center) {d e : Demand} (hne : d ≠ e)
    (hd : Over g d (ptCenter g c)) (he : Over g e (ptCenter g c)) :
    1 + (d.size + e.size) ≤ 9 := by
  let w := sumPack (privPack d) (privPack e) (privPack_ne hne)
  have hw : ∀ i, base g (w i) = ptCenter g c := by
    rintro (i | j)
    · exact hd i
    · exact he j
  let u : Unit ↪ Vertex := ⟨fun _ => center c, fun _ _ _ => Subsingleton.elim _ _⟩
  have hne' : ∀ a i, u a ≠ w i := by
    rintro a (i | j) <;> exact fun h => by cases h
  simpa only [Fintype.card_unit, Fintype.card_sum, Fintype.card_fin] using
    combined_bound g u w hne' (fun _ => rfl) hw

private lemma parent_adj (g : InClone Q) (u : Leaf) :
    Q.Adj (ptLeaf g u) (ptCenter g (parent u)) :=
  g.toHom.map_rel' (adj_parent u)

/-- All private vertices of this demand are common neighbors of these base indices. -/
private abbrev Joins (g : InClone Q) (d : Demand) (x y : V) :=
  ∀ j, Q.Adj x (base g (priv d j)) ∧ Q.Adj y (base g (priv d j))

private lemma demand_joins (g : InClone Q) (d : Demand) :
    Joins g d (ptLeaf g d.start) (ptLeaf g d.stop) := fun j =>
  ⟨g.toHom.map_rel' (adj_start d j), g.toHom.map_rel' (adj_stop d j)⟩

private lemma over_of_joins (g : InClone Q) (hc : Thin Q) {d : Demand} {x y z : V}
    (h : Joins g d x y) (hxy : x ≠ y) (hx : Q.Adj x z) (hy : Q.Adj y z) : Over g d z :=
  fun i => hc hxy (h i).1 (h i).2 hx hy

private lemma demand_pos (d : Demand) : 0 < d.size := by
  cases d <;> simp [Demand.size]
  split <;> decide

/-- Two sufficiently large distinct demands on the same projected pair force
its endpoints to coincide, even when there is no given center for the pair. -/
private lemma equal_of_two_joins (g : InClone Q) (hc : Thin Q) {d e : Demand} (hne : d ≠ e)
    (hsize : 9 < d.size + e.size) {x y : V} (hd : Joins g d x y) (he : Joins g e x y) : x = y := by
  by_contra hxy
  obtain ⟨hx, hy⟩ := hd ⟨0, demand_pos d⟩
  exact hsize.not_ge (two_priv_bound g hne (over_of_joins g hc hd hxy hx hy)
    (over_of_joins g hc he hxy hx hy))

/-- If neither blue leaf matches the red, the center and the 5 + 4 private
vertices are ten distinct roles forced into the center's fiber. -/
private lemma atom_match (g : InClone Q) (hc : Thin Q) (p : P) (i : Fin 2) :
    ∃ b, ptLeaf g (.blue p i b) = ptLeaf g (.red p i) := by
  by_contra hn
  have h (b : Fin 2) : Over g (.alias p i i b) (ptCenter g (.atom p i)) :=
    over_of_joins g hc (demand_joins g _) (fun he => hn ⟨b, he.symm⟩)
      (parent_adj g (.red p i)) (parent_adj g (.blue p i b))
  have hi := center_priv_bound g (.atom p i) (d := .alias p i i 0) (e := .alias p i i 1)
    (by simp) (h 0) (h 1)
  simp [Demand.size] at hi

/-- Opposite matched blue leaves make both cross-atom demands join the reds. -/
private lemma red_eq (g : InClone Q) (hc : Thin Q) (p : P) (i j : Fin 2) :
    ptLeaf g (.red p i) = ptLeaf g (.red p j) := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨a, ha⟩ := atom_match g hc p i
  obtain ⟨b, hb⟩ := atom_match g hc p j
  apply equal_of_two_joins g hc (d := .alias p i j b) (e := .alias p j i a)
    (by simp [hij]) (by simp [Demand.size, hij, Ne.symm hij])
  · simpa only [Demand.start, Demand.stop, hb] using demand_joins g (.alias p i j b)
  · intro k
    have h := (demand_joins g (.alias p j i a) k).symm
    simpa only [Demand.start, Demand.stop, ha] using h

private abbrev point (g : InClone Q) (p : P) := ptLeaf g (.red p 0)
private abbrev lineBase (g : InClone Q) (l : L) := ptCenter g (.line l)

/-- Every blue leaf also matches: its two red ties cost at least 4 + 5
private roles, in addition to its own center. -/
private lemma blue_eq (g : InClone Q) (hc : Thin Q) (p : P) (i b : Fin 2) :
    ptLeaf g (.blue p i b) = point g p := by
  suffices he : ptLeaf g (.red p i) = ptLeaf g (.blue p i b) from
    he.symm.trans (red_eq g hc p i 0)
  by_contra hne
  obtain ⟨j, hji⟩ := exists_ne i
  have hj : Joins g (.alias p j i b) (ptLeaf g (.red p i)) (ptLeaf g (.blue p i b)) := by
    simpa only [Demand.start, Demand.stop, red_eq g hc p j i] using demand_joins g (.alias p j i b)
  have ht := over_of_joins g hc (demand_joins g (.alias p i i b)) hne
    (parent_adj g (.red p i)) (parent_adj g (.blue p i b))
  have hu := over_of_joins g hc hj hne (parent_adj g (.red p i)) (parent_adj g (.blue p i b))
  have hi := center_priv_bound g (.atom p i) (d := .alias p i i b) (e := .alias p j i b)
    (by simp [Ne.symm hji]) ht hu
  by_cases hb : b = 1 <;> simp [Demand.size, hb, hji] at hi

/-- The two ties of a flag put it over its semantic point. -/
private lemma flag_eq (g : InClone Q) (hc : Thin Q) (f : F) :
    ptLeaf g (.flag f) = point g f.val.1 := by
  symm
  apply equal_of_two_joins g hc (d := .tie f 0) (e := .tie f 1) (by simp) (by simp [Demand.size])
    (demand_joins g _)
  simpa only [Demand.start, Demand.stop, red_eq g hc f.val.1 1 0] using demand_joins g (.tie f 1)

/-- The six disjoint alias leaves belonging to one semantic point. -/
private abbrev PointSlots := Fin 2 ⊕ (Fin 2 × Fin 2)

private def slotLeaf (p : P) : PointSlots → Leaf
  | .inl i => .red p i
  | .inr (i, b) => .blue p i b

private def pointPack (p : P) : PointSlots ↪ Vertex :=
  ⟨fun k => leaf (slotLeaf p k), by
    rintro (i | ⟨i, b⟩) (j | ⟨j, a⟩) h <;> simp_all [slotLeaf, leaf]⟩

private lemma slot_owner (p : P) (k : PointSlots) : owner (slotLeaf p k) = p := by
  cases k <;> rfl

private lemma pointPack_ne {p q : P} (hpq : p ≠ q) (i j : PointSlots) :
    pointPack p i ≠ pointPack q j := by
  intro h
  have he : slotLeaf p i = slotLeaf q j := Sum.inl.inj h
  exact hpq ((slot_owner p i).symm.trans ((congrArg owner he).trans (slot_owner q j)))

private lemma pointPack_over (g : InClone Q) (hc : Thin Q) (p : P) :
    ∀ k, base g (pointPack p k) = point g p
  | .inl i => red_eq g hc p i 0
  | .inr (i, b) => blue_eq g hc p i b

private lemma points_injective (g : InClone Q) (hc : Thin Q) : Injective (point g) := by
  intro p q h
  by_contra hn
  have hi := combined_bound g (pointPack p) (pointPack q) (pointPack_ne hn)
    (fun i => (pointPack_over g hc p i).trans h) (pointPack_over g hc q)
  norm_num [PointSlots, Fintype.card_prod] at hi

/-- A true flag-center edge projects to the required semantic incidence. -/
private lemma incidence_proj (g : InClone Q) (hc : Thin Q) (p : P) (l : L) (h : flag p l) :
    Q.Adj (point g p) (lineBase g l) := by
  let f : F := ⟨(p, l), h⟩
  have hf : ptLeaf g (.flag f) = point g p := flag_eq g hc f
  rw [← hf]
  exact parent_adj g (.flag f)

/-- The cross demand uses *distinct* point indices. Its five witnesses
therefore project to the line center, another common neighbor. -/
private lemma linePack_over (g : InClone Q) (hc : Thin Q) (l : L) :
    Over g (.cross l) (lineBase g l) := by
  have h : Joins g (.cross l) (point g (leftPt l)) (point g (rightPt l)) := by
    simpa only [Demand.start, Demand.stop, flag_eq g hc, rightF, point] using demand_joins g (.cross l)
  exact over_of_joins g hc h ((points_injective g hc).ne (pts_ne l))
    (incidence_proj g hc _ _ (leftFlag l)) (incidence_proj g hc _ _ (rightFlag l))

private lemma lines_injective (g : InClone Q) (hc : Thin Q) : Injective (lineBase g) := by
  intro l m h
  by_contra hn
  have hi := two_priv_bound g (d := .cross l) (e := .cross m) (by simp [hn])
    (fun j => (linePack_over g hc l j).trans h) (linePack_over g hc m)
  simp [Demand.size] at hi

private lemma point_ne_line (g : InClone Q) (hc : Thin Q) (p : P) (l : L) :
    point g p ≠ lineBase g l := by
  intro h
  have hne (i : PointSlots) (j : Fin (Demand.cross l).size) :
      pointPack p i ≠ privPack (.cross l) j := Sum.inl_ne_inr
  have hi := combined_bound g (pointPack p) (privPack (.cross l)) hne
    (fun i => (pointPack_over g hc p i).trans h) (linePack_over g hc l)
  norm_num [PointSlots, Fintype.card_prod, Demand.size] at hi

/-- A gadget copy in the nine-fold clone of a graph having at most one common
neighbor per distinct pair projects to an ordinary (injective) pattern copy. -/
theorem pattern_contained_of_clone (Q : SimpleGraph V)
    (hc : ∀ {x y a b}, x ≠ y → Q.Adj x a → Q.Adj y a → Q.Adj x b → Q.Adj y b → a = b) :
    graph ⊑ clone Q 9 → pattern ⊑ Q := by
  rintro ⟨g⟩
  exact (pattern_contained_iff Q).2 ⟨point g, lineBase g,
    (points_injective g hc).sumElim (lines_injective g hc) (point_ne_line g hc), incidence_proj g hc⟩

end NonFano.Gadget
