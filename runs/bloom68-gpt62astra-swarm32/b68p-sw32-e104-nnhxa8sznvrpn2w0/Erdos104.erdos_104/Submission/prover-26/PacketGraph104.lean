import Submission.TruePackets104

/-! # A dense graph on actual disjoint nine-tuples of primaries

The graph lives in a product of *actual Euclidean tuples*, not in a product of
local-slot spaces. An explicit witness at an edge gives nine distinct original
sites in the prescribed mark subset, at one original hub. The same row tuple
is used at all incident edges, and likewise for the columns. On either side,
no point is used twice across all slots of all its vertices.
-/

noncomputable section
open Finset Function
namespace Erdos104.TruePackets
open CleanTwin
attribute [local instance] Classical.propDecidable

abbrev Tuple := Fin 9 → Plane

/-- Certificate for one edge between actual tuples, in the *original* marks.
`mem` additionally guarantees that no sites removed before extraction reappear. -/
structure Witness (m : Marks) (S : Finset Plane) (e : Tuple × Tuple) where
  hub : Plane
  site : Fin 9 ↪ Plane
  mem : ∀ i, site i ∈ S
  original : ∀ i, site i ∈ m.sites
  source : ∀ i, m.a (site i) = e.1 i
  target : ∀ i, m.b (site i) = e.2 i
  center : ∀ i, m.c (site i) = hub
  proper : ∀ i, e.1 i ≠ hub ∧ e.2 i ≠ hub
  away : ∀ i, e.1 i ≠ m.twin hub ∧ e.2 i ≠ m.twin hub
  clean : ∀ i, ¬m.Bad (site i)
  shifts : Injective (fun i => e.2 i - e.1 i)

namespace Witness
variable {m : Marks} {S : Finset Plane} {e : Tuple × Tuple} (w : Witness m S e)

include w in
/-- The two endpoints of each individual unit triple are different. -/
theorem endpoints_ne (i : Fin 9) : e.1 i ≠ e.2 i := w.source i ▸ w.target i ▸ m.ab_ne _ (w.original i)

theorem hub_ne_twin : w.hub ≠ m.twin w.hub := w.center 0 ▸ m.c_ne _ (w.original 0)

/-- The four original unit-distance equations, expressed using the graph's actual slots. -/
theorem units (i : Fin 9) : dist (w.site i) (e.1 i) = 1 ∧ dist (w.site i) (e.2 i) = 1 ∧
    dist (w.site i) w.hub = 1 ∧ dist (e.1 i + e.2 i - w.site i) (m.twin w.hub) = 1 := by
  rw [← w.source i, ← w.target i, ← w.center i]
  exact ⟨m.unit_a _ (w.original i), (dist_comm ..).trans (m.unit_b _ (w.original i)),
    m.unit_c _ (w.original i), m.unit_twin _ (w.original i)⟩
end Witness

/-- Slot evaluation never repeats a point on this side, even across vertices. -/
def DisjointSlots (R : Finset Tuple) : Prop :=
  ∀ r ∈ R, ∀ s ∈ R, ∀ i j : Fin 9, r i = s j → r = s ∧ i = j

/-- A finite graph on true tuples. No padding points appear in any vertex. -/
structure Graph (m : Marks) (S : Finset Plane) where
  rows : Finset Tuple
  cols : Finset Tuple
  edges : Finset (Tuple × Tuple)
  inside : edges ⊆ rows ×ˢ cols
  row_mem : ∀ r ∈ rows, ∀ i, r i ∈ S.image m.a
  col_mem : ∀ c ∈ cols, ∀ i, c i ∈ S.image m.b
  row_slots : DisjointSlots rows
  col_slots : DisjointSlots cols
  certified : ∀ e ∈ edges, Nonempty (Witness m S e)

namespace Graph
variable {m : Marks} {S : Finset Plane} (g : Graph m S)

def witness {e : Tuple × Tuple} (he : e ∈ g.edges) : Witness m S e := Classical.choice (g.certified e he)

/-- An embedding from the occupied row-slot pairs into the original plane. -/
def rowEmbedding : (↥g.rows × Fin 9) ↪ Plane where
  toFun v := v.1.val v.2
  inj' := by
    intro v w he
    obtain ⟨h,i⟩ := g.row_slots _ v.1.property _ w.1.property _ _ he
    exact Prod.ext (Subtype.ext h) i

/-- The column-side analogue, with no relations between the two sides assumed. -/
def colEmbedding : (↥g.cols × Fin 9) ↪ Plane where
  toFun v := v.1.val v.2
  inj' := by
    intro v w he
    obtain ⟨h,i⟩ := g.col_slots _ v.1.property _ w.1.property _ _ he
    exact Prod.ext (Subtype.ext h) i

/-- Sites cannot be recycled at different graph edges or different slots. -/
theorem site_separation {e f : Tuple × Tuple} (he : e ∈ g.edges) (hf : f ∈ g.edges) (i j : Fin 9)
    (hs : (g.witness he).site i = (g.witness hf).site j) : e = f ∧ i = j := by
  have ha := ((g.witness he).source i).symm.trans ((congrArg m.a hs).trans ((g.witness hf).source j))
  have hb := ((g.witness he).target i).symm.trans ((congrArg m.b hs).trans ((g.witness hf).target j))
  obtain ⟨hr,hi⟩ := g.row_slots _ (mem_product.mp (g.inside he)).1 _ (mem_product.mp (g.inside hf)).1 i j ha
  obtain ⟨hc,_⟩ := g.col_slots _ (mem_product.mp (g.inside he)).2 _ (mem_product.mp (g.inside hf)).2 i j hb
  exact ⟨Prod.ext hr hc,hi⟩

theorem rows_card_le : g.rows.card ≤ (S.image m.a).card :=
  card_le_card_of_injOn (fun r : Tuple => r 0) (fun x hx => g.row_mem x hx 0)
    (fun x hx y hy he => (g.row_slots x hx y hy 0 0 he).1)

theorem cols_card_le : g.cols.card ≤ (S.image m.b).card :=
  card_le_card_of_injOn (fun r : Tuple => r 0) (fun x hx => g.col_mem x hx 0)
    (fun x hx y hy he => (g.col_slots x hx y hy 0 0 he).1)

/-- Stronger size bound accounting for every slot, not just the first slot. -/
theorem all_slots_card_le {R : Finset Tuple} {P : Finset Plane}
    (mem : ∀ r ∈ R, ∀ i, r i ∈ P) (slots : DisjointSlots R) : R.card * 9 ≤ P.card := by
  have h := card_le_card_of_injOn (s := R ×ˢ (univ : Finset (Fin 9))) (t := P)
    (fun v : Tuple × Fin 9 => v.1 v.2) (fun v hv => mem _ (mem_product.mp hv).1 v.2)
    (fun v hv w hw he => Prod.ext ((slots _ (mem_product.mp hv).1 _ (mem_product.mp hw).1 _ _ he).1)
      ((slots _ (mem_product.mp hv).1 _ (mem_product.mp hw).1 _ _ he).2))
  simpa using h

theorem rows_nine_le : g.rows.card * 9 ≤ (S.image m.a).card := all_slots_card_le g.row_mem g.row_slots

theorem cols_nine_le : g.cols.card * 9 ≤ (S.image m.b).card := all_slots_card_le g.col_mem g.col_slots
end Graph

/-- A signature chosen in a real box fully decodes its two actual tuples. -/
private theorem decode_box (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites)
    (proper : ∀ q ∈ S, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) (clean : ∀ q ∈ S, ¬m.Bad q)
    {dx dy : Plane → Addr} {k : ℕ} (X : Slots (S.image m.a) dx k) (Y : Slots (S.image m.b) dy k)
    (σ : Sig k) (u : Box) (hs : Supports m S dx dy X.num Y.num u σ) :
    let r : Tuple := fun i => X.point u.1 (σ.1 i)
    let c : Tuple := fun i => Y.point u.2 (σ.2 i)
    (∀ i, dx (r i) = u.1 ∧ dy (c i) = u.2) ∧ Injective r ∧ Injective c ∧
      Nonempty (Witness m S (r,c)) := by
  obtain ⟨p,w,num⟩ := hs
  let r : Tuple := fun i => X.point u.1 (σ.1 i)
  let c : Tuple := fun i => Y.point u.2 (σ.2 i)
  have cellA (i) : dx (m.a (w.site i)) = u.1 := congrArg Prod.fst (w.cell i)
  have cellB (i) : dy (m.b (w.site i)) = u.2 := congrArg Prod.snd (w.cell i)
  have ha (i) : m.a (w.site i) = r i := by
    change _ = X.point _ _
    rw [← cellA i, ← (num i).1]; exact (X.read _ (mem_image_of_mem _ (w.mem i))).symm
  have hb (i) : m.b (w.site i) = c i := by
    change _ = Y.point _ _
    rw [← cellB i, ← (num i).2]; exact (Y.read _ (mem_image_of_mem _ (w.mem i))).symm
  change (∀ i, dx (r i) = u.1 ∧ dy (c i) = u.2) ∧ Injective r ∧ Injective c ∧ Nonempty (Witness m S (r,c))
  refine ⟨fun i => ⟨ha i ▸ cellA i,hb i ▸ cellB i⟩,
    fun {i j} he => w.source_inj ((ha i).trans (he.trans (ha j).symm)),
    fun {i j} he => w.target_inj ((hb i).trans (he.trans (hb j).symm)), ?_⟩
  refine ⟨⟨p,w.site,w.mem,fun i => hS (w.mem i),ha,hb,w.hub,?_,?_,fun i => clean _ (w.mem i),?_⟩⟩
  · intro i
    change r i ≠ p ∧ c i ≠ p
    simpa only [ha i,hb i,w.hub i] using proper _ (w.mem i)
  · intro i; change r i ≠ m.twin p ∧ c i ≠ m.twin p; exact ha i ▸ hb i ▸ w.away i
  · intro i j he
    apply w.shift_inj
    change _ - _ = _ - _
    rw [ha i,ha j,hb i,hb j]; exact he

/-- Translate successful boxes into actual tuple pairs *without any cardinal loss*.
Only rows and columns of successful boxes become vertices of the graph. -/
theorem graph_of_boxes (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites)
    (proper : ∀ q ∈ S, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) (clean : ∀ q ∈ S, ¬m.Bad q)
    {dx dy : Plane → Addr} {k : ℕ} (X : Slots (S.image m.a) dx k) (Y : Slots (S.image m.b) dy k)
    (σ : Sig k) (U : Finset Box) (hu : ∀ u ∈ U, Supports m S dx dy X.num Y.num u σ) :
    ∃ g : Graph m S, g.edges.card = U.card := by
  classical
  let r (x : Addr) : Tuple := fun i => X.point x (σ.1 i)
  let c (y : Addr) : Tuple := fun i => Y.point y (σ.2 i)
  let f (u : Box) : Tuple × Tuple := (r u.1,c u.2)
  let R := U.image (fun u => r u.1)
  let C := U.image (fun u => c u.2)
  let G := U.image f
  have dec (u) (hu' : u ∈ U) : (∀ i, dx (r u.1 i) = u.1 ∧ dy (c u.2 i) = u.2) ∧
      Injective (r u.1) ∧ Injective (c u.2) ∧ Nonempty (Witness m S (f u)) :=
    decode_box m S hS proper clean X Y σ u (hu u hu')
  have gf : Set.InjOn f (↑U : Set Box) := by
    intro u hu' v hv' he
    have h₁ : r u.1 0 = r v.1 0 := congrArg (fun z : Tuple × Tuple => z.1 0) he
    have h₂ : c u.2 0 = c v.2 0 := congrArg (fun z : Tuple × Tuple => z.2 0) he
    exact Prod.ext (((dec u hu').1 0).1.symm.trans ((congrArg dx h₁).trans ((dec v hv').1 0).1))
      (((dec u hu').1 0).2.symm.trans ((congrArg dy h₂).trans ((dec v hv').1 0).2))
  refine ⟨⟨R,C,G,?_,?_,?_,?_,?_,?_⟩,card_image_of_injOn gf⟩
  · intro z hz
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hu',mem_image_of_mem _ hu'⟩
  · intro z hz i
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hz
    obtain ⟨w⟩ := (dec u hu').2.2.2
    exact mem_image.mpr ⟨w.site i,w.mem i,w.source i⟩
  · intro z hz i
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hz
    obtain ⟨w⟩ := (dec u hu').2.2.2
    exact mem_image.mpr ⟨w.site i,w.mem i,w.target i⟩
  · intro z hz t ht i j he
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv',rfl⟩ := mem_image.mp ht
    have h : u.1 = v.1 := ((dec u hu').1 i).1.symm.trans ((congrArg dx he).trans ((dec v hv').1 j).1)
    exact ⟨congrArg r h,(dec v hv').2.1 ((congrFun (congrArg r h) i).symm.trans he)⟩
  · intro z hz t ht i j he
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv',rfl⟩ := mem_image.mp ht
    have h : u.2 = v.2 := ((dec u hu').1 i).2.symm.trans ((congrArg dy he).trans ((dec v hv').1 j).2)
    exact ⟨congrArg c h,(dec v hv').2.2.1 ((congrFun (congrArg c h) i).symm.trans he)⟩
  · intro z hz
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hz
    exact (dec u hu').2.2.2

/-- Unscaled extraction: `68` per counted visit and `2*k²*k¹⁸` per true edge. -/
theorem extract_addressed (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites)
    (proper : ∀ q ∈ S, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) (clean : ∀ q ∈ S, ¬m.Bad q)
    {k : ℕ} (hk : 0 < k) {dx dy : Plane → Addr} (cx : Cap (S.image m.a) dx k) (cy : Cap (S.image m.b) dy k) :
    ∃ g : Graph m S,
      S.card ≤ 68*(S.image (visit m dx dy)).card + (2*k^2)*(k^18*g.edges.card) := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let X := slotsOfCap cx
  let Y := slotsOfCap cy
  obtain ⟨σ,U,hu,hcount⟩ := uniform_boxes m S hS proper clean cx cy X.num Y.num
  obtain ⟨g,hg⟩ := graph_of_boxes m S hS proper clean X Y σ U hu
  exact ⟨g,hg ▸ hcount⟩

/-- Combine the actual carrier visits with the unscaled full-site inequality. -/
theorem extract (hwall : TwinVisits.WallExists) (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites)
    (proper : ∀ q ∈ S, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) (clean : ∀ q ∈ S, ¬m.Bad q)
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (ha : (S.image m.a).card ≤ n) (hb : (S.image m.b).card ≤ n) :
    ∃ g : Graph m S, S.card ≤ 68*((25600000080*(n/k)+4)*(S.image m.c).card) + (2*k^2)*(k^18*g.edges.card) := by
  obtain ⟨dx,dy,cx,cy,hv⟩ := mark_partitions hwall m S hS hk hkn ha hb (fun q h => (proper q h).1)
  obtain ⟨g,hc⟩ := extract_addressed m S hS proper clean hk cx cy
  exact ⟨g,hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 68 hv) _)⟩

/-- Fixed scale depending only on the reciprocal input density. -/
def scale (D : ℕ) := 100000000000000 * (D+1)

/-- Reciprocal output density, independent of the particular marks and of `n`. -/
def densityCost (D : ℕ) := 4*D*(scale D)^20

private theorem absorb {n k D s H e : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hH : H ≤ n)
    (hscale : 2*D*68*25600000084 ≤ k) (dense : n^2 ≤ D*s)
    (count : s ≤ 68*((25600000080*(n/k)+4)*H) + (2*k^2)*(k^18*e)) : n^2 ≤ (4*D*k^20)*e := by
  have hr : 1 ≤ n/k := Nat.div_pos hkn hk
  have hc : (2*D)*68*(25600000080*(n/k)+4) ≤ n := calc
    _ ≤ (2*D)*68*(25600000084*(n/k)) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*D*68*25600000084)*(n/k) := by ring
    _ ≤ k*(n/k) := Nat.mul_le_mul_right _ hscale
    _ ≤ n := by simpa only [Nat.mul_comm k] using Nat.div_mul_le_self n k
  have first : (2*D)*(68*((25600000080*(n/k)+4)*H)) ≤ n^2 := by
    calc
      _ = ((2*D)*68*(25600000080*(n/k)+4))*H := by ring
      _ ≤ n*n := Nat.mul_le_mul hc hH
      _ = n^2 := (sq n).symm
  have double : 2*n^2 ≤ (2*D)*s := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 dense
  have h := double.trans (Nat.mul_le_mul_left (2*D) count)
  rw [Nat.mul_add,show (2*D)*((2*k^2)*(k^18*e)) = (4*D*k^20)*e by ring] at h
  omega

/-- A general scale version, exposing the exact sufficient lower bound on `k`. -/
theorem dense_at_scale (hwall : TwinVisits.WallExists) (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites)
    (proper : ∀ q ∈ S, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) (clean : ∀ q ∈ S, ¬m.Bad q)
    {n D k : ℕ} (hk : 0 < k) (hscale : 2*D*68*25600000084 ≤ k) (hkn : k ≤ n)
    (ha : (S.image m.a).card ≤ n) (hb : (S.image m.b).card ≤ n) (hc : (S.image m.c).card ≤ n)
    (dense : n^2 ≤ D*S.card) :
    ∃ g : Graph m S, g.rows.card ≤ n ∧ g.cols.card ≤ n ∧ n^2 ≤ (4*D*k^20)*g.edges.card := by
  obtain ⟨g,h⟩ := extract hwall m S hS proper clean hk hkn ha hb
  exact ⟨g,g.rows_card_le.trans ha,g.cols_card_le.trans hb,absorb hk hkn hc hscale dense h⟩

/-- Main finite extraction. `S` may have been pruned first. For every `n ≥ scale D`
and density failure `n² ≤ D*#S`, there is a graph on genuine disjoint tuples of
nine true primaries whose edge density loss depends **only** on `D`. -/
theorem dense_graph (hwall : TwinVisits.WallExists) (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites)
    (proper : ∀ q ∈ S, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) (clean : ∀ q ∈ S, ¬m.Bad q)
    {n D : ℕ} (hn : scale D ≤ n) (ha : (S.image m.a).card ≤ n) (hb : (S.image m.b).card ≤ n)
    (hc : (S.image m.c).card ≤ n) (dense : n^2 ≤ D*S.card) :
    ∃ g : Graph m S, g.rows.card ≤ n ∧ g.cols.card ≤ n ∧ n^2 ≤ densityCost D*g.edges.card :=
  dense_at_scale hwall m S hS proper clean (by unfold scale; positivity) (by unfold scale; omega)
    hn ha hb hc dense

/-- Same result with the three budget and the propriety hypotheses stated on the
whole marks, as in `Marks.Budget` and `Marks.Proper`. Cleanliness need only hold
on `S`. Use `S := m.sites` and `Subset.rfl` if no preliminary pruning is wanted. -/
theorem dense_of_marks (hwall : TwinVisits.WallExists) (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites)
    {n D : ℕ} (hn : scale D ≤ n)
    (budget : (m.sites.image m.a).card ≤ n ∧ (m.sites.image m.b).card ≤ n ∧ (m.sites.image m.c).card ≤ n)
    (proper : ∀ q ∈ m.sites, m.a q ≠ m.c q ∧ m.b q ≠ m.c q) (clean : ∀ q ∈ S, ¬m.Bad q)
    (dense : n^2 ≤ D*S.card) :
    ∃ g : Graph m S, g.rows.card ≤ n ∧ g.cols.card ≤ n ∧ n^2 ≤ densityCost D*g.edges.card :=
  dense_graph hwall m S hS (fun q h => proper q (hS h)) clean hn
    ((card_le_card (image_subset_image hS)).trans budget.1)
    ((card_le_card (image_subset_image hS)).trans budget.2.1)
    ((card_le_card (image_subset_image hS)).trans budget.2.2) dense

end Erdos104.TruePackets
