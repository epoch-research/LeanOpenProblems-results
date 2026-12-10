import Submission.CleanTwin104
import Submission.TwinVisits104

/-! # Address visits for genuine Euclidean `CleanTwin.Marks`

Only two sites at a given hub can have their source at its twin, and likewise for
its target. We count even these sites in the visit bound, but do not use them in
packets. Both endpoint partitions are fixed before considering any particular hub.
-/

noncomputable section
open Finset EuclideanGeometry Function
open scoped EuclideanGeometry
namespace Erdos104.TruePackets
open CleanTwin TwinVisits
attribute [local instance] Classical.propDecidable

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Addr := TwinVisits.Addr
abbrev Box := Addr × Addr

def box (m : Marks) (dx dy : Plane → Addr) (q : Plane) : Box := (dx (m.a q), dy (m.b q))
def visit (m : Marks) (dx dy : Plane → Addr) (q : Plane) : Box × Plane :=
  (box m dx dy q, m.c q)

/-- Genuine local capacities count distinct primaries, not marks. -/
def Cap (P : Finset Plane) (d : Plane → Addr) (k : ℕ) : Prop :=
  ∀ u, (P.filter (fun x => d x = u)).card ≤ k

/-- Marks on which neither primary is the twin of the hub. -/
def offTwin (m : Marks) (T : Finset Plane) : Finset Plane :=
  T.filter (fun q => m.a q ≠ m.twin (m.c q) ∧ m.b q ≠ m.twin (m.c q))

theorem mem_offTwin {m : Marks} {T : Finset Plane} {q : Plane} : q ∈ offTwin m T ↔
    q ∈ T ∧ m.a q ≠ m.twin (m.c q) ∧ m.b q ≠ m.twin (m.c q) := Finset.mem_filter

/-- Two distinct actual unit circles have at most two common marked centers. -/
theorem circlePair_le_two (u v : Plane) (hne : u ≠ v) (T : Finset Plane)
    (hu : ∀ q ∈ T, dist q u = 1) (hv : ∀ q ∈ T, dist q v = 1) : T.card ≤ 2 := by
  classical
  by_contra! hc
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp hc
  let U : Sphere Plane := ⟨u,1⟩
  let V : Sphere Plane := ⟨v,1⟩
  have hne' : U ≠ V := fun e => hne (congrArg Sphere.center e)
  have mem {q : Plane} (hq : q ∈ T) : q ∈ U ∧ q ∈ V :=
    ⟨mem_sphere.mpr (hu q hq), mem_sphere.mpr (hv q hq)⟩
  exact (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) hne' hxy
    (mem hx).1 (mem hy).1 (mem hz).1 (mem hx).2 (mem hy).2 (mem hz).2).elim
    (fun e => hxz e.symm) (fun e => hyz e.symm)

/-- At a fixed hub, discarding cosites loses at most four sites (or labels). -/
theorem offTwin_loss {B : Type*} [DecidableEq B] (m : Marks) {T : Finset Plane}
    (hT : T ⊆ m.sites) {p : Plane} (hub : ∀ q ∈ T, m.c q = p) (f : Plane → B) :
    (T.image f).card ≤ ((offTwin m T).image f).card + 4 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · simp
  have hne : p ≠ m.twin p := hub r hr ▸ m.c_ne r (hT hr)
  let A := T.filter (fun q => m.a q = m.twin p)
  let B' := T.filter (fun q => m.b q = m.twin p)
  have hu : A.card ≤ 2 := by
    apply circlePair_le_two p (m.twin p) hne
    · intro q hq
      obtain ⟨hq',_⟩ := mem_filter.mp hq
      exact hub q hq' ▸ m.unit_c q (hT hq')
    · intro q hq
      obtain ⟨hq',he⟩ := mem_filter.mp hq
      exact he ▸ m.unit_a q (hT hq')
  have hv : B'.card ≤ 2 := by
    apply circlePair_le_two p (m.twin p) hne
    · intro q hq
      obtain ⟨hq',_⟩ := mem_filter.mp hq
      exact hub q hq' ▸ m.unit_c q (hT hq')
    · intro q hq
      obtain ⟨hq',he⟩ := mem_filter.mp hq
      rw [← he, dist_comm]; exact m.unit_b q (hT hq')
  have cover : T.image f ⊆ (offTwin m T).image f ∪ (A.image f ∪ B'.image f) := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    by_cases ha : m.a q = m.twin p
    · exact mem_union_right _ (mem_union_left _ (mem_image_of_mem f (mem_filter.mpr ⟨hq,ha⟩)))
    by_cases hb : m.b q = m.twin p
    · exact mem_union_right _ (mem_union_right _ (mem_image_of_mem f (mem_filter.mpr ⟨hq,hb⟩)))
    exact mem_union_left _ (mem_image_of_mem f (mem_offTwin.mpr ⟨hq, by rw [hub q hq]; exact ⟨ha,hb⟩⟩))
  have h1 := (card_le_card cover).trans (card_union_le ..)
  have h2 := (card_union_le (A.image f) (B'.image f)).trans (Nat.add_le_add card_image_le card_image_le)
  omega

theorem offTwin_card {m : Marks} {T : Finset Plane} (hT : T ⊆ m.sites) {p : Plane}
    (hub : ∀ q ∈ T, m.c q = p) : T.card ≤ (offTwin m T).card + 4 := by
  simpa using offTwin_loss m hT hub id

/-- Euclidean metric squared, in the coordinates used by the sheet theorem. -/
theorem dist2_coords (u v : Plane) : TwinCarrier.dist2 u.ofLp v.ofLp = dist u v ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [TwinCarrier.dist2, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem unit_coords {u v : Plane} (h : dist u v = 1) : TwinCarrier.dist2 u.ofLp v.ofLp = 1 := by
  rw [dist2_coords,h]; norm_num

private theorem coord_cap (P : Finset Plane) (d : RadicalSub104.Point → Addr) {k : ℕ}
    (h : ∀ u, ((P.image WithLp.ofLp).filter (fun z => d z = u)).card ≤ k) :
    Cap P (fun z => d z.ofLp) k := by
  intro u
  have h' := h u
  rw [filter_image, card_image_of_injective _ (WithLp.ofLp_injective 2)] at h'
  exact h'

/-- Fixed partitions for a possibly pre-pruned set `S` of original marks.
The visit image counts distinct `(source address, target address, original hub)` triples.
Even cosited marks are included. No bound on the number of distinct twins is needed. -/
theorem mark_partitions (hwall : WallExists) (m : Marks) (S : Finset Plane) (hS : S ⊆ m.sites)
    {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (ha : (S.image m.a).card ≤ n)
    (hb : (S.image m.b).card ≤ n) (hac : ∀ q ∈ S, m.a q ≠ m.c q) :
    ∃ dx dy : Plane → Addr, Cap (S.image m.a) dx k ∧ Cap (S.image m.b) dy k ∧
      (S.image (visit m dx dy)).card ≤ (25600000080 * (n/k) + 4) * (S.image m.c).card := by
  classical
  let coord : Plane → RadicalSub104.Point := WithLp.ofLp
  let P := (S.image m.a).image coord
  let Q := (S.image m.b).image coord
  let H := S.image m.c
  let Z := H.image coord ∪ H.image (fun p => coord (m.twin p))
  obtain ⟨a,b,ca,cb,bound⟩ := TwinVisits.partitions hwall P Q Z hk hkn
    (card_image_le.trans ha) (card_image_le.trans hb)
  let dx := a ∘ coord
  let dy := b ∘ coord
  let L := box m dx dy
  let T (p : Plane) := S.filter (fun q => m.c q = p)
  have sub (p) : T p ⊆ S := filter_subset ..
  have hub (p q) (hq : q ∈ T p) : m.c q = p := (mem_filter.mp hq).2
  have per (p) (hp : p ∈ H) : ((T p).image L).card ≤ 25600000080 * (n/k) + 4 := by
    apply (offTwin_loss m ((sub p).trans hS) (hub p) L).trans (Nat.add_le_add_right ?_ 4)
    apply bound (offTwin m (T p)) (coord ∘ m.a) (coord ∘ m.b) coord (coord p) (coord (m.twin p))
      (mem_union_left _ (mem_image_of_mem _ hp)) (mem_union_right _ (mem_image_of_mem _ hp))
    intro q hq
    obtain ⟨ht,ha',_⟩ := mem_offTwin.mp hq
    have hs := sub p ht
    have hq' := hS hs
    have hc := hub p q ht
    refine ⟨mem_image_of_mem _ (mem_image_of_mem _ hs),mem_image_of_mem _ (mem_image_of_mem _ hs),
      ?_, ?_, unit_coords (m.unit_a q hq'), ?_, ?_, ?_⟩
    · exact (WithLp.ofLp_injective 2).ne (hc ▸ hac q hs)
    · exact (WithLp.ofLp_injective 2).ne (hc ▸ ha')
    · exact unit_coords (hc ▸ m.unit_c q hq')
    · exact unit_coords ((dist_comm ..).trans (m.unit_b q hq'))
    · exact unit_coords (hc ▸ m.unit_twin q hq')
  refine ⟨dx,dy,coord_cap _ _ ca,coord_cap _ _ cb,?_⟩
  apply card_le_mul_card_image_of_maps_to (f := Prod.snd) (t := H) ?_ _ ?_
  · intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem _ hq
  · intro p hp
    apply (card_le_card_of_injOn (t := (T p).image L) Prod.fst ?_ ?_).trans (per p hp)
    · rintro v hv
      obtain ⟨hv',hsnd⟩ := mem_filter.mp hv
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hv'
      exact mem_image_of_mem L (mem_filter.mpr ⟨hq,hsnd⟩)
    · intro v hv w hw he
      exact Prod.ext he ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)

end Erdos104.TruePackets
