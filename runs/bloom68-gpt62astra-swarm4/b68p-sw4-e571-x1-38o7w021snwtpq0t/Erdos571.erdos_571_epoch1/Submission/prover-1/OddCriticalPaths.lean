import Submission.OddBucket
import Submission.OddBush
import Submission.OddKernel
import Submission.ShortPath

/-!
# Actual path tables for the critical odd link

The candidate in a bucket is the suffix of an actual rich lift, with its first
edge removed. Thus its *whole* vertex set is the off-tooth footprint for the
bucket lemma. After fixing its root, only its strictly positive coordinates
have to pay a collision charge.
-/

namespace Erdos571.OddCritical
open Finset Function OddBush OddBush.StemPath
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {r : ℕ}

theorem root_mem (p : StemPath G r) : p.root ∈ p.vertices :=
  p.mem_vertices_iff.mpr (Or.inl rfl)

theorem tip_mem (p : StemPath G r) : p.tip ∈ p.vertices := by
  classical
  exact mem_image_of_mem _ (mem_univ (Fin.last r))

theorem root_off (p : StemPath G r) : p.root ∉ p.foot := by
  classical
  intro h; obtain ⟨i, _, e⟩ := mem_image.mp h
  exact i.succ_ne_zero (p.val.injective e)

theorem full_size (p : StemPath G r) : #p.vertices ≤ r+1 := by
  classical
  exact card_image_le.trans_eq (by simp)

theorem pos_sub (p : StemPath G r) : p.foot ⊆ p.vertices :=
  fun _ hz ↦ p.mem_vertices_iff.mpr (Or.inr hz)

/-- The actual length-`r` block after the first edge. -/
def afterFirst (p : SP.Path G (r+1)) : StemPath G r :=
  ⟨⟨fun i ↦ p.val i.succ, p.val.injective.comp (Fin.succ_injective _)⟩, fun i ↦ p.property i.succ⟩

private theorem avoids_old {u y : V} {U : Finset V} {p : SP.Path G (r+1)}
    (hr : 0 < r) (hu : p.start = u) (hy : p.finish = y) (safe : p.Avoids U) :
    G.Adj u (afterFirst p).root ∧ (afterFirst p).tip = y ∧ u ∉ (afterFirst p).vertices ∧
    (afterFirst p).root ≠ y ∧ ∀ z ∈ (afterFirst p).vertices, z ≠ y → z ∉ U := by
  classical
  refine ⟨hu ▸ p.property 0, hy, ?_, ?_, ?_⟩
  · intro h; obtain ⟨i, _, e⟩ := mem_image.mp h
    exact i.succ_ne_zero (p.val.injective (e.trans hu.symm))
  · intro e
    have eq := congrArg Fin.val (p.val.injective (e.trans hy.symm))
    change 1 = r+1 at eq; omega
  · intro z hz ne; obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    apply safe i.succ (Nat.succ_pos _)
    have hn : i ≠ Fin.last r := by rintro rfl; exact ne hy
    have h : i.val ≠ r := fun e ↦ hn (Fin.ext e)
    have := i.isLt; change i.val+1 < r+1; omega

/-- Independently at one endpoint: use `Rich` repeatedly, with the union of the
previous vertex sets as taboo for *interiors* of the next full lift. Its first
neighbor is interior since `0 < r`. -/
theorem lifts_at (u y : V) (r C A : ℕ) (hr : 0 < r) (room : C*(r+1) ≤ A)
    (red : SP.Rich G (r+1) A u y) :
    ∃ Q : Finset (StemPath G r), #Q = C ∧
      (∀ p ∈ Q, G.Adj u p.root ∧ p.tip = y ∧ u ∉ p.vertices) ∧
      ∀ p ∈ Q, ∀ q ∈ Q, ∀ z ∈ p.vertices, z ∈ q.vertices → z ≠ y → p = q := by
  classical
  induction C with
  | zero => exact ⟨∅, by simp⟩
  | succ C ih =>
    obtain ⟨Q, card, spec, unique⟩ := ih ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans room)
    let U := Q.biUnion vertices
    have hU : #U ≤ A := (card_biUnion_le_card_mul Q vertices _ (fun p _ ↦ full_size p)).trans
      (card ▸ (Nat.mul_le_mul_right _ (Nat.le_succ C)).trans room)
    obtain ⟨p, hu, hy, safe⟩ := red U hU
    obtain ⟨adj, tip_eq, off, root_ne, fresh⟩ := avoids_old hr hu hy safe
    let t := afterFirst p
    have sep (q) (hq : q ∈ Q) (z) (ht : z ∈ t.vertices) (hz : z ∈ q.vertices) (hne : z ≠ y) : False :=
      fresh z ht hne (mem_biUnion.mpr ⟨q,hq,hz⟩)
    have newt : t ∉ Q := fun h ↦ sep _ h _ (root_mem t) (root_mem t) root_ne
    refine ⟨insert t Q, by simp [newt, card], (forall_mem_insert ..).mpr ⟨⟨adj,tip_eq,off⟩,spec⟩, ?_⟩
    intro a ha b hb z hza hzb hne
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · rfl
    · exact (sep _ hb z hza hzb hne).elim
    · exact (sep _ ha z hzb hza hne).elim
    · exact unique a ha b hb z hza hzb hne

open Classical in
/-- All candidates are actual suffix paths. The `linked` and `off` fields
restore the removed first edge to the common tooth without repeating a vertex. -/
structure Table (G : SimpleGraph V) (r : ℕ) (u : V) (Y : Finset V) (C : ℕ) where
  paths : Finset (StemPath G r)
  tips : ∀ p ∈ paths, p.tip ∈ Y
  linked : ∀ p ∈ paths, G.Adj u p.root
  off : ∀ p ∈ paths, u ∉ p.vertices
  count : ∀ y ∈ Y, #(paths.filter fun p ↦ p.tip = y) = C
  unique : ∀ p ∈ paths, ∀ q ∈ paths, p.tip = q.tip →
    ∀ z ∈ p.vertices, z ∈ q.vertices → z ≠ p.tip → p = q

/-- Union the per-tip packings. Taking a set rather than a multiset neither
loses a lift nor counts a suffix twice: its final coordinate determines its row. -/
theorem make_table (u : V) (Y : Finset V) (r C A : ℕ) (hr : 0 < r) (room : C*(r+1) ≤ A)
    (red : ∀ y ∈ Y, SP.Rich G (r+1) A u y) : Nonempty (Table G r u Y C) := by
  classical
  choose Q hc spec uniq using fun y hy ↦ lifts_at u y r C A hr room (red y hy)
  let row := fun y ↦ if hy : y ∈ Y then Q y hy else ∅
  have rowEq (y) (hy : y ∈ Y) : row y = Q y hy := dif_pos hy
  let paths := Y.biUnion row
  have info (p) (hp : p ∈ paths) : ∃ h : p.tip ∈ Y, p ∈ Q p.tip h := by
    obtain ⟨y,hy,hp⟩ := mem_biUnion.mp hp; rw [rowEq y hy] at hp
    have eq := (spec y hy p hp).2.1
    subst y; exact ⟨hy,hp⟩
  have pspec (p) (hp : p ∈ paths) : G.Adj u p.root ∧ u ∉ p.vertices := by
    obtain ⟨hy,hp⟩ := info p hp; exact ⟨(spec _ hy p hp).1, (spec _ hy p hp).2.2⟩
  refine ⟨⟨paths, fun p hp ↦ (info p hp).choose, fun p hp ↦ (pspec p hp).1,
    fun p hp ↦ (pspec p hp).2, ?_, ?_⟩⟩
  · intro y hy
    have eq : (paths.filter fun p ↦ p.tip = y) = Q y hy := by
      ext p; constructor
      · intro hf; obtain ⟨hp,eq⟩ := mem_filter.mp hf
        subst y; exact (info p hp).choose_spec
      · intro hp; exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,hy,rowEq y hy ▸ hp⟩, (spec y hy p hp).2.1⟩
    rw [eq,hc]
  · intro p hp q hq he z hz hz' ne
    obtain ⟨hy,ha⟩ := info p hp; obtain ⟨hy',hb⟩ := info q hq
    have hb' : q ∈ row p.tip := he ▸ (rowEq q.tip hy' ▸ hb)
    exact uniq _ hy p ha q (rowEq p.tip hy ▸ hb') z hz hz' ne

namespace Table
variable {u : V} {Y : Finset V} {C : ℕ} (F : Table G r u Y C)

open Classical in
/-- Off-`u` footprint = the *full* vertex set of the suffix; first neighbor =
its root. This specializes the abstract `OddBucket.System` without any axiom
about the existence, multiplicities, or footprints of path candidates. -/
def system [Fintype (G.neighborSet u)] (bucket : V → V) : OddBucket.System V V (StemPath G r) where
  u := u
  Y := Y
  N := G.neighborFinset u
  paths := F.paths
  bucket := bucket
  tip := tip
  start := root
  foot := vertices
  tip_Y := F.tips _
  start_N := fun {p} hp ↦ (G.mem_neighborFinset _ _).mpr (F.linked p hp)
  tip_foot := fun {p} _ ↦ tip_mem p
  start_foot := fun {p} _ ↦ root_mem p
  u_not_foot := F.off _
  unique_off_tip := fun {p q} hp hq eq {z} ne hzp hzq ↦ F.unique p hp q hq eq z hzp hzq ne.symm

variable [∀ x, Fintype (G.neighborSet x)]

/-- One fresh suffix in the *entire* fixed-start fan, not just the bucket.
The saving of a degree comes from `StemPath.card_hit_le` at the suffix root. -/
theorem fresh (bucket : V → V) (x : V) (W : Finset V) {D T : ℕ} (deg : ∀ v, G.degree v ≤ D)
    (high : T ≤ #((F.system bucket).fan x)) (big : #W * (r*D^(r-1)) < T) :
    ∃ p ∈ F.paths, p.root = x ∧ Disjoint p.foot W := by
  classical
  let I := F.system bucket
  have rooted (p) (hp : p ∈ I.fan x) : p.root = x := (mem_filter.mp hp).2
  obtain ⟨p,hp,dis⟩ := OddBucket.fresh_tail I x W high (L := r*D^(r-1)) (fun z _ ne ↦ by
    apply (card_le_card (t := (I.fan x).filter fun p ↦ z ∈ p.foot) ?_).trans
        (StemPath.card_hit_le deg _ rooted z)
    intro p hp
    obtain ⟨hq,hz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hq,(p.mem_vertices_iff.mp hz).resolve_left (fun e ↦ ne (e.trans (rooted _ hq)))⟩)
    ((Nat.mul_le_mul_right _ (card_le_card (erase_subset ..))).trans_lt big)
  refine ⟨p,(mem_filter.mp hp).1,rooted _ hp,disjoint_left.mpr fun z hz hw ↦ ?_⟩
  exact disjoint_left.mp dis (pos_sub _ hz) (mem_erase.mpr ⟨fun e ↦ root_off p (e.trans (rooted _ hp).symm ▸ hz), hw⟩)
end Table

/-- A *single* actual path from `w` to `y` whose penultimate vertex is `b`.
In contrast to two unrelated reachability assertions this certifies that the
last edge really extends this prefix without repeating a vertex. -/
def ScaffoldAt (G : SimpleGraph V) (n : ℕ) (w b y : V) : Prop :=
  ∃ p : StemPath G (n+1), p.root = w ∧ p.tip = y ∧ p.val (Fin.last n).castSucc = b

namespace ScaffoldAt
variable {n : ℕ} {w b y : V} (H : ScaffoldAt G n w b y)
include H

theorem adjacent : G.Adj b y := by
  obtain ⟨p,_,hy,hb⟩ := H; exact hb ▸ hy ▸ p.adj (Fin.last n)

theorem prefix_path : ∃ q : StemPath G n, q.root = w ∧ q.tip = b := by
  obtain ⟨p,hw,_,hb⟩ := H
  exact ⟨⟨⟨fun i ↦ p.val i.castSucc, p.val.injective.comp (Fin.castSucc_injective _)⟩,
    fun i ↦ p.adj i.castSucc⟩,hw,hb⟩

theorem reachable [Fintype V] : b ∈ OddKernel.gamma G n w := by
  obtain ⟨q,hw,hb⟩ := H.prefix_path
  exact OddKernel.mem_gamma.mpr ⟨q.val,hw,hb,q.val.injective,q.property⟩
end ScaffoldAt

open Classical in
/-- Choose one length-`n+1` simple scaffold for each tip and bucket by its
penultimate vertex. For `n=0` the prefix is a point: the hub is precisely `w`. -/
theorem scaffold [Fintype V] (w : V) (Y : Finset V) (n D : ℕ) (deg : ∀ v, G.degree v ≤ D)
    (reach : Y ⊆ OddKernel.gamma G (n+1) w) : ∃ b : V → V,
      (∀ y ∈ Y, ScaffoldAt G n w (b y) y) ∧ #(Y.image b) ≤ D^n := by
  classical
  have step (y) (hy : y ∈ Y) : ∃ z, ScaffoldAt G n w z y := by
    obtain ⟨p,hs,ht,inj,adj⟩ := OddKernel.mem_gamma.mp (reach hy)
    exact ⟨_,⟨⟨p,inj⟩,adj⟩,hs,ht,rfl⟩
  let b := fun y ↦ if hy : y ∈ Y then (step y hy).choose else w
  have spec (y) (hy : y ∈ Y) : ScaffoldAt G n w (b y) y := by
    simpa only [b,dif_pos hy] using (step y hy).choose_spec
  refine ⟨b,spec,(card_le_card ?_).trans (OddKernel.card_gamma deg n w)⟩
  intro z hz; obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; exact (spec y hy).reachable

end
end Erdos571.OddCritical
