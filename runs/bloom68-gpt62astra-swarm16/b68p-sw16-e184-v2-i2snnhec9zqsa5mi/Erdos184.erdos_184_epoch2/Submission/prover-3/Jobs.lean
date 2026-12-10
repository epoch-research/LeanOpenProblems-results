import FormalConjecturesUtil

/-! # Combining independently generated families of routing demands

Within a block the closures of owner-internal paths, the concatenations of paired spokes
and the lift of dangling-quotient cycles share the same supply of edges. We can send these
families together to a scheduler by disjoint sums of job and batch identifiers. Vertices
are *not* copied. Endpoint loads add, while the bound on simultaneous jobs in a batch
is just a maximum. Any edge-disjoint result restricts to the original families with
cross-family disjointness retained.
-/
namespace EGJobs
open Finset SimpleGraph
open scoped Classical
variable {V W I J β γ : Type*}

/-- A finite list of terminal pairs indexed without repetitions; distinct indices may
have equal terminals. Jobs with the same batch must be routed with disjoint supports. -/
structure Family (V I β : Type*) where
  src : I → V
  dst : I → V
  batch : I → β
  mask : I → Finset V := fun _ ↦ ∅

/-- Assemble two inputs for the same physical block. -/
def Family.sum (f : Family V I β) (g : Family V J γ) : Family V (I ⊕ J) (β ⊕ γ) where
  src := Sum.elim f.src g.src
  dst := Sum.elim f.dst g.dst
  batch := Sum.elim (Sum.inl ∘ f.batch) (Sum.inr ∘ g.batch)
  mask := Sum.elim f.mask g.mask

/-- Number of terminal incidences at `v` (both ends counted if coincident). -/
noncomputable def Family.load [Fintype I] (f : Family V I β) (v : V) :=
  ∑ i : I, ((if f.src i = v then 1 else 0) + (if f.dst i = v then 1 else 0) : ℕ)

noncomputable def Family.batchCard [Fintype I] (f : Family V I β) (z : β) :=
  ∑ i : I, (if f.batch i = z then 1 else 0 : ℕ)

@[simp] lemma Family.load_sum [Fintype I] [Fintype J] (f : Family V I β) (g : Family V J γ) (v : V) :
    (f.sum g).load v = f.load v + g.load v := by
  unfold Family.load
  rw [Fintype.sum_sum_type]
  apply congrArg₂ Nat.add
  · apply sum_congr rfl; intro i _
    by_cases h : f.src i = v <;> by_cases h' : f.dst i = v <;> simp [Family.sum, h, h']
  · apply sum_congr rfl; intro i _
    by_cases h : g.src i = v <;> by_cases h' : g.dst i = v <;> simp [Family.sum, h, h']

@[simp] lemma Family.batchCard_sum_left [Fintype I] [Fintype J] (f : Family V I β)
    (g : Family V J γ) (z : β) : (f.sum g).batchCard (.inl z) = f.batchCard z := by
  unfold Family.batchCard
  rw [Fintype.sum_sum_type]; simp [Family.sum]

@[simp] lemma Family.batchCard_sum_right [Fintype I] [Fintype J] (f : Family V I β)
    (g : Family V J γ) (z : γ) : (f.sum g).batchCard (.inr z) = g.batchCard z := by
  unfold Family.batchCard
  rw [Fintype.sum_sum_type]; simp [Family.sum]

/-- Size, cumulative endpoint load, simultaneous requests in a batch, and mask size. -/
structure Limits [Fintype I] (f : Family V I β) (num load simult forbid : ℕ) : Prop where
  card_jobs : Fintype.card I ≤ num
  load_le (v : V) : f.load v ≤ load
  batch_le (z : β) : f.batchCard z ≤ simult
  mask_le (i : I) : (f.mask i).card ≤ forbid

lemma Limits.sum [Fintype I] [Fintype J] {f : Family V I β} {g : Family V J γ}
    {nf df wf qf ng dg wg qg : ℕ} (hf : Limits f nf df wf qf) (hg : Limits g ng dg wg qg) :
    Limits (f.sum g) (nf+ng) (df+dg) (max wf wg) (max qf qg) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum]; exact add_le_add hf.card_jobs hg.card_jobs
  · intro v; rw [Family.load_sum]; exact add_le_add (hf.load_le v) (hg.load_le v)
  · intro z; cases z with
    | inl v => rw [Family.batchCard_sum_left]; exact (hf.batch_le v).trans (le_max_left ..)
    | inr v => rw [Family.batchCard_sum_right]; exact (hg.batch_le v).trans (le_max_right ..)
  · intro i; cases i with
    | inl i => exact (hf.mask_le i).trans (le_max_left ..)
    | inr i => exact (hg.mask_le i).trans (le_max_right ..)

lemma Limits.mono [Fintype I] {f : Family V I β} {n d c q n' d' c' q' : ℕ}
    (h : Limits f n d c q) (hn : n ≤ n') (hd : d ≤ d') (hc : c ≤ c') (hq : q ≤ q') :
    Limits f n' d' c' q' :=
  ⟨h.card_jobs.trans hn, (h.load_le · |>.trans hd), (h.batch_le · |>.trans hc),
    (h.mask_le · |>.trans hq)⟩

/-- In every batch no terminal is shared by distinct jobs. -/
def Family.Compatible (f : Family V I β) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → f.batch i = f.batch j →
    f.src i ≠ f.src j ∧ f.src i ≠ f.dst j ∧ f.dst i ≠ f.src j ∧ f.dst i ≠ f.dst j

lemma Family.Compatible.sum {f : Family V I β} {g : Family V J γ}
    (hf : f.Compatible) (hg : g.Compatible) : (f.sum g).Compatible := by
  rintro (i | i) (j | j) h hp <;> simp_all [Family.sum, Family.Compatible]

/-- All terminals belong to `T`, and a job never forbids its own terminals. -/
def Family.Inside (f : Family V I β) (T : Set V) : Prop :=
  ∀ i, f.src i ∈ T ∧ f.dst i ∈ T ∧ f.src i ∉ f.mask i ∧ f.dst i ∉ f.mask i

lemma Family.Inside.sum {f : Family V I β} {g : Family V J γ} {T : Set V}
    (hf : f.Inside T) (hg : g.Inside T) : (f.sum g).Inside T := fun i ↦ Sum.rec hf hg i

/-- Restrict a request family to a subset, keeping its original names and masks. -/
def Family.restrict (f : Family V I β) (s : Set I) : Family V s β where
  src i := f.src i
  dst i := f.dst i
  batch i := f.batch i
  mask i := f.mask i

/-- A batch compatible assignment of edge-disjoint simple routes. -/
structure Schedule (G : SimpleGraph V) (f : Family V I β) (U : Set V) where
  path (i : I) : G.Walk (f.src i) (f.dst i)
  isPath (i : I) : (path i).IsPath
  disjEdges : Pairwise (fun i j ↦ Disjoint (path i).edgeSet (path j).edgeSet)
  disjSameBatch : ∀ ⦃i j⦄, i ≠ j → f.batch i = f.batch j →
    (path i).support.Disjoint (path j).support
  avoids (i : I) : ∀ x ∈ (path i).support, x ∉ f.mask i
  uses (i : I) : ∀ x ∈ (path i).support, x = f.src i ∨ x = f.dst i ∨ x ∈ U

variable {G : SimpleGraph V} {U : Set V}

def Schedule.left {f : Family V I β} {g : Family V J γ} (p : Schedule G (f.sum g) U) : Schedule G f U where
  path i := p.path (.inl i)
  isPath i := p.isPath (.inl i)
  disjEdges _ _ h := p.disjEdges (fun e ↦ h (Sum.inl.inj e))
  disjSameBatch _ _ h hb := p.disjSameBatch (fun e ↦ h (Sum.inl.inj e)) (congrArg Sum.inl hb)
  avoids i := p.avoids (.inl i)
  uses i := p.uses (.inl i)

def Schedule.right {f : Family V I β} {g : Family V J γ} (p : Schedule G (f.sum g) U) : Schedule G g U where
  path i := p.path (.inr i)
  isPath i := p.isPath (.inr i)
  disjEdges _ _ h := p.disjEdges (fun e ↦ h (Sum.inr.inj e))
  disjSameBatch _ _ h hb := p.disjSameBatch (fun e ↦ h (Sum.inr.inj e)) (congrArg Sum.inr hb)
  avoids i := p.avoids (.inr i)
  uses i := p.uses (.inr i)

lemma Schedule.left_right_edges {f : Family V I β} {g : Family V J γ}
    (p : Schedule G (f.sum g) U) (i : I) (j : J) :
    Disjoint (p.left.path i).edgeSet (p.right.path j).edgeSet :=
  p.disjEdges (i := Sum.inl i) (j := Sum.inr j) Sum.inl_ne_inr

def Schedule.restrict {f : Family V I β} (p : Schedule G f U) (s : Set I) :
    Schedule G (f.restrict s) U where
  path i := p.path i
  isPath i := p.isPath i
  disjEdges _ _ h := p.disjEdges fun e ↦ h (Subtype.ext e)
  disjSameBatch _ _ h hb := p.disjSameBatch (fun e ↦ h (Subtype.ext e)) hb
  avoids i := p.avoids i
  uses i := p.uses i

end EGJobs
