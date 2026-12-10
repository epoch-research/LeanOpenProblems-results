import Submission.Framework

/-!
# The transcript tree for the cone property

A vertex consists of a level, a history of reports, and a program mapping a
report to a triangle-free cap. Only history entries strictly below the level
matter. In a clique, all later vertices give the same report at its first
level; thus their projections lie in a single cap. For any coloring, a
well-founded recursion selects one branch and a library of programs along it.
-/

namespace Erdos595.Solution

universe u
open SimpleGraph

namespace CapTranscript

variable {V : Type u} (G : SimpleGraph V)

abbrev Cap := {S : Set V // (G.induce S).CliqueFree 3}
abbrev Message := V → Cap G → ℕ
abbrev Program := Message G → Cap G

structure Vertex where
  level : V
  hist : V → Message G
  prog : Program G

variable {G} [LinearOrder V]

/-- An upward edge: the upper endpoint extends the history, and its level
belongs to the lower endpoint's cap for the next report. -/
def Arrow (x y : Vertex G) : Prop :=
  x.level < y.level ∧ G.Adj x.level y.level ∧
  (∀ i, i < x.level → x.hist i = y.hist i) ∧ y.level ∈ (x.prog (y.hist x.level)).val

def graph (G : SimpleGraph V) : SimpleGraph (Vertex G) where
  Adj x y := Arrow x y ∨ Arrow y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ (lt_irrefl x.level) ((h.elim id id).1)⟩

private theorem level_adj {x y : Vertex G} (h : (graph G).Adj x y) : G.Adj x.level y.level :=
  h.elim (fun a ↦ a.2.1) (fun a ↦ a.2.1.symm)

private theorem past_eq {x y : Vertex G} (h : (graph G).Adj x y) {i : V}
    (hx : i < x.level) (hy : i < y.level) : x.hist i = y.hist i :=
  h.elim (fun a ↦ a.2.2.1 i hx) (fun a ↦ (a.2.2.1 i hy).symm)

private theorem graph_free : (graph G).CliqueFree 4 := by
  classical
  intro s hs
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image Vertex.level
    (Finset.card_pos.mp (by rw [hs.card_eq]; decide))
  have up (y : Vertex G) (hy : y ∈ s.erase a) : Arrow a y := by
    obtain ⟨hna, hys⟩ := Finset.mem_erase.mp hy
    have e := hs.isClique (show a ∈ (s : Set (Vertex G)) from ha)
      (show y ∈ (s : Set (Vertex G)) from hys) hna.symm
    exact e.elim id (fun e' ↦ False.elim ((not_lt_of_ge (hmin y hys)) e'.1))
  obtain ⟨x, y, z, xy, xz, yz, hrem⟩ := is3Clique_iff.mp (hs.erase_of_mem ha)
  have ax := up x (by rw [hrem]; simp)
  have ay := up y (by rw [hrem]; simp)
  have az := up z (by rw [hrem]; simp)
  let C := a.prog (x.hist a.level)
  have mx : x.level ∈ C.val := ax.2.2.2
  have my : y.level ∈ C.val := by
    change y.level ∈ (a.prog (x.hist a.level)).val
    rw [past_eq xy ax.1 ay.1]
    exact ay.2.2.2
  have mz : z.level ∈ C.val := by
    change z.level ∈ (a.prog (x.hist a.level)).val
    rw [past_eq xz ax.1 az.1]
    exact az.2.2.2
  let x' : C.val := ⟨x.level, mx⟩
  let y' : C.val := ⟨y.level, my⟩
  let z' : C.val := ⟨z.level, mz⟩
  exact C.property {x', y', z'} (is3Clique_triple_iff.mpr
    ⟨level_adj xy, level_adj xz, level_adj yz⟩)

/-- A diagonal choice: all cap requests can be served on a single report
fiber, by programs taking the requested values at that report itself. -/
private theorem diagonal {C T : Type u} (r : (T → C) → T) :
    ∃ g : T, ∃ lib : C → T → C, ∀ A, r (lib A) = g ∧ lib A g = A := by
  classical
  have h : ∃ g : T, ∀ A : C, ∃ σ : T → C, r σ = g ∧ σ g = A := by
    by_contra! h
    choose miss hm using h
    exact hm (r miss) miss rfl rfl
  obtain ⟨g, hg⟩ := h
  choose lib hl using hg
  exact ⟨g, lib, hl⟩

private structure Entry (G : SimpleGraph V) where
  hist : V → Message G
  msg : Message G
  lib : Cap G → Program G

private def node (p : V) (e : Entry G) (A : Cap G) : Vertex G := ⟨p, e.hist, e.lib A⟩

/-- The stage law records the past history, the realized caps, and every color
to an earlier library vertex (independently of the current cap). -/
private structure Good (c : Vertex G → Vertex G → ℕ) (p : V)
    (prev : ∀ i, i < p → Entry G) (e : Entry G) : Prop where
  history : ∀ i (hi : i < p), e.hist i = (prev i hi).msg
  realizes : ∀ A, e.lib A e.msg = A
  report : ∀ i (hi : i < p) (A B : Cap G), c (node i (prev i hi) A) (node p e B) = e.msg i A

private theorem exists_good (c : Vertex G → Vertex G → ℕ) (p : V)
    (prev : ∀ i, i < p → Entry G) : ∃ e, Good c p prev e := by
  classical
  let b : V → Message G := fun i ↦ if hi : i < p then (prev i hi).msg else fun _ _ ↦ 0
  let r : Program G → Message G := fun σ i A ↦
    if hi : i < p then c (node i (prev i hi) A) ⟨p, b, σ⟩ else 0
  obtain ⟨g, lib, hl⟩ := diagonal r
  refine ⟨⟨b, g, lib⟩, ?_, ?_, ?_⟩
  · intro i hi
    exact dif_pos hi
  · intro A
    exact (hl A).2
  · intro i hi A B
    have hr := congrFun (congrFun (hl B).1 i) A
    simpa only [r, dif_pos hi, node] using hr

variable [WellFoundedLT V]

private noncomputable def archive (c : Vertex G → Vertex G → ℕ) : V → Entry G :=
  wellFounded_lt.fix fun p prev ↦ (exists_good c p prev).choose

private theorem archive_good (c : Vertex G → Vertex G → ℕ) (p : V) :
    Good c p (fun i _ ↦ archive c i) (archive c p) := by
  have he : archive c p = (exists_good c p (fun i _ ↦ archive c i)).choose := by
    unfold archive
    rw [WellFounded.fix_eq]
  rw [he]
  exact (exists_good c p (fun i _ ↦ archive c i)).choose_spec

private noncomputable def library (c : Vertex G → Vertex G → ℕ) (p : V) (A : Cap G) : Vertex G :=
  node p (archive c p) A

private theorem library_edge (c : Vertex G → Vertex G → ℕ) {p q : V} (hpq : p < q)
    (e : G.Adj p q) (A B : Cap G) (hq : q ∈ A.val) :
    (graph G).Adj (library c p A) (library c q B) := by
  refine Or.inl ⟨hpq, e, ?_, ?_⟩
  · intro i hi
    exact ((archive_good c p).history i hi).trans
      ((archive_good c q).history i (hi.trans hpq)).symm
  · change q ∈ ((archive c p).lib A ((archive c q).hist p)).val
    rw [(archive_good c q).history p hpq, (archive_good c p).realizes A]
    exact hq

private theorem library_color (c : Vertex G → Vertex G → ℕ) {p q : V} (hpq : p < q)
    (A B : Cap G) : c (library c p A) (library c q B) = (archive c q).msg p A :=
  (archive_good c q).report p hpq A B

/-- Use the sets of possible library colors as the input edge coloring of the
cone property. The apex requests the entire rim as its cap. A monochromatic
vertex pair on the rim then has a matching color available on its own edge. -/
private theorem mono_triangle (hG : ConeProperty G) (c : Vertex G → Vertex G → ℕ) :
    ∃ (n : ℕ) (x y z : Vertex G),
      (graph G).Adj x y ∧ (graph G).Adj x z ∧ (graph G).Adj y z ∧
      c x y = n ∧ c x z = n ∧ c y z = n := by
  let d (p q : V) : Set ℕ := {n | ∃ A : Cap G, q ∈ A.val ∧ (archive c q).msg p A = n}
  obtain ⟨p, D, S, apex, rim, tf, chrom⟩ := hG d
  let A : Cap G := ⟨S, tf⟩
  let f (q : S) := (archive c q.val).msg p A
  have pair : ∃ q r : S, q.val < r.val ∧ G.Adj q.val r.val ∧ f q = f r := by
    obtain ⟨q, r, e, heq⟩ := chrom f
    exact (lt_or_gt_of_ne e.ne).elim
      (fun h ↦ ⟨q, r, h, e, heq⟩) (fun h ↦ ⟨r, q, h, e.symm, heq.symm⟩)
  obtain ⟨q, r, hqr, e, heq⟩ := pair
  have hq := apex q.val q.property
  have hr := apex r.val r.property
  have hnD : f q ∈ D := by
    rw [← hq.2.2]
    exact ⟨A, q.property, rfl⟩
  have hn : f q ∈ d q.val r.val := by
    rw [rim q.val q.property r.val r.property hqr e]
    exact hnD
  obtain ⟨C, hC, hc⟩ := hn
  exact ⟨f q, library c p A, library c q.val C, library c r.val A,
    library_edge c hq.1 hq.2.1 A C q.property,
    library_edge c hr.1 hr.2.1 A A r.property,
    library_edge c hqr e C A hC,
    library_color c hq.1 A C, (library_color c hr.1 A A).trans heq.symm,
    (library_color c hqr C A).trans hc⟩

end CapTranscript

open CapTranscript in
/-- A well-ordered graph with the cone property yields a `K₄`-free graph
which is not the union of countably many triangle-free graphs. -/
theorem capFinal {V : Type u} [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph V)
    (hG : ConeProperty G) : ∃ (W : Type u) (J : SimpleGraph W),
    J.CliqueFree 4 ∧ ¬ ∃ H : ℕ → SimpleGraph W, (∀ i, (H i).CliqueFree 3) ∧ J = ⨆ i, H i := by
  classical
  refine ⟨Vertex G, graph G, graph_free, ?_⟩
  rintro ⟨H, tf, cov⟩
  let c (x y : Vertex G) : ℕ := if h : ∃ n, (H n).Adj x y then h.choose else 0
  have hc (x y : Vertex G) (e : (graph G).Adj x y) : (H (c x y)).Adj x y := by
    rw [cov] at e
    have h := iSup_adj.mp e
    simpa only [c, dif_pos h] using h.choose_spec
  obtain ⟨n, x, y, z, xy, xz, yz, cxy, cxz, cyz⟩ := mono_triangle hG c
  exact tf n {x, y, z} (is3Clique_triple_iff.mpr
    ⟨cxy ▸ hc x y xy, cxz ▸ hc x z xz, cyz ▸ hc y z yz⟩)

end Erdos595.Solution
