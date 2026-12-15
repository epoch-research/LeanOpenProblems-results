import Submission.EdgeRootExtraction713

/-!
# Rich/poor edge bounds from rooted gluing

This file is independent of `Submission.Spec`. Copies are non-induced. The
rooted-gluing hypothesis used below must hold for *both* possible identifications
of the unordered root edge; no edge-flipping automorphism is assumed.
Nothing here claims to solve Problem 713.
-/

open SimpleGraph EdgeRootExtraction713

namespace EdgeRootGluing713

universe u v w z

open scoped Classical in
/-- Abstract rich/poor inequality. The poor graph is obtained by deleting
`rich`. Its `A`-freeness and the hitting blockers are explicit hypotheses.
The blocker extraction theorem gives a spanning `B`-free graph, so the
no-isolates hypothesis on `B` is needed. -/
theorem extremal_bound_of_blockers_and_poor_free
    {U : Type u} {W : Type w} {V : Type v} [Fintype V]
    (A : SimpleGraph U) (B : SimpleGraph W) (G : SimpleGraph V)
    (b0 b1 : W) (hb : B.Adj b0 b1)
    (rich : Finset (Sym2 V)) (blocker : Sym2 V → Finset V) (h : ℕ)
    (hedges : ∀ e ∈ rich, e ∈ G.edgeSet)
    (hsize : ∀ e ∈ rich, (blocker e).card ≤ h)
    (hdisj : ∀ e ∈ rich, Disjoint e.toFinset (blocker e))
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (hhit : ∀ ψ : B.Copy G, s(ψ b0, ψ b1) ∈ rich →
      ∃ x, ψ x ∈ blocker s(ψ b0, ψ b1))
    (hpoor : A.Free (G.deleteEdges (rich : Set (Sym2 V)))) :
    G.edgeFinset.card ≤ extremalNumber (Fintype.card V) A +
      2 ^ (h + 2) * extremalNumber (Fintype.card V) B := by
  classical
  have hsub : rich ⊆ G.edgeFinset := by
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (hedges e he)
  obtain ⟨_S, H, _hHG, _hHE, _hsafe, hcount, hfree⟩ :=
    exists_spanning_blocker_extraction_free B G b0 b1 hb rich blocker h
      hedges hsize hdisj hnoisolates hhit
  have hsplit : (G.deleteEdges (rich : Set (Sym2 V))).edgeFinset.card + rich.card =
      G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset_deleteEdges, Finset.card_sdiff_add_card_eq_card hsub]
  have hpoorbound := SimpleGraph.card_edgeFinset_le_extremalNumber hpoor
  have hrichbound := SimpleGraph.card_edgeFinset_le_extremalNumber hfree
  calc
    G.edgeFinset.card = (G.deleteEdges (rich : Set (Sym2 V))).edgeFinset.card + rich.card :=
      hsplit.symm
    _ ≤ extremalNumber (Fintype.card V) A + 2 ^ (h + 2) * H.edgeFinset.card :=
      Nat.add_le_add hpoorbound hcount
    _ ≤ extremalNumber (Fintype.card V) A +
        2 ^ (h + 2) * extremalNumber (Fintype.card V) B :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hrichbound) _

/-- Sound rooted gluing in a particular host. If the two unordered root
edges agree and the copy images meet nowhere else, `T` embeds in the host.
The intersection condition is symmetric in the sense relevant here: equality
of unordered root edges guarantees that both endpoints occur in both images.
No chosen orientation or root-flipping automorphism is assumed. -/
def RootedGluingOn {U : Type u} {W : Type w} {X : Type z} {V : Type v}
    (A : SimpleGraph U) (a0 a1 : U) (B : SimpleGraph W) (b0 b1 : W)
    (T : SimpleGraph X) (G : SimpleGraph V) : Prop :=
  ∀ (φ : A.Copy G) (ψ : B.Copy G),
    s(φ a0, φ a1) = s(ψ b0, ψ b1) →
    (∀ x y, φ x = ψ y → φ x ∈ s(φ a0, φ a1)) → T ⊑ G

/-- The explicit soundness assumption for every finite small host. -/
def SoundFiniteRootedGluing {U : Type u} {W : Type w} {X : Type z}
    (A : SimpleGraph U) (a0 a1 : U) (B : SimpleGraph W) (b0 b1 : W)
    (T : SimpleGraph X) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    RootedGluingOn A a0 a1 B b0 b1 T G

/-- Small finite hosts suffice: transport along a finite-vertex bijection
proves the gluing property for finite hosts in any universe. -/
theorem sound_gluing_all_universes
    {U : Type u} {W : Type w} {X : Type z} {V : Type v} [Fintype V]
    (A : SimpleGraph U) (a0 a1 : U) (B : SimpleGraph W) (b0 b1 : W)
    (T : SimpleGraph X)
    (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T) (G : SimpleGraph V) :
    RootedGluingOn A a0 a1 B b0 b1 T G := by
  classical
  intro φ ψ hroot hmeet
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let Q : SimpleGraph (Fin (Fintype.card V)) := G.map e
  let i : G ≃g Q := SimpleGraph.Iso.map e G
  let φ' : A.Copy Q := i.toCopy.comp φ
  let ψ' : B.Copy Q := i.toCopy.comp ψ
  have hroot' : s(φ' a0, φ' a1) = s(ψ' b0, ψ' b1) := by
    change s(e (φ a0), e (φ a1)) = s(e (ψ b0), e (ψ b1))
    simpa using congrArg (Sym2.map e) hroot
  have hmeet' : ∀ x y, φ' x = ψ' y → φ' x ∈ s(φ' a0, φ' a1) := by
    intro x y heq
    have heq' : φ x = ψ y := by
      apply e.injective
      change e (φ x) = e (ψ y) at heq
      exact heq
    have hm := hmeet x y heq'
    change e (φ x) ∈ s(e (φ a0), e (φ a1))
    rw [Sym2.mem_iff] at hm ⊢
    rcases hm with hm | hm
    · exact Or.inl (congrArg e hm)
    · exact Or.inr (congrArg e hm)
  obtain ⟨τ⟩ := hsound (Fin (Fintype.card V)) Q φ' ψ' hroot' hmeet'
  exact ⟨i.symm.toCopy.comp τ⟩

open scoped Classical in
/-- Host edges which occur as the unordered root edge of a copy of `A`. -/
noncomputable def richEdges {U : Type u} {V : Type v} [Fintype V]
    (A : SimpleGraph U) (G : SimpleGraph V) (a0 a1 : U) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ φ : A.Copy G, s(φ a0, φ a1) = e)

open scoped Classical in
theorem mem_richEdges {U : Type u} {V : Type v} [Fintype V]
    (A : SimpleGraph U) (G : SimpleGraph V) (a0 a1 : U) (e : Sym2 V) :
    e ∈ richEdges A G a0 a1 ↔
      e ∈ G.edgeFinset ∧ ∃ φ : A.Copy G, s(φ a0, φ a1) = e := by
  classical
  simp [richEdges]

open scoped Classical in
/-- A fixed copy witnessing richness of an edge. -/
noncomputable def richWitness {U : Type u} {V : Type v} [Fintype V]
    (A : SimpleGraph U) (G : SimpleGraph V) (a0 a1 : U) (e : Sym2 V)
    (he : e ∈ richEdges A G a0 a1) : A.Copy G :=
  Classical.choose ((mem_richEdges A G a0 a1 e).mp he).2

open scoped Classical in
theorem richWitness_root {U : Type u} {V : Type v} [Fintype V]
    (A : SimpleGraph U) (G : SimpleGraph V) (a0 a1 : U) (e : Sym2 V)
    (he : e ∈ richEdges A G a0 a1) :
    s(richWitness A G a0 a1 e he a0, richWitness A G a0 a1 e he a1) = e :=
  Classical.choose_spec ((mem_richEdges A G a0 a1 e).mp he).2

open scoped Classical in
/-- Delete the two endpoints from the image of a fixed rich witness. Values
at non-rich edges are irrelevant and are set to the empty finset. -/
noncomputable def richBlocker {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    (A : SimpleGraph U) (G : SimpleGraph V) (a0 a1 : U) (e : Sym2 V) : Finset V :=
  if he : e ∈ richEdges A G a0 a1 then
    Finset.univ.image (fun x => richWitness A G a0 a1 e he x) \ e.toFinset
  else ∅

open scoped Classical in
theorem rich_root_subset_witness_image {U : Type u} {V : Type v}
    [Fintype V] (A : SimpleGraph U) (G : SimpleGraph V) (a0 a1 : U) [Fintype U]
    (e : Sym2 V) (he : e ∈ richEdges A G a0 a1) :
    e.toFinset ⊆ Finset.univ.image (fun x => richWitness A G a0 a1 e he x) := by
  classical
  intro x hx
  have hx' : x = richWitness A G a0 a1 e he a0 ∨
      x = richWitness A G a0 a1 e he a1 := by
    have hx0 := hx
    rw [← richWitness_root A G a0 a1 e he] at hx0
    simpa [Sym2.toFinset_mk_eq] using hx0
  rcases hx' with h0 | h1
  · exact Finset.mem_image.mpr ⟨a0, Finset.mem_univ _, h0.symm⟩
  · exact Finset.mem_image.mpr ⟨a1, Finset.mem_univ _, h1.symm⟩

open scoped Classical in
/-- Every fixed rich witness yields a blocker of exactly `|A|-2` vertices. -/
theorem richBlocker_card {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    (A : SimpleGraph U) (G : SimpleGraph V) (a0 a1 : U)
    (e : Sym2 V) (he : e ∈ richEdges A G a0 a1) :
    (richBlocker A G a0 a1 e).card = Fintype.card U - 2 := by
  classical
  have hinj : Function.Injective (fun x => richWitness A G a0 a1 e he x) :=
    fun _ _ h => (richWitness A G a0 a1 e he).injective h
  have hcard : (Finset.univ.image (fun x => richWitness A G a0 a1 e he x)).card =
      Fintype.card U := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hedge : e ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp
    ((mem_richEdges A G a0 a1 e).mp he).1
  have htwo : e.toFinset.card = 2 :=
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet hedge)
  rw [richBlocker, dif_pos he,
    Finset.card_sdiff_of_subset (rich_root_subset_witness_image A G a0 a1 e he), hcard, htwo]

open scoped Classical in
theorem richBlocker_disjoint {U : Type u} {V : Type v} [Fintype U] [Fintype V]
    (A : SimpleGraph U) (G : SimpleGraph V) (a0 a1 : U)
    (e : Sym2 V) (he : e ∈ richEdges A G a0 a1) :
    Disjoint e.toFinset (richBlocker A G a0 a1 e) := by
  classical
  rw [richBlocker, dif_pos he]
  apply Finset.disjoint_left.mpr
  intro x hx hr
  exact (Finset.mem_sdiff.mp hr).2 hx

open scoped Classical in
/-- Deleting all rich edges makes the graph `A`-free: the distinguished
edge of any surviving copy would itself be rich. -/
theorem poor_graph_free {U : Type u} {V : Type v} [Fintype V]
    (A : SimpleGraph U) (G : SimpleGraph V) (a0 a1 : U) (ha : A.Adj a0 a1) :
    A.Free (G.deleteEdges (richEdges A G a0 a1 : Set (Sym2 V))) := by
  classical
  intro hcopy
  obtain ⟨φ⟩ := hcopy
  let φG : A.Copy G :=
    (SimpleGraph.Copy.ofLE _ G (SimpleGraph.deleteEdges_le _)).comp φ
  have hadj : (G.deleteEdges (richEdges A G a0 a1 : Set (Sym2 V))).Adj (φ a0) (φ a1) :=
    φ.toHom.map_adj ha
  have hnot := (SimpleGraph.deleteEdges_adj.mp hadj).2
  have heG : s(φG a0, φG a1) ∈ G.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr (φG.toHom.map_adj ha)
  have hr : s(φG a0, φG a1) ∈ richEdges A G a0 a1 :=
    (mem_richEdges A G a0 a1 _).mpr ⟨heG, φG, rfl⟩
  apply hnot
  change s(φ a0, φ a1) ∈ richEdges A G a0 a1
  simpa [φG] using hr

open scoped Classical in
/-- In a `T`-free host, sound rooted gluing forces every `B`-copy rooted at
a rich edge to meet that edge's fixed blocker. This quantifies over every
actual orientation of the `B` root. -/
theorem richBlocker_hits_of_gluing
    {U : Type u} {W : Type w} {X : Type z} {V : Type v} [Fintype U] [Fintype V]
    (A : SimpleGraph U) (a0 a1 : U) (B : SimpleGraph W) (b0 b1 : W)
    (T : SimpleGraph X) (G : SimpleGraph V)
    (hglue : RootedGluingOn A a0 a1 B b0 b1 T G) (hfree : T.Free G) :
    ∀ ψ : B.Copy G, s(ψ b0, ψ b1) ∈ richEdges A G a0 a1 →
      ∃ y, ψ y ∈ richBlocker A G a0 a1 s(ψ b0, ψ b1) := by
  classical
  intro ψ he
  by_contra hn
  let e : Sym2 V := s(ψ b0, ψ b1)
  have he' : e ∈ richEdges A G a0 a1 := he
  let φ : A.Copy G := richWitness A G a0 a1 e he'
  have hroot : s(φ a0, φ a1) = s(ψ b0, ψ b1) := by
    exact richWitness_root A G a0 a1 e he'
  have hmeet : ∀ x y, φ x = ψ y → φ x ∈ s(φ a0, φ a1) := by
    intro x y hxy
    by_contra hxnot
    have hxne : φ x ∉ e.toFinset := by
      intro hx
      apply hxnot
      rw [hroot]
      exact Sym2.mem_toFinset.mp hx
    have hxb : φ x ∈ richBlocker A G a0 a1 e := by
      rw [richBlocker, dif_pos he']
      apply Finset.mem_sdiff.mpr
      exact ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, hxne⟩
    apply hn
    refine ⟨y, ?_⟩
    rw [← hxy]
    exact hxb
  exact hfree (hglue φ ψ hroot hmeet)

open scoped Classical in
/-- Generic hostwise rooted-gluing inequality. The only structural gluing
assumption is `RootedGluingOn`; the blockers and the poor graph's freeness
are proved from it (and `T`-freeness), not assumed. -/
theorem extremal_bound_of_rooted_gluing_on
    {U : Type u} {W : Type w} {X : Type z} {V : Type v} [Fintype U] [Fintype V]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X) (G : SimpleGraph V)
    (hglue : RootedGluingOn A a0 a1 B b0 b1 T G) (hfree : T.Free G) :
    G.edgeFinset.card ≤ extremalNumber (Fintype.card V) A +
      2 ^ (Fintype.card U) * extremalNumber (Fintype.card V) B := by
  classical
  have htwo : 2 ≤ Fintype.card U := by
    have hh := Finset.card_le_card
      (Finset.subset_univ ({a0, a1} : Finset U))
    simpa [ha.ne] using hh
  have h := extremal_bound_of_blockers_and_poor_free A B G b0 b1 hb
    (richEdges A G a0 a1) (richBlocker A G a0 a1) (Fintype.card U - 2)
    (fun e he => SimpleGraph.mem_edgeFinset.mp ((mem_richEdges A G a0 a1 e).mp he).1)
    (fun e he => (richBlocker_card A G a0 a1 e he).le)
    (fun e he => richBlocker_disjoint A G a0 a1 e he)
    hnoisolates (richBlocker_hits_of_gluing A a0 a1 B b0 b1 T G hglue hfree)
    (poor_graph_free A G a0 a1 ha)
  simpa [Nat.sub_add_cancel htwo] using h

open scoped Classical in
/-- The global finite soundness hypothesis also implies the bound on any
finite vertex type, regardless of its universe. -/
theorem finite_host_bound_of_sound_gluing
    {U : Type u} {W : Type w} {X : Type z} {V : Type v} [Fintype U] [Fintype V]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X) (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T)
    (G : SimpleGraph V) (hfree : T.Free G) :
    G.edgeFinset.card ≤ extremalNumber (Fintype.card V) A +
      2 ^ (Fintype.card U) * extremalNumber (Fintype.card V) B := by
  classical
  exact extremal_bound_of_rooted_gluing_on A a0 a1 ha B b0 b1 hb hnoisolates T G
    (sound_gluing_all_universes A a0 a1 B b0 b1 T hsound G) hfree

open scoped Classical in
/-- For every `n` and every `T`-free host on `Fin n`, the desired explicit
edge estimate follows from sound finite rooted gluing. -/
theorem fin_host_bound_of_sound_gluing
    {U : Type u} {W : Type w} {X : Type z} [Fintype U]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X)
    (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T)
    (n : ℕ) (G : SimpleGraph (Fin n)) (hfree : T.Free G) :
    G.edgeFinset.card ≤ extremalNumber n A + 2 ^ (Fintype.card U) * extremalNumber n B := by
  classical
  simpa using extremal_bound_of_rooted_gluing_on A a0 a1 ha B b0 b1 hb hnoisolates
    T G (hsound (Fin n) G) hfree

/-- The corresponding extremal-number inequality, with the same explicit
constant. This assumes rooted-gluing soundness and does not assert that an
arbitrary prescribed graph `T` is a valid gluing. -/
theorem extremalNumber_le_of_sound_gluing
    {U : Type u} {W : Type w} {X : Type z} [Fintype U]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X)
    (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T) (n : ℕ) :
    extremalNumber n T ≤ extremalNumber n A + 2 ^ (Fintype.card U) * extremalNumber n B := by
  classical
  have hh := (SimpleGraph.extremalNumber_le_iff (V := Fin n) T
    (extremalNumber n A + 2 ^ (Fintype.card U) * extremalNumber n B)).2
      (by
        intro G _ hfree
        convert fin_host_bound_of_sound_gluing A a0 a1 ha B b0 b1 hb hnoisolates
          T hsound n G hfree using 1
        congr 1
        ext e
        simp only [SimpleGraph.mem_edgeFinset])
  simpa using hh

namespace Regression

/-! A concrete nontrivial gluing checks both root orientations and the
resulting numerical application of the generic theorem. -/

def K3 : SimpleGraph (Fin 3) := ⊤
def Diamond : SimpleGraph (Fin 4) :=
  (⊤ : SimpleGraph (Fin 4)).deleteEdges {s((2 : Fin 4), 3)}

theorem K3_root : K3.Adj 0 1 := by norm_num [K3]

theorem K3_edge (i j : Fin 3) (h : i ≠ j) : K3.Adj i j := h

theorem K3_noisolates : ∀ x, ∃ y, K3.Adj x y := by
  intro x
  fin_cases x
  · exact ⟨1, by norm_num [K3]⟩
  · exact ⟨0, by norm_num [K3]⟩
  · exact ⟨0, by norm_num [K3]⟩

/-- Two triangles sharing only an edge contain a diamond, whatever the
orientation of their roots. This checks that sound gluing is nonvacuous. -/
theorem diamond_sound : SoundFiniteRootedGluing K3 0 1 K3 0 1 Diamond := by
  classical
  intro V _ G φ ψ hroot hmeet
  have hψ20 : ψ 2 ≠ ψ 0 := fun h => (by decide : (2 : Fin 3) ≠ 0) (ψ.injective h)
  have hψ21 : ψ 2 ≠ ψ 1 := fun h => (by decide : (2 : Fin 3) ≠ 1) (ψ.injective h)
  have hψ2not : ψ 2 ∉ s(ψ 0, ψ 1) := by
    simpa only [Sym2.mem_iff, not_or] using And.intro hψ20 hψ21
  have hdisj (i : Fin 3) : φ i ≠ ψ 2 := by
    intro heq
    have hi := hmeet i 2 heq
    rw [hroot, heq] at hi
    exact hψ2not hi
  have h01 : φ 0 ≠ φ 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (φ.injective h)
  have h02 : φ 0 ≠ φ 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (φ.injective h)
  have h12 : φ 1 ≠ φ 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (φ.injective h)
  have h03 : φ 0 ≠ ψ 2 := hdisj 0
  have h13 : φ 1 ≠ ψ 2 := hdisj 1
  have h23 : φ 2 ≠ ψ 2 := hdisj 2
  have a01 : G.Adj (φ 0) (φ 1) := φ.toHom.map_adj (K3_edge 0 1 (by decide))
  have a02 : G.Adj (φ 0) (φ 2) := φ.toHom.map_adj (K3_edge 0 2 (by decide))
  have a12 : G.Adj (φ 1) (φ 2) := φ.toHom.map_adj (K3_edge 1 2 (by decide))
  have a03 : G.Adj (φ 0) (ψ 2) := by
    rcases Sym2.eq_iff.mp hroot with ⟨he, _⟩ | ⟨he, _⟩
    · rw [he]; exact ψ.toHom.map_adj (K3_edge 0 2 (by decide))
    · rw [he]; exact ψ.toHom.map_adj (K3_edge 1 2 (by decide))
  have a13 : G.Adj (φ 1) (ψ 2) := by
    rcases Sym2.eq_iff.mp hroot with ⟨_, he⟩ | ⟨_, he⟩
    · rw [he]; exact ψ.toHom.map_adj (K3_edge 1 2 (by decide))
    · rw [he]; exact ψ.toHom.map_adj (K3_edge 0 2 (by decide))
  let f : Fin 4 → V := ![φ 0, φ 1, φ 2, ψ 2]
  have hf : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [f, h01, h02, h12, h03, h13, h23,
      Ne.symm h01, Ne.symm h02, Ne.symm h12, Ne.symm h03, Ne.symm h13, Ne.symm h23] at he <;> rfl
  have fadj : ∀ i j, Diamond.Adj i j → G.Adj (f i) (f j) := by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      norm_num [Diamond, SimpleGraph.deleteEdges_adj, Sym2.eq_iff] at he
    all_goals simp [f]
    all_goals first
      | assumption
      | (apply SimpleGraph.Adj.symm; assumption)
      | exact (he.1 rfl rfl).elim
      | exact (he.2 rfl rfl).elim
  let hom : Diamond →g G := ⟨f, fun {i j} => fadj i j⟩
  exact ⟨hom.toCopy hf⟩

open scoped Classical in
theorem diamond_extremal_bound (n : ℕ) :
    extremalNumber n Diamond ≤ 9 * extremalNumber n K3 := by
  have h := extremalNumber_le_of_sound_gluing K3 0 1 K3_root K3 0 1 K3_root
    K3_noisolates Diamond diamond_sound n
  norm_num at h
  omega

end Regression

#print axioms sound_gluing_all_universes
#print axioms extremal_bound_of_blockers_and_poor_free
#print axioms richBlocker_card
#print axioms richBlocker_disjoint
#print axioms poor_graph_free
#print axioms richBlocker_hits_of_gluing
#print axioms extremal_bound_of_rooted_gluing_on
#print axioms finite_host_bound_of_sound_gluing
#print axioms fin_host_bound_of_sound_gluing
#print axioms extremalNumber_le_of_sound_gluing
#print axioms Regression.diamond_sound
#print axioms Regression.diamond_extremal_bound

end EdgeRootGluing713
