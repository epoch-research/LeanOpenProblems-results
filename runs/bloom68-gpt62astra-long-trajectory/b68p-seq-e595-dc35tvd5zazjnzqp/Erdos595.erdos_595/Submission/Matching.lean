import Submission.Context

/-!
# Matching packets to tags

The left summand of `Tag P` supplies tests for a maximal matching. The right
summand reserves a distinct fallback tag for every packet at every level.
-/

namespace Erdos595.Construction

open Function Set

universe u v

/-- A single tag type for all levels. Even if there are no packets, `Sum.inl ∅`
is a tag. -/
abbrev Tag {I : Type v} (P : I → Type u) := Set (Sigma P) ⊕ Sigma P

/-- Match packets using only admissible tests. All unmatched packets fail a
single unused test, though the witness of failure can depend on the packet. -/
private theorem common_assignment {Q R A : Type*} [Nonempty R]
    (room : ∀ f : Q → R, ¬Surjective f) (bad : A → R → Q → Prop) :
    ∃ (key : Q → R ⊕ Q) (U : Set Q) (spare : R), Injective key ∧
      (∀ t ∈ U, ∃ a, bad a spare t) ∧
      (∀ t ∉ U, ∃ r, key t = Sum.inl r ∧ ∀ a, ¬bad a r t) := by
  classical
  let OK (e : Q × R) := ∀ a, ¬bad a e.2 e.1
  let Compat (e f : Q × R) := (e.1 = f.1 → e.2 = f.2) ∧ (e.2 = f.2 → e.1 = f.1)
  let Match (m : Set (Q × R)) := (∀ e ∈ m, OK e) ∧ ∀ e ∈ m, ∀ f ∈ m, Compat e f
  obtain ⟨m, hm⟩ := zorn_subset {m | Match m} (by
    intro C hC hchain
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun _ h => subset_sUnion_of_mem h⟩
    · rintro e ⟨n, hn, he⟩
      exact (hC hn).1 e he
    · rintro e ⟨n, hn, he⟩ f ⟨o, ho, hf⟩
      rcases hchain.total hn ho with h | h
      · exact (hC ho).2 e (h he) f hf
      · exact (hC hn).2 e he f (h hf))
  have hmat : Match m := hm.prop
  let D (t : Q) := ∃ r : R, (t, r) ∈ m
  let val (t : Q) : R := if h : D t then h.choose else Classical.choice ‹Nonempty R›
  have mem (t : Q) (h : D t) : (t, val t) ∈ m := by
    simpa only [val, dif_pos h] using h.choose_spec
  have idval (t r) (h : (t, r) ∈ m) : r = val t :=
    (hmat.2 _ h _ (mem t ⟨r, h⟩)).1 rfl
  have miss : ∃ r, ∀ t, val t ≠ r := by
    by_contra! no
    exact room val no
  obtain ⟨s, hs⟩ := miss
  have unused (t) : (t, s) ∉ m := fun h => hs t (idval _ _ h).symm
  -- An unmatched packet would extend the matching if it passed the spare test.
  have fail (t : Q) (ht : ¬D t) : ∃ a, bad a s t := by
    by_contra! ok
    let e : Q × R := (t, s)
    have newOk : OK e := ok
    have comp (f : Q × R) (hf : f ∈ m) : Compat e f := by
      refine ⟨fun eq => False.elim (ht ⟨f.2, ?_⟩), fun eq => False.elim (unused f.1 ?_)⟩
      · change t = f.1 at eq
        simpa [eq] using hf
      · change s = f.2 at eq
        simpa [eq] using hf
    have next : Match (insert e m) := by
      refine ⟨?_, ?_⟩
      · intro f hf
        rcases Set.mem_insert_iff.mp hf with rfl | hf
        · exact newOk
        · exact hmat.1 _ hf
      · intro f hf g hg
        rcases Set.mem_insert_iff.mp hf with rfl | hf <;> rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact ⟨fun _ => rfl, fun _ => rfl⟩
        · exact comp _ hg
        · exact ⟨fun h => ((comp f hf).1 h.symm).symm, fun h => ((comp f hf).2 h.symm).symm⟩
        · exact hmat.2 _ hf _ hg
    exact unused t (hm.2 next (Set.subset_insert _ _) (Set.mem_insert _ _))
  let key (t : Q) : R ⊕ Q := if D t then Sum.inl (val t) else Sum.inr t
  refine ⟨key, {t | ¬D t}, s, ?_, fun t ht => fail t ht, ?_⟩
  · intro t v eq
    by_cases ht : D t <;> by_cases hv : D v <;> simp [key, ht, hv] at eq
    · exact (hmat.2 _ (mem t ht) _ (mem v hv)).2 eq
    · exact eq
  · intro t ht
    have d : D t := Classical.byContradiction ht
    exact ⟨val t, if_pos d, hmat.1 _ (mem t d)⟩

/-- Give each packet at level `j` its own key. Badness at any assigned key is
certified at the same spare tag for all packets. -/
theorem key_match {I : Type v} (P : I → Type u) (j : I) (bad : Tag P → P j → Prop) :
    ∃ (key : P j → Tag P) (spare : Tag P), Injective key ∧
      ∀ t, bad (key t) t → bad spare t := by
  classical
  have hj : Injective (Sigma.mk j : P j → Sigma P) := sigma_mk_injective
  -- A surjection onto these tests would restrict to one onto the fiber's powerset.
  have room (f : P j → Set (Sigma P)) : ¬Surjective f := fun hf =>
    cantor_surjective (preimage (Sigma.mk j) ∘ f) (hj.preimage_surjective.comp hf)
  obtain ⟨k, U, s, hk, hU, hgood⟩ :=
    common_assignment room (fun (_ : Unit) r t => bad (Sum.inl r) t)
  let embed : Set (Sigma P) ⊕ P j → Tag P := Sum.map id (Sigma.mk j)
  have he : Injective embed := Sum.map_injective.mpr ⟨injective_id, hj⟩
  refine ⟨embed ∘ k, Sum.inl s, he.comp hk, ?_⟩
  intro t ht
  by_cases h : t ∈ U
  · exact (hU t h).elim fun _ hs => hs
  · obtain ⟨r, hr, hok⟩ := hgood t h
    change bad (embed (k t)) t at ht
    rw [hr] at ht
    exact (hok () ht).elim

/-- Color an edge by its least covering index, and a nonedge by zero. A
monochromatic triangle would then be a triangle in one member of the cover. -/
theorem cover_safe {V : Type u} {g : SimpleGraph V} (H : ℕ → SimpleGraph V)
    (free : ∀ n, (H n).CliqueFree 3) (cov : g = ⨆ n, H n) :
    ∃ c : V → V → ℕ, ∀ a b d, g.Adj a b → g.Adj a d → g.Adj b d →
      c a b = c a d → c a b = c b d → False := by
  classical
  let c (a b : V) := if h : ∃ n, (H n).Adj a b then Nat.find h else 0
  have picked {a b : V} (h : g.Adj a b) : (H (c a b)).Adj a b := by
    rw [cov, SimpleGraph.iSup_adj] at h
    simpa only [c, dif_pos h] using Nat.find_spec h
  refine ⟨c, ?_⟩
  intro a b d hab had hbd ead ebd
  exact free (c a b) {a, b, d} (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨picked hab, ead.symm ▸ picked had, ebd.symm ▸ picked hbd⟩)

end Erdos595.Construction
