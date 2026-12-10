import Submission.E713.PortMatchAPI

/-! # Strong oriented probes and their common taboo transversal

The counting arguments only use the local matching specification. Maximality is not
required; `probeMatching` instantiates the interface with the chosen maximal matchings.
-/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V]

/-- Any family of vertex-disjoint oriented strong pairs on the common neighborhoods
of distinct ordered primaries. Disjointness is on actual labels, including collisions
between the two coordinate positions. -/
structure MatchingFamily (G : SimpleGraph V) where
  M : V → V → Finset (V × V)
  spec : ∀ {y z a b}, (a,b) ∈ M y z → y ≠ z ∧ a ≠ b ∧ G.Adj y a ∧ G.Adj z a ∧
    G.Adj y b ∧ G.Adj z b ∧ Strong G a b
  unique : ∀ {y z} {p q : V × V}, p ∈ M y z → q ∈ M y z →
    (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q

/-- The family used for the unmatched-square count. -/
def probeMatching (G : SimpleGraph V) : MatchingFamily G :=
  ⟨matchF G, fun h => matchF_spec h, fun hp hq he => matchF_unique hp hq he⟩

variable {G : SimpleGraph V}

def MatchingFamily.mass (P : MatchingFamily G) : ℕ :=
  ∑ p ∈ (univ : Finset V).offDiag, (P.M p.1 p.2).card

/-- A probe with endpoints `x,y` and interior triple `z,a,b`. -/
structure Probe (P : MatchingFamily G) (x y z a b : V) : Prop where
  mem : (a,b) ∈ P.M y z
  xz : G.Adj x z
  xy : x ≠ y
  xa : x ≠ a
  xb : x ≠ b

omit [Fintype V] in
/-- Keep `m` mutually disjoint members of a path packing, disjoint from `S`.
Charging the two interior positions separately suffices for the stated constants. -/
theorem pathPack_avoid {k m : ℕ} {b c : V} (hp : PathPack G k b c)
    (S : Finset V) (hs : 2*S.card + m ≤ k) :
    ∃ f g : Fin m → V, Function.Injective (Sum.elim f g) ∧
      ∀ i, f i ∉ S ∧ g i ∉ S ∧ G.Adj b (f i) ∧ G.Adj (f i) (g i) ∧ G.Adj (g i) c := by
  classical
  obtain ⟨f,g,hfg,hp'⟩ := hp
  obtain ⟨hf,hg,hne⟩ := Sum.elim_injective.mp hfg
  let F := univ.filter (fun i => f i ∈ S)
  let H := univ.filter (fun i => g i ∈ S)
  let I := (univ : Finset (Fin k)) \ (F ∪ H)
  have hF : F.card ≤ S.card := card_le_card_of_injOn f (fun _ hi => (mem_filter.mp hi).2) hf.injOn
  have hH : H.card ≤ S.card := card_le_card_of_injOn g (fun _ hi => (mem_filter.mp hi).2) hg.injOn
  have hU := card_union_le F H
  have hI : k ≤ I.card + (F ∪ H).card := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_le_card_sdiff_add_card (s := (univ : Finset (Fin k))) (t := F ∪ H))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := I)
    (by simp only [Fintype.card_fin, Fintype.card_coe]; omega)
  let t := fun i => (e i).val
  have ht : Function.Injective t := Subtype.val_injective.comp e.injective
  refine ⟨fun i => f (t i), fun i => g (t i),
    Sum.elim_injective.mpr ⟨hf.comp ht, hg.comp ht, fun i j => hne (t i) (t j)⟩, ?_⟩
  intro i
  have hi := (mem_sdiff.mp (e i).property).2
  have ha : f (t i) ∉ S ∧ g (t i) ∉ S := by simpa [F,H,t] using hi
  exact ⟨ha.1,ha.2,(hp' (t i)).2.2.2.2⟩

/-- Robustness is measured by whole flags: a single strong probe extends to one
whenever its three distinguished interior labels miss the prescribed taboo. -/
theorem Probe.whole {P : MatchingFamily G} {x y z a b : V} (p : Probe P x y z a b)
    {W : Finset V} (hW : W.card ≤ taboo) (hz : z ∉ W) (ha : a ∉ W) (hb : b ∉ W) :
    Nonempty (Whole (G := G) x y W) := by
  classical
  obtain ⟨hyz,hab,hya,hza,hyb,hzb,hst⟩ := P.spec p.mem
  let A := [x,y,z,a,b]
  let Q := W ∪ A.toFinset
  have hQ : Q.card ≤ taboo+5 := (card_union_le ..).trans (Nat.add_le_add hW
    (by simpa only [A, List.length_cons, List.length_nil] using List.toFinset_card_le A))
  obtain ⟨c,hc,hcQ⟩ := exists_mem_notMem_of_card_lt_card (s := Q) (t := Eligible G bigK a b)
    (lt_of_le_of_lt hQ ((by decide : taboo+5 < bigK).trans_le hst))
  obtain ⟨_,hac,hpack⟩ := (mem_filter.mp hc).2
  obtain ⟨hcx,hcy,hcz,hca,hcb,hcW⟩ : c ≠ x ∧ c ≠ y ∧ c ≠ z ∧ c ≠ a ∧ c ≠ b ∧ c ∉ W := by
    simpa [Q,A] using hcQ
  let U := insert c Q
  have hU : U.card ≤ taboo+6 := (card_insert_le ..).trans (Nat.succ_le_succ hQ)
  obtain ⟨f,g,hinj,hpath⟩ := pathPack_avoid (m := 6) hpack U
    (by dsimp only [taboo,bigK] at hU ⊢; omega)
  obtain ⟨hf,hg,hsep⟩ := Sum.elim_injective.mp hinj
  let tail := List.ofFn f ++ List.ofFn g
  have htail : tail.Nodup := List.nodup_append'.mpr ⟨List.nodup_ofFn.mpr hf,
    List.nodup_ofFn.mpr hg, by
      intro v h1 h2
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h1
      obtain ⟨j,he⟩ := List.mem_ofFn.mp h2
      exact hsep i j he.symm⟩
  have htail' {v : V} (hv : v ∈ tail) : v ∉ U := by
    rcases List.mem_append.mp hv with h | h <;> obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    · exact (hpath i).1
    · exact (hpath i).2.1
  have hhead : [z,a,b,c].Nodup := by
    simp [hza.ne,hzb.ne,hcz.symm,hab,hca.symm,hcb.symm]
  have hheadU {v : V} (hv : v ∈ [z,a,b,c]) : v ∈ U := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [U,Q,A]
  have hn : ([z,a,b,c] ++ tail).Nodup := List.nodup_append'.mpr
    ⟨hhead,htail,fun _ h1 h2 => htail' h2 (hheadU h1)⟩
  refine ⟨⟨z,a,b,c,f,g,by simpa only [List.append_assoc] using hn, ?_,
    p.xz,hza,hzb,hya,hyb,hac,fun i => (hpath i).2.2⟩⟩
  intro v hv
  rw [List.append_assoc] at hv
  rcases List.mem_append.mp hv with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨hz,p.xz.ne.symm,hyz.symm⟩
    · exact ⟨ha,p.xa.symm,hya.ne.symm⟩
    · exact ⟨hb,p.xb.symm,hyb.ne.symm⟩
    · exact ⟨hcW,hcx,hcy⟩
  · have hu := htail' h
    exact ⟨fun hw => hu (by simp [U,Q,hw]), fun he => hu (by simp [U,Q,A,he]),
      fun he => hu (by simp [U,Q,A,he])⟩

/-- One taboo works simultaneously for *all* probes with the same nonarc endpoints,
including the vacuous diagonal case. -/
theorem not_arc_probe_transversal (P : MatchingFamily G) {x y : V} (h : ¬Arc G x y) :
    ∃ W : Finset V, W.card ≤ taboo ∧ ∀ z a b, Probe P x y z a b → z ∈ W ∨ a ∈ W ∨ b ∈ W := by
  classical
  by_cases he : x = y
  · exact ⟨∅,by simp,fun _ _ _ hp => (hp.xy he).elim⟩
  have hh : ¬∀ W : Finset V, W.card ≤ taboo → Nonempty (Whole (G := G) x y W) :=
    fun H => h ⟨he,H⟩
  push Not at hh
  obtain ⟨W,hW,hw⟩ := hh
  refine ⟨W,hW,?_⟩
  intro z a b hp
  by_contra! ha
  exact hw.false (hp.whole hW ha.1 ha.2.1 ha.2.2).some

end E713.Port
