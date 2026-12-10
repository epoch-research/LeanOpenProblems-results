import Submission.FiniteBipartite
import Submission.ShortPaths

/-!
# A uniform finite certificate for a bounded-radius binary cut

The certificate retains the terminals and a bounded family of short walks for
each terminal switch assignment. The finite-blocker argument is the audited
hypergraph lemma, reproduced here in its own namespace. No sharp bound is needed.
-/

namespace E74

open SimpleGraph

namespace CutCertificate

/-- Number of internal nodes in a full M-branching tree of depth q. -/
def nodes (M : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => 1 + M * nodes M q

/-- A bounded-size family with no small transversal has a bounded finite
subfamily with no small transversal. -/
theorem finite_blocker {E : Type*} (M q : ℕ)
    (path : Finset E → Prop)
    (bound : ∀ P, path P → P.card ≤ M)
    (robust : ∀ F : Finset E, F.card < q →
      ∃ P : Finset E, path P ∧ Disjoint P F) :
    ∃ L : Finset (Finset E),
      (∀ P ∈ L, path P) ∧ L.card ≤ nodes M q ∧
      ∀ F : Finset E, F.card < q →
        ∃ P ∈ L, Disjoint P F := by
  classical
  induction q generalizing path with
  | zero =>
    refine ⟨∅, ?_, ?_, ?_⟩
    · simp
    · simp [nodes]
    · intro F hF
      omega
  | succ q ih =>
    obtain ⟨P, hP, _⟩ := robust ∅ (by simp)
    have he : ∀ e : E, ∃ L : Finset (Finset E),
        (∀ Q ∈ L, path Q ∧ e ∉ Q) ∧ L.card ≤ nodes M q ∧
        ∀ F : Finset E, F.card < q →
          ∃ Q ∈ L, Disjoint Q F := by
      intro e
      apply ih (fun Q => path Q ∧ e ∉ Q)
      · intro Q hQ
        exact bound Q hQ.1
      · intro F hF
        have hc : (insert e F).card < q+1 := by
          have := Finset.card_insert_le e F
          omega
        obtain ⟨Q, hQ, hd⟩ := robust (insert e F) hc
        refine ⟨Q, ⟨hQ, ?_⟩, ?_⟩
        · intro heQ
          exact Finset.disjoint_left.mp hd heQ (Finset.mem_insert_self e F)
        · exact Finset.disjoint_of_subset_right (Finset.subset_insert e F) hd
    choose L hL using he
    refine ⟨insert P (P.biUnion L), ?_, ?_, ?_⟩
    · intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact hP
      · obtain ⟨e, heP, heQ⟩ := Finset.mem_biUnion.mp hQ
        exact (hL e).1 Q heQ |>.1
    · calc
        (insert P (P.biUnion L)).card ≤ (P.biUnion L).card + 1 :=
          Finset.card_insert_le _ _
        _ ≤ (∑ e ∈ P, (L e).card) + 1 := by
          exact Nat.add_le_add_right (Finset.card_biUnion_le) 1
        _ ≤ (∑ _e ∈ P, nodes M q) + 1 := by
          exact Nat.add_le_add_right (Finset.sum_le_sum fun e _ => (hL e).2.1) 1
        _ = P.card * nodes M q + 1 := by simp
        _ ≤ M * nodes M q + 1 := by
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (bound P hP)) 1
        _ = nodes M (q+1) := by simp [nodes, Nat.add_comm]
    · intro F hF
      by_cases hd : Disjoint P F
      · exact ⟨P, Finset.mem_insert_self _ _, hd⟩
      · obtain ⟨e, heP, heF⟩ := Finset.not_disjoint_iff.mp hd
        have hc : (F.erase e).card < q := by
          have := Finset.card_erase_add_one heF
          omega
        obtain ⟨Q, heQ, hdQ⟩ := (hL e).2.2 (F.erase e) hc
        refine ⟨Q, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, heP, heQ⟩), ?_⟩
        apply Finset.disjoint_left.mpr
        intro x hxQ hxF
        by_cases hxe : x = e
        · subst x
          exact (hL e).1 Q heQ |>.2 hxQ
        · exact Finset.disjoint_left.mp hdQ hxQ (Finset.mem_erase.mpr ⟨hxe, hxF⟩)

/-- Every set meeting all members of a robust finite family has at least q
members. In the application, the set is the monochromatic good-edge set. -/
theorem hitting_lower_bound {E : Type*} (q : ℕ)
    (L : Finset (Finset E))
    (robust : ∀ F : Finset E, F.card < q →
      ∃ P ∈ L, Disjoint P F)
    (B : Finset E)
    (hits : ∀ P ∈ L, ∃ e ∈ P, e ∈ B) : q ≤ B.card := by
  by_contra h
  obtain ⟨P, hP, hd⟩ := robust B (by omega)
  obtain ⟨e, heP, heB⟩ := hits P hP
  exact Finset.disjoint_left.mp hd heP heB


/-- The blocker-tree bound is monotone in its depth. -/
theorem nodes_monotone (M : ℕ) : Monotone (nodes M) := by
  apply monotone_nat_of_le_succ
  intro q
  induction q with
  | zero => simp [nodes]
  | succ q ih =>
    exact Nat.add_le_add_left (Nat.mul_le_mul_left M ih) 1

/-- Equality after binary switching. -/
theorem bit_add_eq_iff (a b x y : Fin 2) :
    a + x = b + y ↔ (a = b ↔ x = y) := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> decide

/-- Extend a terminal assignment by zero away from the terminals. -/
noncomputable def extend {V : Type*} (S : Finset V) (a : S → Fin 2) (v : V) : Fin 2 := by
  classical
  exact if h : v ∈ S then a ⟨v, h⟩ else 0

@[simp] theorem extend_terminal {V : Type*} (S : Finset V) (a : S → Fin 2) (v : S) :
    extend S a v = a v := by
  classical
  simp [extend]

/-- If connected terminals never have opposite labels, their labels extend
constantly over all components. Components without terminals receive label zero. -/
theorem component_extension {V : Type*} (B : SimpleGraph V)
    (S : Finset V) (a : S → Fin 2)
    (h : ∀ u v : S, B.Reachable u v → a u = a v) :
    ∃ f : V → Fin 2, (∀ s : S, f s = a s) ∧
      ∀ v w, B.Adj v w → f v = f w := by
  classical
  let marked (v : V) : Prop := ∃ s : S, a s = 1 ∧ B.Reachable s v
  let f (v : V) : Fin 2 := if marked v then 1 else 0
  refine ⟨f, ?_, ?_⟩
  · intro s
    by_cases hs : a s = 1
    · have hm : marked s := ⟨s, hs, .rfl⟩
      simp [f, hm, hs]
    · have hm : ¬marked s := by
        rintro ⟨u, hu, hur⟩
        exact hs ((h u s hur).symm.trans hu)
      have hz : a s = 0 := by
        have ht := (a s).isLt
        apply Fin.ext
        have hn : (a s).val ≠ 1 := by
          intro hn
          apply hs
          exact Fin.ext hn
        omega
      simp [f, hm, hz]
  · intro v w hvw
    have hm : marked v ↔ marked w := by
      constructor
      · rintro ⟨s, hs, hr⟩
        exact ⟨s, hs, hr.trans hvw.reachable⟩
      · rintro ⟨s, hs, hr⟩
        exact ⟨s, hs, hr.trans hvw.symm.reachable⟩
    simp only [f, hm]

/-- A walk whose endpoints have different labels has an edge with different labels. -/
theorem walk_edge_ne {V C : Type*} {A : SimpleGraph V} (f : V → C)
    {u v : V} (p : A.Walk u v) (h : f u ≠ f v) :
    ∃ x y, s(x, y) ∈ p.edges ∧ f x ≠ f y := by
  induction p with
  | nil => exact (h rfl).elim
  | @cons u w v huw p ih =>
    by_cases huw' : f u = f w
    · obtain ⟨x, y, hxy, hne⟩ := ih (fun hwv => h (huw'.trans hwv))
      exact ⟨x, y, by simp [hxy], hne⟩
    · exact ⟨u, w, by simp, huw'⟩


section Finite

variable {V : Type*} [Fintype V]

/-- The edges proper in the supplied binary cut. -/
noncomputable def goodGraph (P : SimpleGraph V) (c : V → Fin 2) : SimpleGraph V :=
  P.deleteEdges (badEdges P c : Set (Sym2 V))

@[simp] theorem goodGraph_adj (P : SimpleGraph V) (c : V → Fin 2) (v w : V) :
    (goodGraph P c).Adj v w ↔ P.Adj v w ∧ c v ≠ c w := by
  classical
  simp only [goodGraph, deleteEdges_adj, Finset.mem_coe, mem_badEdges]
  tauto

/-- Original bad edges whose endpoints receive the same terminal switch. -/
noncomputable def baseBad (P : SimpleGraph V) (c : V → Fin 2)
    (S : Finset V) (a : S → Fin 2) : Finset (Sym2 V) :=
  badEdges (badGraph P c) (extend S a)

@[simp] theorem mem_baseBad (P : SimpleGraph V) (c : V → Fin 2)
    (S : Finset V) (a : S → Fin 2) (v w : V) :
    s(v, w) ∈ baseBad P c S a ↔
      P.Adj v w ∧ c v = c w ∧ extend S a v = extend S a w := by
  simp [baseBad, and_assoc]

/-- Fewer than `beta P - |baseBad|` deletions cannot separate all pairs of
oppositely switched terminals in the good-edge graph. -/
theorem opposite_reachable (P : SimpleGraph V) (c : V → Fin 2) (S : Finset V)
    (hends : ∀ v w, P.Adj v w → c v = c w → v ∈ S ∧ w ∈ S)
    (a : S → Fin 2) (F : Finset (Sym2 V))
    (hF : F.card < beta P - (baseBad P c S a).card) :
    ∃ u v : S, a u ≠ a v ∧
      ((goodGraph P c).deleteEdges (F : Set (Sym2 V))).Reachable u v := by
  classical
  by_contra hn
  have hcompat : ∀ u v : S,
      ((goodGraph P c).deleteEdges (F : Set (Sym2 V))).Reachable u v → a u = a v := by
    intro u v hr
    by_contra hne
    exact hn ⟨u, v, hne, hr⟩
  obtain ⟨f, hf, hconst⟩ := component_extension
    ((goodGraph P c).deleteEdges (F : Set (Sym2 V))) S a hcompat
  have hsub : badEdges P (fun v => c v + f v) ⊆ baseBad P c S a ∪ F := by
    intro e
    induction e using Sym2.ind with | _ v w =>
      intro he
      obtain ⟨hvw, heq⟩ := (mem_badEdges P (fun v => c v + f v) v w).mp he
      by_cases hc : c v = c w
      · obtain ⟨hv, hw⟩ := hends v w hvw hc
        refine Finset.mem_union_left _ ((mem_baseBad P c S a v w).mpr ⟨hvw, hc, ?_⟩)
        have hfeq : f v = f w := ((bit_add_eq_iff _ _ _ _).mp heq).mp hc
        have hfv : f v = extend S a v :=
          (hf ⟨v, hv⟩).trans (extend_terminal S a ⟨v, hv⟩).symm
        have hfw : f w = extend S a w :=
          (hf ⟨w, hw⟩).trans (extend_terminal S a ⟨w, hw⟩).symm
        exact hfv.symm.trans (hfeq.trans hfw)
      · apply Finset.mem_union_right
        by_contra hnot
        have hab : ((goodGraph P c).deleteEdges (F : Set (Sym2 V))).Adj v w :=
          deleteEdges_adj.mpr ⟨(goodGraph_adj P c v w).mpr ⟨hvw, hc⟩, hnot⟩
        exact hc (((bit_add_eq_iff _ _ _ _).mp heq).mpr (hconst v w hab))
  have hb : beta P ≤ (baseBad P c S a).card + F.card :=
    (beta_le P (fun v => c v + f v)).trans
      ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  omega

/-- The edge set of a short good-edge walk between oppositely labeled terminals.
Walks need not be simple: their edge sets are still bounded by their lengths. -/
def IsWitness (P : SimpleGraph V) (c : V → Fin 2) (S : Finset V)
    (a : S → Fin 2) (M : Nat) (E : Finset (Sym2 V)) : Prop := by
  classical
  exact ∃ u v : S, a u ≠ a v ∧ ∃ p : (goodGraph P c).Walk u v,
    p.length ≤ M ∧ p.edges.toFinset = E

theorem witness_card (P : SimpleGraph V) (c : V → Fin 2) (S : Finset V)
    (a : S → Fin 2) (M : Nat) (E : Finset (Sym2 V))
    (hE : IsWitness P c S a M E) : E.card ≤ M := by
  classical
  obtain ⟨u, v, _, p, hp, rfl⟩ := hE
  exact (List.toFinset_card_le p.edges).trans (p.length_edges.symm ▸ hp)

/-- A bounded robust family for one terminal switch assignment. -/
theorem witness_family (P : SimpleGraph V) (c : V → Fin 2) (S : Finset V) (r : Nat)
    (hends : ∀ v w, P.Adj v w → c v = c w → v ∈ S ∧ w ∈ S)
    (hradius : ∀ v, (∃ s ∈ S, (goodGraph P c).Reachable s v) →
      ∃ s ∈ S, ∃ p : (goodGraph P c).Walk s v, p.length ≤ r)
    (a : S → Fin 2) :
    ∃ L : Finset (Finset (Sym2 V)),
      (∀ E ∈ L, IsWitness P c S a (pathBound S.card r (beta P)) E) ∧
      L.card ≤ nodes (pathBound S.card r (beta P)) (beta P) ∧
      ∀ F : Finset (Sym2 V), F.card < beta P - (baseBad P c S a).card →
        ∃ E ∈ L, Disjoint E F := by
  classical
  let M := pathBound S.card r (beta P)
  have robust : ∀ F : Finset (Sym2 V), F.card < beta P - (baseBad P c S a).card →
      ∃ E : Finset (Sym2 V), IsWitness P c S a M E ∧ Disjoint E F := by
    intro F hF
    obtain ⟨u, v, hne, hr⟩ := opposite_reachable P c S hends a F hF
    obtain ⟨p, hp⟩ := short_walk_after_delete (goodGraph P c) S r hradius F
      u.property v.property hr
    let p' := p.mapLe ((goodGraph P c).deleteEdges_le (F : Set (Sym2 V)))
    have hp' : p'.length ≤ M := by
      calc
        p'.length = p.length := p.length_mapLe _
        _ ≤ pathBound S.card r F.card := hp
        _ ≤ M := pathBound_mono (by omega : F.card ≤ beta P)
    have hd : Disjoint p'.edges.toFinset F := by
      apply Finset.disjoint_left.mpr
      intro e he hf
      induction e using Sym2.ind with | _ x y =>
        have hem : s(x, y) ∈ p.edges := by
          have he' := List.mem_toFinset.mp he
          simpa only [p', Walk.edges_mapLe_eq_edges] using he'
        exact (deleteEdges_adj.mp (p.adj_of_mem_edges hem)).2 hf
    exact ⟨p'.edges.toFinset, ⟨u, v, hne, p', hp', rfl⟩, hd⟩
  obtain ⟨L, hL, hcard, hrobust⟩ := finite_blocker M
    (beta P - (baseBad P c S a).card) (IsWitness P c S a M)
    (witness_card P c S a M) robust
  exact ⟨L, hL, hcard.trans (nodes_monotone M (Nat.sub_le _ _)), hrobust⟩

/-- The original bad edges counted for a coloring's terminal switches are
retained and are still bad in that coloring. -/
theorem baseBad_subset (P : SimpleGraph V) (c : V → Fin 2) (S T : Finset V)
    (hends : ∀ v w, P.Adj v w → c v = c w → v ∈ S ∧ w ∈ S)
    (hST : S ⊆ T) (d : V → Fin 2) :
    ∀ e ∈ baseBad P c S (fun s => c s + d s),
      e ∈ badEdges (onSet P (T : Set V)) d ∧ e ∈ badEdges P c := by
  classical
  intro e
  induction e using Sym2.ind with | _ v w =>
    intro he
    obtain ⟨hvw, hc, hext⟩ := (mem_baseBad P c S _ v w).mp he
    obtain ⟨hv, hw⟩ := hends v w hvw hc
    have hextv : extend S (fun s => c s + d s) v = c v + d v :=
      extend_terminal S _ ⟨v, hv⟩
    have hextw : extend S (fun s => c s + d s) w = c w + d w :=
      extend_terminal S _ ⟨w, hw⟩
    have hswitch : c v + d v = c w + d w := hextv.symm.trans (hext.trans hextw)
    have hd : d v = d w := ((bit_add_eq_iff _ _ _ _).mp hswitch).mp hc
    exact
      ⟨(mem_badEdges _ _ _ _).mpr ⟨⟨hvw, hST hv, hST hw⟩, hd⟩,
        (mem_badEdges _ _ _ _).mpr ⟨hvw, hc⟩⟩

/-- Every retained opposite-terminal witness meets the coloring's bad good edges. -/
theorem witness_hit (P : SimpleGraph V) (c d : V → Fin 2) (S T : Finset V)
    (M : Nat) (E : Finset (Sym2 V))
    (hE : IsWitness P c S (fun s => c s + d s) M E)
    (hretain : endpoints E ⊆ T) :
    ∃ e ∈ E, e ∈ badEdges (onSet P (T : Set V)) d ∧ e ∉ badEdges P c := by
  classical
  obtain ⟨u, v, hne, p, _, hpE⟩ := hE
  obtain ⟨x, y, hxy, hswitch⟩ := walk_edge_ne (fun v => c v + d v) p hne
  have heE : s(x, y) ∈ E := by
    rw [← hpE]
    exact List.mem_toFinset.mpr hxy
  have hgood := (goodGraph_adj P c x y).mp (p.adj_of_mem_edges hxy)
  have hd : d x = d y := by
    by_contra hd
    exact hswitch ((bit_add_eq_iff _ _ _ _).mpr (iff_of_false hgood.2 hd))
  have hxT : x ∈ T := hretain ((mem_endpoints E x).mpr ⟨s(x, y), heE, by simp⟩)
  have hyT : y ∈ T := hretain ((mem_endpoints E y).mpr ⟨s(x, y), heE, by simp⟩)
  refine ⟨s(x, y), heE, ?_, ?_⟩
  · exact (mem_badEdges _ _ _ _).mpr ⟨⟨hgood.1, hxT, hyT⟩, hd⟩
  · intro hbad
    exact hgood.2 ((mem_badEdges _ _ _ _).mp hbad).2

/-- Retaining robust witness families for every terminal switch assignment
preserves the exact minimum number of monochromatic edges. -/
theorem beta_eq_of_witnesses (P : SimpleGraph V) (c : V → Fin 2)
    (S T : Finset V) (M : Nat)
    (hends : ∀ v w, P.Adj v w → c v = c w → v ∈ S ∧ w ∈ S)
    (hST : S ⊆ T)
    (L : (S → Fin 2) → Finset (Finset (Sym2 V)))
    (hL : ∀ a E, E ∈ L a → IsWitness P c S a M E)
    (hrobust : ∀ a (F : Finset (Sym2 V)), F.card < beta P - (baseBad P c S a).card →
      ∃ E ∈ L a, Disjoint E F)
    (hretain : ∀ a E, E ∈ L a → endpoints E ⊆ T) :
    beta (onSet P (T : Set V)) = beta P := by
  classical
  apply le_antisymm (beta_mono (onSet_le P _))
  obtain ⟨d, hd⟩ := exists_optimal (onSet P (T : Set V))
  let a : S → Fin 2 := fun s => c s + d s
  let B0 := baseBad P c S a
  let B := badEdges (onSet P (T : Set V)) d \ badEdges P c
  have hbase : B0 ⊆ badEdges (onSet P (T : Set V)) d ∩ badEdges P c := by
    intro e he
    exact Finset.mem_inter.mpr (baseBad_subset P c S T hends hST d e he)
  have hhits : ∀ E ∈ L a, ∃ e ∈ E, e ∈ B := by
    intro E hE
    obtain ⟨e, he, hbad, hnot⟩ :=
      witness_hit P c d S T M E (hL a E hE) (hretain a E hE)
    exact ⟨e, he, Finset.mem_sdiff.mpr ⟨hbad, hnot⟩⟩
  have hq : beta P - B0.card ≤ B.card :=
    hitting_lower_bound _ (L a) (hrobust a) B hhits
  have hdis : Disjoint B0 B := by
    apply Finset.disjoint_left.mpr
    intro e he0 heB
    exact (Finset.mem_sdiff.mp heB).2 (Finset.mem_inter.mp (hbase he0)).2
  have hsub : B0 ∪ B ⊆ badEdges (onSet P (T : Set V)) d :=
    Finset.union_subset (fun _ he => (Finset.mem_inter.mp (hbase he)).1) Finset.sdiff_subset
  have hsum := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hsum
  omega

end Finite

end CutCertificate

/-- A deliberately coarse uniform bound on the number of certificate vertices.
There are `2^s` terminal switch assignments, at most `nodes M t` witnesses for
each assignment, and at most `M` edges (hence `2*M` endpoints) per witness. -/
def certificateBound (s r t : Nat) : Nat :=
  s + 2 * (2 ^ s * (CutCertificate.nodes (pathBound s r t) t * pathBound s r t))

/-- A binary cut whose bad edges have endpoints in `S`, with bounded good-edge
radius about `S`, has a bounded finite certificate with exactly the same beta.
Only components reachable from `S` are required to satisfy the radius bound. -/
theorem small_certificate {V : Type*} [Fintype V]
    (P : SimpleGraph V) (c : V → Fin 2) (S : Finset V) (r : Nat)
    (hends : ∀ v w, P.Adj v w → c v = c w → v ∈ S ∧ w ∈ S)
    (hradius : ∀ v,
      (∃ s ∈ S, (P.deleteEdges (badEdges P c : Set (Sym2 V))).Reachable s v) →
      ∃ s ∈ S, ∃ p : (P.deleteEdges (badEdges P c : Set (Sym2 V))).Walk s v,
        p.length ≤ r) :
    ∃ (H : SimpleGraph V) (T : Finset V),
      H ≤ P ∧ (∀ v w, H.Adj v w → v ∈ T ∧ w ∈ T) ∧
      beta H = beta P ∧ T.card ≤ certificateBound S.card r (beta P) := by
  classical
  let M := pathBound S.card r (beta P)
  have hfam : ∀ a : S → Fin 2, ∃ L : Finset (Finset (Sym2 V)),
      (∀ E ∈ L, CutCertificate.IsWitness P c S a M E) ∧
      L.card ≤ CutCertificate.nodes M (beta P) ∧
      ∀ F : Finset (Sym2 V), F.card < beta P - (CutCertificate.baseBad P c S a).card →
        ∃ E ∈ L, Disjoint E F := by
    intro a
    exact CutCertificate.witness_family P c S r hends hradius a
  choose L hL using hfam
  let W : Finset (Finset (Sym2 V)) := Finset.univ.biUnion L
  let Eall : Finset (Sym2 V) := W.biUnion id
  let T : Finset V := S ∪ endpoints Eall
  have hWcard : W.card ≤ 2 ^ S.card * CutCertificate.nodes M (beta P) := by
    calc
      W.card ≤ (Finset.univ : Finset (S → Fin 2)).card *
          CutCertificate.nodes M (beta P) := by
        apply Finset.card_biUnion_le_card_mul
        intro a _
        exact (hL a).2.1
      _ = _ := by simp
  have hEcard : Eall.card ≤ 2 ^ S.card * (CutCertificate.nodes M (beta P) * M) := by
    calc
      Eall.card ≤ W.card * M := by
        apply Finset.card_biUnion_le_card_mul
        intro E hE
        obtain ⟨a, _, haE⟩ := Finset.mem_biUnion.mp hE
        exact CutCertificate.witness_card P c S a M E ((hL a).1 E haE)
      _ ≤ (2 ^ S.card * CutCertificate.nodes M (beta P)) * M :=
        Nat.mul_le_mul_right M hWcard
      _ = _ := Nat.mul_assoc _ _ _
  have hTcard : T.card ≤ certificateBound S.card r (beta P) := by
    calc
      T.card ≤ S.card + (endpoints Eall).card := Finset.card_union_le _ _
      _ ≤ S.card + 2 * Eall.card := Nat.add_le_add_left (endpoints_card Eall) _
      _ ≤ certificateBound S.card r (beta P) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hEcard) _
  have hST : S ⊆ T := Finset.subset_union_left
  have hretain : ∀ a E, E ∈ L a → endpoints E ⊆ T := by
    intro a E hE v hv
    obtain ⟨e, heE, hve⟩ := (mem_endpoints E v).mp hv
    have heW : E ∈ W := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hE⟩
    have heAll : e ∈ Eall := Finset.mem_biUnion.mpr ⟨E, heW, heE⟩
    exact Finset.mem_union_right _ ((mem_endpoints Eall v).mpr ⟨e, heAll, hve⟩)
  refine ⟨onSet P (T : Set V), T, onSet_le P _, ?_, ?_, hTcard⟩
  · intro v w h
    exact h.2
  · exact CutCertificate.beta_eq_of_witnesses P c S T M hends hST L
      (fun a => (hL a).1) (fun a => (hL a).2.2) hretain

end E74
