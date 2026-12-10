import Submission.HitSets
import Submission.RootedBipartite
import Submission.ShellBasics

/-!
# The finite five-color shell theorem

Local bipartiteness after fewer than `t` edge deletions at every scale
`1024 * (t + 1)^4` forces a finite graph to be five-colorable.  The deletion
sets are not assumed nested: the roots of the successive bounded-walk balls
are the cumulative unions of all earlier deleted-edge endpoints.
-/

namespace Erdos74.ShellColoring

open SimpleGraph
open ShellBasics

universe u

variable {V : Type u}

/-- The local order bound used by the shell theorem. -/
def scale (t : ℕ) : ℕ := 1024 * (t + 1) ^ 4

private def dyadic (i : ℕ) : ℕ := 2 ^ (i + 1)

private lemma dyadic_zero : dyadic 0 = 2 := by norm_num [dyadic]

private lemma dyadic_succ (i : ℕ) : dyadic (i + 1) = 2 * dyadic i := by
  simp [dyadic, pow_succ, Nat.mul_comm]

private lemma two_le_dyadic (i : ℕ) : 2 ≤ dyadic i := by
  have h : 0 < 2 ^ i := by positivity
  simp only [dyadic, pow_succ]
  omega

private lemma radius_le_dyadic (i : ℕ) : i + 1 ≤ dyadic i := by
  induction i with
  | zero => norm_num [dyadic]
  | succ i ih =>
    rw [dyadic_succ]
    have := two_le_dyadic i
    omega

private lemma four_mul_le_scale (t : ℕ) : 4 * t ≤ scale t := by
  unfold scale
  nlinarith [Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4)]

private lemma rooted_bound_le_scale (t : ℕ) :
    RootedBipartite.bound (4 * t) t ≤ scale t := by
  unfold RootedBipartite.bound scale
  nlinarith [Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4)]

/-- Local bipartiteness restricts to an arbitrary induced subgraph. -/
lemma localBip_induce {G : SimpleGraph V} {L : ℕ}
    (h : HitSets.LocalBip G L) (S : Set V) : HitSets.LocalBip (G.induce S) L := by
  classical
  intro W hW
  let W' : Finset V := W.image Subtype.val
  have hW' : W'.card ≤ L := Finset.card_image_le.trans hW
  refine Colorable.of_hom
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩
      map_rel' := fun hab ↦ hab } (h W' hW')

/-- On a finite type, sufficiently large local bipartiteness is global. -/
lemma isBipartite_of_localBip [Fintype V] {G : SimpleGraph V} {L : ℕ}
    (h : HitSets.LocalBip G L) (hcard : Fintype.card V ≤ L) : G.IsBipartite := by
  classical
  exact Colorable.of_hom
    { toFun := fun v ↦ ⟨v, Finset.mem_univ v⟩
      map_rel' := fun hab ↦ hab }
    (h Finset.univ (by simpa using hcard))

private lemma bipartite_induce_mono {G : SimpleGraph V} {S T : Set V}
    (hST : S ⊆ T) (hT : (G.induce T).IsBipartite) : (G.induce S).IsBipartite :=
  Colorable.of_hom
    { toFun := fun v ↦ ⟨v.1, hST v.2⟩
      map_rel' := fun hab ↦ hab } hT

/-- The endpoints of a finite set of unordered pairs; nonedges and diagonal
pairs are harmless and need not be removed from the original deletion sets. -/
noncomputable def endpoints (Z : Finset (Sym2 V)) : Finset V := by
  classical
  exact Z.biUnion Sym2.toFinset

lemma mem_endpoints {Z : Finset (Sym2 V)} {e : Sym2 V} {v : V}
    (he : e ∈ Z) (hv : v ∈ e) : v ∈ endpoints Z := by
  classical
  exact Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩

lemma endpoints_mono {Z W : Finset (Sym2 V)} (h : Z ⊆ W) :
    endpoints Z ⊆ endpoints W := by
  classical
  exact Finset.biUnion_subset_biUnion_of_subset_left Sym2.toFinset h

lemma card_endpoints_le (Z : Finset (Sym2 V)) : (endpoints Z).card ≤ 2 * Z.card := by
  classical
  have h : ∀ e ∈ Z, e.toFinset.card ≤ 2 := by
    intro e _
    rw [Sym2.card_toFinset]
    split_ifs <;> omega
  simpa [endpoints, Nat.mul_comm] using
    Finset.card_biUnion_le_card_mul Z Sym2.toFinset 2 h

/-- Cumulative endpoint sets, rather than the endpoints of just one scale. -/
noncomputable def roots (Z : ℕ → Finset (Sym2 V)) : ℕ → Finset V
  | 0 => endpoints (Z 0)
  | i + 1 => by classical exact roots Z i ∪ endpoints (Z (i + 1))

lemma endpoints_subset_roots (Z : ℕ → Finset (Sym2 V)) (i : ℕ) :
    endpoints (Z i) ⊆ roots Z i := by
  classical
  cases i with
  | zero => exact Finset.Subset.refl _
  | succ i => exact Finset.subset_union_right

lemma roots_mono (Z : ℕ → Finset (Sym2 V)) : Monotone (roots Z) := by
  classical
  exact monotone_nat_of_le_succ (fun i ↦ Finset.subset_union_left)

private lemma card_roots_lt (Z : ℕ → Finset (Sym2 V))
    (hZ : ∀ i, (Z i).card < dyadic i) (i : ℕ) :
    (roots Z i).card < 4 * dyadic i := by
  classical
  have he (j : ℕ) : (endpoints (Z j)).card < 2 * dyadic j :=
    (card_endpoints_le _).trans_lt (Nat.mul_lt_mul_of_pos_left (hZ j) (by decide))
  induction i with
  | zero =>
    change (endpoints (Z 0)).card < 4 * dyadic 0
    have := he 0
    omega
  | succ i ih =>
    have hc := Finset.card_union_le (roots Z i) (endpoints (Z (i + 1)))
    have he' := he (i + 1)
    change (roots Z i ∪ endpoints (Z (i + 1))).card < 4 * dyadic (i + 1)
    rw [dyadic_succ] at he' ⊢
    omega

/-- Local bipartiteness up to the rooted-radius certificate makes the entire
induced deleted ball bipartite. The paths survive deletion inside that ball. -/
lemma deleted_ball_isBipartite (G : SimpleGraph V) (S : Finset V)
    (Z : Finset (Sym2 V)) (r L : ℕ)
    (hZS : endpoints Z ⊆ S)
    (hbound : RootedBipartite.bound S.card r ≤ L)
    (hlocal : HitSets.LocalBip (G.deleteEdges (Z : Set (Sym2 V))) L) :
    ((G.deleteEdges (Z : Set (Sym2 V))).induce (within G (S : Set V) r)).IsBipartite := by
  classical
  let U := within G (S : Set V) r
  let f : S ↪ U :=
    ⟨fun a ↦ ⟨a.1, roots_subset_within (S : Set V) r a.2⟩,
      fun a b h ↦ Subtype.ext (congrArg (fun x : U ↦ x.1) h)⟩
  let R : Finset U := S.attach.map f
  have hR : R.card = S.card := by simp [R]
  apply RootedBipartite.isBipartite_of_local_to_roots _ R r
  · intro v
    obtain ⟨w, hw, p, hp⟩ := radius_in_induced_deleted_ball (G := G)
      (S := (S : Set V)) (Z := (Z : Set (Sym2 V))) (fun u v huv ↦
        ⟨hZS (mem_endpoints huv (Sym2.mem_mk_left u v)),
         hZS (mem_endpoints huv (Sym2.mem_mk_right u v))⟩) r v
    refine ⟨w, ?_, p, hp⟩
    exact Finset.mem_map.mpr ⟨⟨w.1, hw⟩, Finset.mem_attach _ _, rfl⟩
  · intro W hW
    apply localBip_induce hlocal U W
    exact hW.trans (by simpa only [hR] using hbound)

/-- Shell zero is the first ball; every later shell is the difference between
successive balls. -/
def shell (U : ℕ → Set V) : ℕ → Set V
  | 0 => U 0
  | i + 1 => U (i + 1) \ U i

lemma shell_subset (U : ℕ → Set V) (i : ℕ) : shell U i ⊆ U i := by
  cases i with
  | zero => exact Set.Subset.rfl
  | succ i => exact Set.sdiff_subset

lemma shell_avoids_earlier {U : ℕ → Set V} (hU : Monotone U) {i j : ℕ}
    (hij : i < j) : shell U j ⊆ (U i)ᶜ := by
  cases j with
  | zero => omega
  | succ j =>
    intro v hv hvi
    exact hv.2 (hU (by omega) hvi)


/-- The radius-`i+1` ball about all endpoints from scales `0` through `i`. -/
noncomputable def region (G : SimpleGraph V) (Z : ℕ → Finset (Sym2 V)) (i : ℕ) : Set V :=
  within G (roots Z i : Set V) (i + 1)

lemma region_mono (G : SimpleGraph V) (Z : ℕ → Finset (Sym2 V)) :
    Monotone (region G Z) := by
  intro i j hij
  exact within_mono (roots_mono Z hij) (Nat.add_le_add_right hij 1)

lemma neighbor_region_succ (G : SimpleGraph V) (Z : ℕ → Finset (Sym2 V))
    (i : ℕ) {v w : V} (hv : v ∈ region G Z i) (hvw : G.Adj v w) :
    w ∈ region G Z (i + 1) := by
  exact within_mono (roots_mono Z (Nat.le_succ i)) le_rfl
    (neighbor_within_succ hv hvw)

private lemma region_deleted_isBipartite (G : SimpleGraph V)
    (Z : ℕ → Finset (Sym2 V)) (hZ : ∀ i, (Z i).card < dyadic i)
    (hlocal : ∀ i, HitSets.LocalBip (G.deleteEdges (Z i : Set (Sym2 V))) (scale (dyadic i)))
    (i : ℕ) :
    ((G.deleteEdges (Z i : Set (Sym2 V))).induce (region G Z i)).IsBipartite := by
  apply deleted_ball_isBipartite G (roots Z i) (Z i) (i + 1) (scale (dyadic i))
    (endpoints_subset_roots Z i) _ (hlocal i)
  exact (RootedBipartite.bound_mono (card_roots_lt Z hZ i).le (radius_le_dyadic i)).trans
    (rooted_bound_le_scale (dyadic i))

/-- Each shell admits an independent exceptional set, contained in the current
roots, whose removal leaves that shell bipartite.  The endpoint graph is
bipartite using the *previous* scale, except at scale zero where it has at most
two vertices. -/
private theorem exists_shell_cover (G : SimpleGraph V)
    (Z : ℕ → Finset (Sym2 V)) (hZ : ∀ i, (Z i).card < dyadic i)
    (hlocal : ∀ i, HitSets.LocalBip (G.deleteEdges (Z i : Set (Sym2 V))) (scale (dyadic i)))
    (i : ℕ) :
    ∃ I : Set V, I ⊆ shell (region G Z) i ∧ I ⊆ (roots Z i : Set V) ∧
      G.IsIndepSet I ∧ (G.induce (shell (region G Z) i \ I)).IsBipartite := by
  classical
  let A := shell (region G Z) i
  let Q := (Z i).filter (fun e ↦ e ∈ G.edgeSet ∧ e ∈ A.sym2)
  let T := endpoints Q
  have hQsub : Q ⊆ Z i := Finset.filter_subset _ _
  have hQmk {u v : V} : s(u, v) ∈ Q ↔
      s(u, v) ∈ Z i ∧ G.Adj u v ∧ u ∈ A ∧ v ∈ A := by
    simp [Q]
  have hTA : (T : Set V) ⊆ A := by
    intro v hv
    obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
    exact Set.mem_sym2_iff_subset.mp (Finset.mem_filter.mp he).2.2
      (Sym2.mem_toFinset.mp hve)
  have hTS : T ⊆ roots Z i :=
    (endpoints_mono hQsub).trans (endpoints_subset_roots Z i)
  have hTcard : T.card ≤ 2 * (Z i).card :=
    (card_endpoints_le Q).trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hQsub))
  have hT : (G.induce (T : Set V)).IsBipartite := by
    cases i with
    | zero =>
      have hz := hZ 0
      rw [dyadic_zero] at hz
      have hc : Fintype.card (T : Set V) ≤ 2 := by
        simpa using (show T.card ≤ 2 by omega)
      exact Colorable.mono hc (colorable_of_fintype _)
    | succ i =>
      have hc : T.card ≤ scale (dyadic i) := by
        have hz := hZ (i + 1)
        rw [dyadic_succ] at hz
        have hs := four_mul_le_scale (dyadic i)
        omega
      refine Colorable.of_hom
        { toFun := id
          map_rel' := ?_ } (hlocal i T hc)
      intro a b hab
      refine deleteEdges_adj.mpr ⟨hab, ?_⟩
      intro he
      have ha := hTA a.2
      change a.1 ∈ region G Z (i + 1) ∧ a.1 ∉ region G Z i at ha
      exact ha.2 (roots_subset_within (roots Z i : Set V) (i + 1)
        (endpoints_subset_roots Z i (mem_endpoints he (Sym2.mem_mk_left _ _))))
  obtain ⟨I, hIT, hind, hcover⟩ := independent_cover_of_bipartite_endpoints
    (G := G) (Q : Set (Sym2 V)) (T : Set V) (by
      intro u v he
      exact ⟨(hQmk.mp he).2.1, mem_endpoints he (Sym2.mem_mk_left _ _),
        mem_endpoints he (Sym2.mem_mk_right _ _)⟩) hT
  refine ⟨I, hIT.trans hTA, hIT.trans hTS, hind, ?_⟩
  refine Colorable.of_hom
    { toFun := fun v ↦ ⟨v.1, shell_subset (region G Z) i v.2.1⟩
      map_rel' := ?_ } (region_deleted_isBipartite G Z hZ hlocal i)
  intro a b hab
  refine deleteEdges_adj.mpr ⟨hab, ?_⟩
  intro he
  rcases hcover (hQmk.mpr ⟨he, hab, a.2.1, b.2.1⟩) with ha | hb
  · exact a.2.2 ha
  · exact b.2.2 hb

/-- Assemble bipartite shells with a common independent exception and a
bipartite terminal region.  The least containing region gives the shell
number; the one-edge expansion prevents edges from skipping a shell. -/
theorem five_colorable_of_nested_regions (G : SimpleGraph V) (U : ℕ → Set V)
    (hexpand : ∀ i ⦃v w : V⦄, v ∈ U i → G.Adj v w → w ∈ U (i + 1))
    (I : Set V) (hind : G.IsIndepSet I)
    (hbip : ∀ i, (G.induce (shell U i \ I)).IsBipartite)
    (m : ℕ) (houter : (G.induce (U m)ᶜ).IsBipartite) : G.Colorable 5 := by
  classical
  let C : ℕ → Set V := fun i ↦ if i ≤ m then U i else Set.univ
  have hex (v : V) : ∃ i, v ∈ C i := ⟨m + 1, by simp [C]⟩
  let layer (v : V) : ℕ := Nat.find (hex v)
  have hmem (v : V) : v ∈ C (layer v) := Nat.find_spec (hex v)
  have hmin (v : V) (i : ℕ) (hi : i < layer v) : v ∉ C i :=
    Nat.find_min (hex v) hi
  have hle (v : V) (i : ℕ) (hi : v ∈ C i) : layer v ≤ i :=
    Nat.find_min' (hex v) hi
  have hstep (i : ℕ) {v w : V} (hv : v ∈ C i) (hvw : G.Adj v w) :
      w ∈ C (i + 1) := by
    by_cases hi : i + 1 ≤ m
    · have hi' : i ≤ m := by omega
      simpa only [C, if_pos hi] using hexpand i (by simpa [C, hi'] using hv) hvw
    · simp [C, hi]
  have hlayer {v w : V} (hvw : G.Adj v w) :
      layer v ≤ layer w + 1 ∧ layer w ≤ layer v + 1 :=
    ⟨hle v _ (hstep _ (hmem w) hvw.symm), hle w _ (hstep _ (hmem v) hvw)⟩
  have hshell (v : V) (i : ℕ) (heq : layer v = i) (hi : i ≤ m) :
      v ∈ shell U i := by
    have hv : v ∈ U i := by
      have hv := hmem v
      rw [heq] at hv
      simpa [C, hi] using hv
    cases i with
    | zero => exact hv
    | succ i =>
      refine ⟨hv, ?_⟩
      intro hp
      apply hmin v i (by omega)
      simpa [C, show i ≤ m by omega] using hp
  have hB (i : ℕ) : (G.induce {v | layer v = i ∧ v ∉ I}).IsBipartite := by
    by_cases hi : i ≤ m
    · apply bipartite_induce_mono (S := {v | layer v = i ∧ v ∉ I}) _ (hbip i)
      intro v hv
      exact ⟨hshell v i hv.1 hi, hv.2⟩
    · apply bipartite_induce_mono (S := {v | layer v = i ∧ v ∉ I}) _ houter
      intro v hv
      have hnot := hmin v m (by have := hv.1; omega)
      simpa [C] using hnot
  let c (i : ℕ) : (G.induce {v | layer v = i ∧ v ∉ I}).Coloring (Fin 2) := (hB i).some
  let b (v : V) : Fin 2 := if hv : v ∉ I then c (layer v) ⟨v, rfl, hv⟩ else 0
  have hbc (i : ℕ) (v : V) (hvi : layer v = i) (hv : v ∉ I) :
      b v = c i ⟨v, hvi, hv⟩ := by
    subst i
    simp only [b, dif_pos hv]
  apply five_colorable_of_shells G layer b I (fun {_ _} h ↦ hlayer h) hind
  intro v w hvw heq hv hw
  rw [hbc (layer v) v rfl hv, hbc (layer v) w heq.symm hw]
  exact (c (layer v)).valid
    (show (G.induce {u | layer u = layer v ∧ u ∉ I}).Adj
      ⟨v, rfl, hv⟩ ⟨w, heq.symm, hw⟩ from hvw)

/-- **Finite five-color shell theorem.** A finite graph is five-colorable if,
for every `t ≥ 2`, deleting fewer than `t` edges makes every induced subgraph
of order at most `scale t` bipartite. No nesting or edge-set condition is
required of the chosen deletion sets. -/
theorem five_colorable_of_localBip [Finite V] (G : SimpleGraph V)
    (h : ∀ t : ℕ, 2 ≤ t → ∃ Z : Finset (Sym2 V), Z.card < t ∧
      HitSets.LocalBip (G.deleteEdges (Z : Set (Sym2 V))) (scale t)) :
    G.Colorable 5 := by
  classical
  let : Fintype V := Fintype.ofFinite V
  have hex (i : ℕ) : ∃ Z : Finset (Sym2 V), Z.card < dyadic i ∧
      HitSets.LocalBip (G.deleteEdges (Z : Set (Sym2 V))) (scale (dyadic i)) :=
    h (dyadic i) (two_le_dyadic i)
  choose Z hZ hlocal using hex
  choose J hJA hJS hJind hJbip using exists_shell_cover G Z hZ hlocal
  let I : Set V := ⋃ i, J i
  have hind : G.IsIndepSet I := by
    apply sheltered_union_independent G (region G Z) J hJind
    · intro i j hij
      exact (hJA j).trans (shell_avoids_earlier (region_mono G Z) hij)
    · intro i v w hv hvw
      exact ⟨v, hJS i hv, .cons hvw.symm .nil, by simp⟩
  have hbip (i : ℕ) : (G.induce (shell (region G Z) i \ I)).IsBipartite := by
    apply bipartite_induce_mono (S := shell (region G Z) i \ I) _ (hJbip i)
    intro v hv
    exact ⟨hv.1, fun hj ↦ hv.2 (Set.mem_iUnion.mpr ⟨i, hj⟩)⟩
  let m := Fintype.card V
  have hcard : Fintype.card V ≤ scale (dyadic m) := by
    have hr := radius_le_dyadic m
    have hs := four_mul_le_scale (dyadic m)
    change m ≤ scale (dyadic m)
    omega
  have hdel : (G.deleteEdges (Z m : Set (Sym2 V))).IsBipartite :=
    isBipartite_of_localBip (hlocal m) hcard
  have houter : (G.induce (region G Z m)ᶜ).IsBipartite := by
    refine Colorable.of_hom
      { toFun := Subtype.val
        map_rel' := ?_ } hdel
    intro v w hvw
    refine deleteEdges_adj.mpr ⟨hvw, ?_⟩
    intro he
    exact v.2 (roots_subset_within (roots Z m : Set V) (m + 1)
      (endpoints_subset_roots Z m (mem_endpoints he (Sym2.mem_mk_left _ _))))
  exact five_colorable_of_nested_regions G (region G Z) (neighbor_region_succ G Z)
    I hind hbip m houter

end Erdos74.ShellColoring
