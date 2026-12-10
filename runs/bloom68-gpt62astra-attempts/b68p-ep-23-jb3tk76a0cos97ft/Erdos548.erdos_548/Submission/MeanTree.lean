import Submission.MeanCost
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy

/-! Labeled finite tree decoding for the unrestricted factorial-weighted cost. -/
namespace CyclicMean
open SimpleGraph Set
variable {V W : Type*}

/-- A rooted expression for the restriction of the labeled tree to `s`. The two children
of `attach` partition its role set; the new bond is their only possible cross edge. -/
inductive Build (T : SimpleGraph V) : Set V → V → Limb → Prop
| pt (r : V) : Build T {r} r .point
| attach {s t : Set V} {r z : V} {a b : Limb}
    (left : Build T s r a) (right : Build T t z b) (sep : Disjoint s t) (bond : T.Adj r z)
    (cross : ∀ u ∈ s, ∀ v ∈ t, T.Adj u v → u = r ∧ v = z) :
    Build T (s ∪ t) r (.join a (.stem b))

namespace Build
variable {T : SimpleGraph V} {s : Set V} {r : V} {L : Limb}

theorem root_mem (h : Build T s r L) : r ∈ s := by
  induction h with
  | pt => exact mem_singleton _
  | attach _ _ _ _ _ ih _ => exact Or.inl ih

theorem size [Finite V] (h : Build T s r L) : s.ncard = L.edges + 1 := by
  induction h with
  | pt => simp [Limb.edges]
  | attach _ _ hd _ _ ia ib => rw [ncard_union_eq hd,ia,ib]; simp only [Limb.edges]; omega

theorem connected (h : Build T s r L) : (T.induce s).Connected := by
  induction h with
  | pt => exact Connected.of_subsingleton
  | attach a b _ hxy _ ia ib => exact connected_induce_union ia.preconnected ib.preconnected a.root_mem b.root_mem hxy

/-- Insert a genuine degree-one role at an arbitrary parent *inside* the expression. -/
theorem add_leaf (h : Build T s r L) {p w : V} (hp : p ∈ s) (hw : w ∉ s) (e : T.Adj p w)
    (only : ∀ u ∈ s, T.Adj u w → u = p) : ∃ M, Build T (insert w s) r M := by
  induction h with
  | pt r =>
    have hpr : p = r := hp
    subst p
    refine ⟨.join .point (.stem .point),?_⟩
    have hd : Disjoint ({r} : Set V) {w} := by simpa using e.ne
    simpa only [Set.union_singleton] using
      (Build.attach (Build.pt (T := T) r) (Build.pt w) hd e (fun _ hu _ hv _ => ⟨hu,hv⟩))
  | @attach u v r z a b left right sep bond cross ia ib =>
    have notu : w ∉ u := fun h => hw (Or.inl h)
    have notv : w ∉ v := fun h => hw (Or.inr h)
    rcases hp with hp | hp
    · obtain ⟨a',h'⟩ := ia hp notu (fun q hq => only q (Or.inl hq))
      refine ⟨.join a' (.stem b),?_⟩
      have hs : Disjoint (insert w u) v := Set.disjoint_left.mpr (by
        intro q hq; rcases hq with rfl | hq; exact notv; exact Set.disjoint_left.mp sep hq)
      have hc : ∀ i ∈ insert w u, ∀ j ∈ v, T.Adj i j → i = r ∧ j = z := by
        intro i hi j hj hij; rcases hi with rfl | hi
        · have hh := only j (Or.inr hj) hij.symm
          exact (Set.disjoint_left.mp sep hp (hh ▸ hj)).elim
        · exact cross i hi j hj hij
      simpa only [Set.insert_union] using Build.attach h' right hs bond hc
    · obtain ⟨b',h'⟩ := ib hp notv (fun q hq => only q (Or.inr hq))
      refine ⟨.join a (.stem b'),?_⟩
      have hs : Disjoint u (insert w v) := Set.disjoint_left.mpr (by
        intro q hq hq'; rcases hq' with rfl | hq'; exact notu hq; exact Set.disjoint_left.mp sep hq hq')
      have hc : ∀ i ∈ u, ∀ j ∈ insert w v, T.Adj i j → i = r ∧ j = z := by
        intro i hi j hj hij; rcases hj with rfl | hj
        · have hh := only i (Or.inl hi) hij
          exact (Set.disjoint_left.mp sep hi (hh ▸ hp)).elim
        · exact cross i hi j hj hij
      simpa only [Set.union_insert] using Build.attach left h' hs bond hc

/-- A second parent into a connected set would give a cycle. -/
private theorem only_parent (hT : T.IsAcyclic) (hs : (T.induce s).Preconnected)
    {p w u : V} (hp : p ∈ s) (hu : u ∈ s) (hw : w ∉ s)
    (ep : T.Adj p w) (eu : T.Adj u w) : u = p := by
  obtain ⟨q,hq⟩ := (hs ⟨p,hp⟩ ⟨u,hu⟩).exists_isPath
  let i : T.induce s ↪g T := .induce s
  have hm : w ∉ (q.map i.toHom).support := by
    rw [Walk.support_map]; intro h
    obtain ⟨a,_,ha⟩ := List.mem_map.mp h
    exact hw ((show (a : V) = w from ha) ▸ a.property)
  have hpath := (Walk.IsPath.map (f := i.toHom) i.injective hq).cons (h := ep.symm) hm
  exact (hT.eq_snd_of_adj_start hpath eu.symm (Walk.end_mem_support _)).trans (Walk.snd_cons ..)

/-- Every finite tree admits the certificate, from any specified root. -/
theorem whole [Finite V] (hT : T.IsTree) (r : V) : ∃ L, Build T univ r L := by
  classical
  apply Set.Finite.induction_to_univ (C := fun u => ∃ l, Build T u r l) {r} ⟨.point,Build.pt r⟩
  intro u hne ⟨L,h⟩
  obtain ⟨v,hv⟩ := (Set.ne_univ_iff_exists_notMem u).mp hne
  obtain ⟨p⟩ := hT.connected r v
  obtain ⟨d,_,h1,h2⟩ := p.exists_boundary_dart u h.root_mem hv
  exact ⟨d.snd,h2,h.add_leaf h1 h2 d.adj (fun a ha e => only_parent hT.isAcyclic h.connected.preconnected h1 ha h2 d.adj e)⟩

/-- An actual injective edge-preserving placement on the labeled set. -/
structure Placement (G : SimpleGraph W) (T : SimpleGraph V) (s : Set V) (r : V) (x : W)
    (free : Finset W) (f : V → W) : Prop where
  root : f r = x
  fresh : ∀ v ∈ s, v ≠ r → f v ∈ free
  inj : InjOn f s
  adj : ∀ ⦃u v⦄, u ∈ s → v ∈ s → T.Adj u v → G.Adj (f u) (f v)

/-- Decode disjoint-witness success; no identification other than the stated root join. -/
theorem decode [DecidableEq W] {G : SimpleGraph W} (h : Build T s r L) {x : W} {free : Finset W}
    (hn : x ∉ free) (hf : L.Fits G x free) : ∃ f : V → W, Placement G T s r x free f := by
  classical
  induction h generalizing x free with
  | pt r =>
    exact ⟨fun _ => x,rfl,(fun v (hv : v = r) hne => (hne hv).elim),Set.injOn_singleton ..,
      fun _ _ (ha : _ = r) (hb : _ = r) hab => (hab.ne (ha.trans hb.symm)).elim⟩
  | @attach u v r z a b left right sep bond cross ia ib =>
    obtain ⟨U,V',hUV,hfree,ha,y,hy,hxy,hb⟩ := hf
    have us : U ⊆ free := Finset.subset_union_left.trans hfree
    have vs : V' ⊆ free := Finset.subset_union_right.trans hfree
    obtain ⟨f,af⟩ := ia (fun h => hn (us h)) ha
    obtain ⟨g,bg⟩ := ib (Finset.notMem_erase y V') hb
    have vg (j : _) (hj : j ∈ v) : g j ∈ V' := by
      by_cases hh : j = z
      · simpa [hh,bg.root] using hy
      · exact (Finset.mem_erase.mp (bg.fresh j hj hh)).2
    have diff ⦃i j : _⦄ (hi : i ∈ u) (hj : j ∈ v) : f i ≠ g j := by
      intro eq
      have hit : f i ∈ V' := eq ▸ vg j hj
      by_cases h : i = r
      · exact hn (vs (by simpa [h,af.root] using hit))
      · exact (Finset.disjoint_left.mp hUV (af.fresh i hi h)) hit
    let F (i : _) := if i ∈ u then f i else g i
    have fu ⦃i⦄ (hi : i ∈ u) : F i = f i := if_pos hi
    have fv ⦃i⦄ (hi : i ∈ v) : F i = g i := if_neg (fun hu => Set.disjoint_left.mp sep hu hi)
    refine ⟨F, (fu left.root_mem).trans af.root, ?_, ?_, ?_⟩
    · rintro i (hu | hv) hne
      · rw [fu hu]; exact us (af.fresh i hu hne)
      · rw [fv hv]; exact vs (vg i hv)
    · rintro i (hi | hi) j (hj | hj) heq
      · rw [fu hi,fu hj] at heq; exact af.inj hi hj heq
      · rw [fu hi,fv hj] at heq; exact (diff hi hj heq).elim
      · rw [fv hi,fu hj] at heq; exact (diff hj hi heq.symm).elim
      · rw [fv hi,fv hj] at heq; exact bg.inj hi hj heq
    · rintro i j (hi | hi) (hj | hj) hij
      · rw [fu hi,fu hj]; exact af.adj hi hj hij
      · obtain ⟨h1,h2⟩ := cross i hi j hj hij
        rwa [fu hi,fv hj,h1,h2,af.root,bg.root]
      · obtain ⟨h1,h2⟩ := cross j hj i hi hij.symm
        rw [fv hi,fu hj,h1,h2,af.root,bg.root]; exact hxy.symm
      · rw [fv hi,fv hj]; exact bg.adj hi hj hij

end Build
/-- Strict finite Erdős–Sós threshold (nontrivial guest). -/
theorem tree_isContained [Fintype V] [Nontrivial V] [Fintype W]
    (T : SimpleGraph V) (G : SimpleGraph W) (hT : T.IsTree)
    (hd : (Fintype.card V - 2) * Fintype.card W < 2 * G.edgeSet.ncard) : T.IsContained G := by
  classical
  obtain ⟨leaf,deg⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p,ep,unique⟩ := degree_eq_one_iff_existsUnique_adj.mp deg
  let K : Set V := {leaf}ᶜ
  have hp : p ∈ K := ep.ne.symm
  let p' : K := ⟨p,hp⟩
  have ht : (T.induce K).IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one deg,hT.isAcyclic.induce _⟩
  obtain ⟨L,hs⟩ := Build.whole ht p'
  have hsize := hs.size
  rw [Set.ncard_univ, Nat.card_coe_set_eq, show K.ncard = Fintype.card V - 1 by
    rw [show K = ({leaf} : Set V)ᶜ from rfl, Set.ncard_compl, Nat.card_eq_fintype_card, Set.ncard_singleton]] at hsize
  have he : L.edges = Fintype.card V - 2 := by omega
  obtain ⟨x,y,xy,fit⟩ := L.exists_fit G (he ▸ hd)
  let A := ((Finset.univ : Finset W).erase x).erase y
  have notx : x ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  obtain ⟨f,hf⟩ := hs.decode notx fit
  have miss (i : K) : f i ≠ y := by
    by_cases hi : i = p'
    · simpa [hi,hf.root] using xy.ne
    · exact (Finset.mem_erase.mp (hf.fresh i (Set.mem_univ _) hi)).1
  let F (i : V) := if hi : i ∈ K then f ⟨i,hi⟩ else y
  have fk (i : V) (hi : i ∈ K) : F i = f ⟨i,hi⟩ := dif_pos hi
  have fl : F leaf = y := dif_neg (show leaf ∉ K from fun h => h rfl)
  have fp : F p = x := (fk p hp).trans hf.root
  have eq_leaf (i : V) (hi : i ∉ K) : i = leaf := Classical.not_not.mp hi
  refine ⟨⟨⟨F,?_⟩,?_⟩⟩
  · intro i j hij
    by_cases hi : i ∈ K
    · by_cases hj : j ∈ K
      · rw [fk i hi, fk j hj]; exact hf.adj (mem_univ _) (mem_univ _) hij
      · obtain rfl := eq_leaf j hj
        rw [unique i hij.symm,fp,fl]; exact xy
    · obtain rfl := eq_leaf i hi
      rw [unique j hij,fl,fp]; exact xy.symm
  · intro i j h
    change F i = F j at h
    by_cases hi : i ∈ K
    · by_cases hj : j ∈ K
      · rw [fk i hi,fk j hj] at h
        exact congrArg Subtype.val (hf.inj (Set.mem_univ _) (Set.mem_univ _) h)
      · obtain rfl := eq_leaf j hj
        rw [fk i hi,fl] at h; exact (miss _ h).elim
    · obtain rfl := eq_leaf i hi
      by_cases hj : j ∈ K
      · rw [fl,fk j hj] at h; exact (miss _ h.symm).elim
      · exact (eq_leaf j hj).symm

/-- Literal `+1` rational-edge-count formulation, including the one-site guest.
No challenge statement is imported. -/
theorem erdos_sos (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    let : Subsingleton (Fin (0 + 1)) := (inferInstance : Subsingleton (Fin 1))
    let x : Fin n := ⟨0,by omega⟩
    exact ⟨⟨⟨fun _ => x,fun {u v} h => (h.ne (Subsingleton.elim u v)).elim⟩,
      fun _ _ _ => Subsingleton.elim ..⟩⟩
  | succ k =>
    apply tree_isContained T G hT
    simp only [Fintype.card_fin]
    exact_mod_cast (show (k : ℚ) * n < 2 * (G.edgeSet.ncard : ℚ) by push_cast at H; linarith)

#print axioms tree_isContained
#print axioms erdos_sos

end CyclicMean
