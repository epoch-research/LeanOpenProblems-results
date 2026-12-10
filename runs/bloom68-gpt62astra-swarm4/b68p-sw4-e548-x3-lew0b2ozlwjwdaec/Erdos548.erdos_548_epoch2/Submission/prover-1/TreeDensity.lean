import Submission.PrefixLaw


/-! The two sides of a cut edge in a finite tree. Each side is the component at one endpoint after deleting the edge. -/
namespace Erdos548.Repair
open SimpleGraph
open scoped Classical

variable {W : Type*} {T : SimpleGraph W}

/-- Propagate a predicate along walks using its closure under adjacency. -/
private lemma closed_reachable {P : W → Prop}
    (h : ∀ ⦃x y⦄, P x → T.Adj x y → P y) {x y : W} (p : T.Reachable x y) (hx : P x) : P y := by
  obtain ⟨p⟩ := p
  induction p with
  | nil => exact hx
  | cons a p ih => exact ih (h hx a)

variable [Fintype W]

/-- The `v`-side of the directed edge `u v`. -/
noncomputable def side (T : SimpleGraph W) (u v : W) : Finset W :=
  Finset.univ.filter fun x => (T.deleteEdges {s(u, v)}).Reachable v x

private lemma mem_side {u v x : W} :
    x ∈ side T u v ↔ (T.deleteEdges {s(u, v)}).Reachable v x := by simp [side]

lemma tip_mem (u v : W) : v ∈ side T u v := mem_side.mpr .rfl

lemma base_notMem (hT : T.IsTree) {u v : W} (huv : T.Adj u v) : u ∉ side T u v := by
  intro h
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv) (mem_side.mp h).symm

lemma side_flip (hT : T.IsTree) (u v : W) (huv : T.Adj u v) :
    side T v u = (side T u v)ᶜ := by
  let D := T.deleteEdges {s(u, v)}
  have hsep : ¬ D.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv)
  have cover (w : W) : D.Reachable u w ∨ D.Reachable v w := by
    apply closed_reachable (T := T) (P := fun w => D.Reachable u w ∨ D.Reachable v w)
      (x := u) (p := hT.connected u w) (hx := Or.inl .rfl)
    intro x y hx hxy
    by_cases he : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr .rfl
      · exact Or.inl .rfl
    · have ha : D.Adj x y := deleteEdges_adj.mpr ⟨hxy, he⟩
      exact hx.imp (·.trans ha.reachable) (·.trans ha.reachable)
  ext x
  simp only [Finset.mem_compl, mem_side]
  rw [Sym2.eq_swap (a := v) (b := u)]
  exact ⟨fun h h' => hsep (h.trans h'.symm), fun h => (cover x).resolve_right h⟩

lemma side_connected (u v : W) : (T.induce (side T u v : Set W)).Connected := by
  let D := T.deleteEdges {s(u, v)}
  let C := D.connectedComponentMk v
  have hs : (side T u v : Set W) = C.supp := by
    ext x
    change x ∈ side T u v ↔ x ∈ C.supp
    rw [mem_side, ConnectedComponent.mem_supp_iff]
    exact ⟨fun h => ConnectedComponent.sound h.symm, fun h => (ConnectedComponent.exact h).symm⟩
  rw [hs]
  have hle : C.toSimpleGraph ≤ T.induce C.supp := by
    intro a b ha
    exact (deleteEdges_adj.mp (show D.Adj a.val b.val from ha)).1
  exact C.connected_toSimpleGraph.mono hle

/-- The only edge crossing out of an edge-side is the original edge. -/
lemma side_cross (hT : T.IsTree) {u v x y : W} (huv : T.Adj u v)
    (hx : x ∈ side T u v) (hy : y ∉ side T u v) (hxy : T.Adj x y) : x = v ∧ y = u := by
  have he : s(x, y) = s(u, v) := by
    by_contra h
    have ha : (T.deleteEdges {s(u, v)}).Adj x y := deleteEdges_adj.mpr ⟨hxy, h⟩
    exact hy (mem_side.mpr ((mem_side.mp hx).trans ha.reachable))
  rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | h
  · exact (base_notMem hT huv hx).elim
  · exact h

end Erdos548.Repair

/-! An arbitrary finite host, with no density, degree, girth or coloring assumptions. -/
namespace Erdos548.Repair
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (L : Prefix.Law V) (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Weight budget in the rooted family induction. -/
def mass (f : V → Finset V → Prop) : ℚ := ∑ v, (G.degree v + 1 : ℚ) * L.P (f v)
def tot : ℚ := ∑ v, (G.degree v + 1 : ℚ)

lemma erase_neigh (v : V) (f : Finset V → Prop) (hf : Monotone f) :
    (G.degree v+1:ℚ) * L.P f - (if f univ then 1 else 0) ≤
    ∑ w ∈ G.neighborFinset v, L.P (fun S => f (S.erase w)) := by
  classical
  have h := Finset.sum_le_univ_sum_of_nonneg (s := G.neighborFinset v)
    (f := fun w => L.P f - L.P (fun S => f (S.erase w)))
    (fun w => sub_nonneg.mpr (L.mono fun S => hf (erase_subset w S)))
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, G.card_neighborFinset_eq_degree,
    L.erase] at h
  linarith

lemma insert_neigh (w : V) (g : Finset V → Prop) (hg : Monotone g) :
    (∑ v ∈ G.neighborFinset w, L.P (fun S => g (insert v S))) ≤ (G.degree w+1:ℚ)*L.P g := by
  classical
  have h := Finset.sum_le_univ_sum_of_nonneg (s := G.neighborFinset w)
    (f := fun v => L.P (fun S => g (insert v S)) - L.P g)
    (fun v => sub_nonneg.mpr (L.mono fun S => hg (subset_insert v S)))
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, G.card_neighborFinset_eq_degree,
    L.ins] at h
  split_ifs at h <;> linarith

omit [DecidableEq V] in
lemma sum_darts_flip (f : V → V → ℚ) :
    (∑ x, ∑ y ∈ G.neighborFinset x, f x y) = ∑ y, ∑ x ∈ G.neighborFinset y, f x y := by
  classical
  exact sum_comm' fun x y => by simp [SimpleGraph.adj_comm]

lemma unary_mass {f g : V → Finset V → Prop} (hf : ∀ v, Monotone (f v)) (hg : ∀ w, Monotone (g w))
    (step : ∀ ⦃v w⦄, G.Adj v w → ∀ S : Finset V, f v (S.erase w) → g w (insert v S)) :
    mass L G f - (∑ v, if f v univ then (1 : ℚ) else 0) ≤ mass L G g := by
  classical
  unfold mass; rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ v, ∑ w ∈ G.neighborFinset v, L.P (fun S => f v (S.erase w)) := by
      exact sum_le_sum fun v _ => erase_neigh L G v (f v) (hf v)
    _ ≤ ∑ v, ∑ w ∈ G.neighborFinset v, L.P (fun S => g w (insert v S)) := by
      exact sum_le_sum fun v _ => sum_le_sum fun w hw => L.mono (step ((G.mem_neighborFinset _ _).mp hw))
    _ = _ := sum_darts_flip G (fun v w => L.P (fun S => g w (insert v S)))
    _ ≤ _ := sum_le_sum fun w _ => insert_neigh L G w (g w) (hg w)

lemma merge_mass {f g h : V → Finset V → Prop} (hf : ∀ v, Monotone (f v))
    (hg : ∀ v, Monotone (g v)) (hh : ∀ v, Monotone (h v))
    (join : ∀ v S U, Disjoint S U → f v S → g v U → h v (S ∪ U)) :
    mass L G f + mass L G g - tot G ≤ mass L G h := by
  classical
  unfold mass tot
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun v _ => ?_
  have hp := L.product (hf v) (hg v) (hh v) (join v)
  have hd : 0 ≤ (G.degree v + 1 : ℚ) := by positivity
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hp)]

omit [DecidableEq V] in
lemma pin_bound (f : V → Finset V → Prop) :
    (∑ v, if f v univ then (1:ℚ) else 0) ≤ (Fintype.card V : ℚ) := by
  classical
  rw [sum_boole]; exact_mod_cast Finset.card_filter_le univ _

omit [DecidableEq V] in
lemma tot_eq : tot G = 2*(G.edgeSet.ncard : ℚ) + Fintype.card V := by
  unfold tot
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, mul_one]
  congr 1
  exact_mod_cast (show ∑ v, G.degree v = 2 * G.edgeSet.ncard by
    rw [G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card']; rfl)

end
end Erdos548.Repair

/-! Unrestricted rooted-tree induction. No projection-injectivity assumption. -/
namespace Erdos548.Repair
open Finset SimpleGraph
open scoped Classical
noncomputable section
universe u v
variable {V : Type v} {W : Type u}

/-- All non-root images must lie in the *specified set* of base vertices. -/
def rooted (G : SimpleGraph V) (T : SimpleGraph W) (r : W) (v : V) (S : Finset V) : Prop :=
  ∃ i : T.Copy G, i r = v ∧ ∀ u, u ≠ r → i u ∈ S

/-- A child branch hung from w. Unlike in `rooted`, the child root's image must be in S too. -/
def hung (G : SimpleGraph V) (T : SimpleGraph W) (c : W) (w : V) (S : Finset V) : Prop :=
  ∃ i : T.Copy G, G.Adj w (i c) ∧ ∀ u, i u ∈ S ∧ i u ≠ w

lemma rooted_mono (G : SimpleGraph V) (T : SimpleGraph W) (r : W) (v : V) :
    Monotone (rooted G T r v) := by
  intro S U h ⟨i, hir, hi⟩; exact ⟨i, hir, fun u hu => h (hi u hu)⟩

lemma hung_mono (G : SimpleGraph V) (T : SimpleGraph W) (r : W) (v : V) :
    Monotone (hung G T r v) := by
  intro S U h ⟨i,hir,hi⟩; exact ⟨i,hir, fun u => ⟨h (hi u).1, (hi u).2⟩⟩

lemma rooted_hang [DecidableEq V] (G : SimpleGraph V) (T : SimpleGraph W) (c : W)
    {v w : V} (h : G.Adj v w) (S : Finset V) : rooted G T c v (S.erase w) → hung G T c w (insert v S) := by
  rintro ⟨i,hir,hi⟩
  refine ⟨i, hir.symm ▸ h.symm, ?_⟩
  intro u; by_cases hu : u=c
  · subst u; rw [hir]; exact ⟨mem_insert_self .., h.ne⟩
  · obtain ⟨hn,hm⟩ := mem_erase.mp (hi _ hu); exact ⟨mem_insert_of_mem hm,hn⟩

lemma rooted_glue [DecidableEq W] [Fintype W] [DecidableEq V] (G : SimpleGraph V)
    (T : SimpleGraph W) {r c : W} (D : Finset W) (hr : r ∈ Dᶜ) (hc : c ∈ D)
    (cross : ∀ {x y}, x ∈ D → y ∉ D → T.Adj x y → x=c ∧ y=r)
    (v : V) (S U : Finset V) (hSU : Disjoint S U) :
    rooted G (T.induce (Dᶜ : Finset W)) ⟨r, hr⟩ v S →
    hung G (T.induce D) ⟨c,hc⟩ v U → rooted G T r v (S ∪ U) := by
  rintro ⟨f,hfr,hf⟩ ⟨g,hgc,hg⟩
  let F (x : W) : V := if hx : x ∈ D then g ⟨x,hx⟩ else f ⟨x,mem_compl.mpr hx⟩
  have left (x : W) (hx : x ∉ D) : F x = f ⟨x,mem_compl.mpr hx⟩ := dif_neg hx
  have right (x : W) (hx : x ∈ D) : F x = g ⟨x,hx⟩ := dif_pos hx
  have separate (x : ↥D) (y : ↥(Dᶜ : Finset W)) : g x ≠ f y := by
    by_cases hy : y=⟨r,hr⟩
    · rw [hy, hfr]; exact (hg x).2
    intro he
    exact (Finset.disjoint_left.mp hSU (hf y hy)) (he ▸ (hg x).1)
  have hInj : Function.Injective F := by
    intro x y h
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
    · rw [right _ hx, right _ hy] at h; exact congrArg Subtype.val (g.injective h)
    · rw [right _ hx, left _ hy] at h; exact (separate _ _ h).elim
    · rw [left _ hx, right _ hy] at h; exact (separate _ _ h.symm).elim
    · rw [left _ hx, left _ hy] at h; exact congrArg Subtype.val (f.injective h)
  have bridge (x y : W) (hx : x ∈ D) (hy : y ∉ D) (hxy : T.Adj x y) : G.Adj (F x) (F y) := by
    obtain ⟨rfl,rfl⟩ := cross hx hy hxy
    rw [right _ hx, left _ hy, hfr]; exact hgc.symm
  have hAdj {x y : W} (hxy : T.Adj x y) : G.Adj (F x) (F y) := by
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
    · rw [right _ hx, right _ hy]; exact g.toHom.map_rel hxy
    · exact bridge _ _ hx hy hxy
    · exact (bridge _ _ hy hx hxy.symm).symm
    · rw [left _ hx, left _ hy]; exact f.toHom.map_rel hxy
  refine ⟨⟨⟨F,@hAdj⟩,hInj⟩, (left _ (mem_compl.mp hr)).trans hfr, ?_⟩
  intro x hx; change F x ∈ S ∪ U
  by_cases h : x ∈ D
  · rw [right _ h]; exact mem_union_right S (hg _).1
  · rw [left _ h]; exact mem_union_left U (hf _ fun he => hx (congrArg Subtype.val he))

section Bound
variable [Fintype V] [DecidableEq V] (L : Prefix.Law V) (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The weighted random-pool success of *actual copies*, for every pin role of every finite tree. -/
theorem root_mass {U : Type u} [Fintype U] (T : SimpleGraph U) (hT : T.IsTree) (r : U) :
    tot G - (Fintype.card U - 1 : ℚ) * (Fintype.card V : ℚ) ≤ mass L G (rooted G T r) := by
  classical
  by_cases hn : Nontrivial U
  · let : Nontrivial U := hn
    obtain ⟨c, he⟩ := hT.connected.preconnected.exists_adj_of_nontrivial r
    let D := side T r c
    have hr : r ∈ Dᶜ := mem_compl.mpr (base_notMem hT he)
    have hc : c ∈ D := tip_mem r c
    let X := T.induce (Dᶜ : Finset U); let Y := T.induce D
    let rx : ↥(Dᶜ : Finset U) := ⟨r,hr⟩; let cy : ↥D := ⟨c,hc⟩
    have hX : X.IsTree := by
      constructor
      · dsimp [X,D]; rw [← side_flip hT r c he]; exact side_connected _ _
      · exact hT.isAcyclic.induce _
    have hY : Y.IsTree := ⟨side_connected _ _,hT.isAcyclic.induce _⟩
    have hcard : Fintype.card ↥(Dᶜ : Finset U) + Fintype.card ↥D = Fintype.card U := by
      simp only [Fintype.card_coe]; exact card_compl_add_card D
    have hposx : 0 < Fintype.card ↥(Dᶜ : Finset U) := Fintype.card_pos_iff.mpr ⟨rx⟩
    have hposy : 0 < Fintype.card ↥D := Fintype.card_pos_iff.mpr ⟨cy⟩
    have h₁ := @root_mass ↥(Dᶜ : Finset U) _ X hX rx
    have h₂ := @root_mass ↥D _ Y hY cy
    have hu := unary_mass L G (rooted_mono G Y cy) (hung_mono G Y cy) (fun {_ _} h S => rooted_hang G Y cy h S)
    have hg := merge_mass L G (rooted_mono G X rx) (hung_mono G Y cy) (rooted_mono G T r)
       (rooted_glue G T D hr hc (fun hx hy hxy => side_cross hT he hx hy hxy))
    have hcast : (Fintype.card ↥(Dᶜ : Finset U):ℚ) + (Fintype.card ↥D:ℚ) = Fintype.card U := by exact_mod_cast hcard
    have hp := pin_bound (rooted G Y cy)
    change tot G - (Fintype.card ↥(Dᶜ : Finset U)-1:ℚ)*Fintype.card V ≤ mass L G (rooted G X rx) at h₁
    change tot G - (Fintype.card ↥D-1:ℚ)*Fintype.card V ≤ mass L G (rooted G Y cy) at h₂
    rw [← hcast]
    linarith only [h₁,h₂,hu,hg,hp]
  · let : Subsingleton U := not_nontrivial_iff_subsingleton.mp hn
    let : Nonempty U := ⟨r⟩
    let : Unique U := uniqueOfSubsingleton r
    have hroot (v : V) : rooted G T r v = (fun _ => True) := by
      funext S; apply propext; refine ⟨fun _ => trivial, fun _ => ?_⟩
      let i : T.Copy G := ⟨⟨fun _ => v, fun h => (h.ne (Subsingleton.elim ..)).elim⟩, fun _ _ _ => Subsingleton.elim ..⟩
      exact ⟨i,rfl,fun u hu => (hu (Subsingleton.elim ..)).elim⟩
    simp [Fintype.card_unique, mass, tot, hroot, L.ptrue]
termination_by Fintype.card U
decreasing_by
  · change Fintype.card ↥(Dᶜ : Finset U) < Fintype.card U; omega
  · change Fintype.card ↥D < Fintype.card U; omega

end Bound
end
end Erdos548.Repair

namespace Erdos548.Repair
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]

theorem contained_of_law (L : Prefix.Law V) (G : SimpleGraph V) (T : SimpleGraph W) (hT : T.IsTree)
    (hd : ((Fintype.card W : ℚ)-2)*Fintype.card V < 2*(G.edgeSet.ncard:ℚ)) : T ⊑ G := by
  classical
  by_contra hn
  let r : W := hT.connected.nonempty.some
  have h := root_mass L G T hT r
  have h0 (v : V) : rooted G T r v = (fun _ => False) := by
    funext S; apply propext; exact iff_false_intro fun ⟨i, _⟩ => hn ⟨i⟩
  simp only [tot_eq G, mass, h0, L.pfalse, mul_zero, sum_const_zero] at h
  linarith only [h,hd]
end
end Erdos548.Repair

/-! The original unrestricted theorem, in its strict and original `+1` versions.
The only ingredients used are the finite prefix law and the rooted-tree induction above. -/
namespace Erdos548.Repair
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- All finite simple hosts and finite trees, at the strict density threshold. -/
theorem contained_of_density {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (T : SimpleGraph W) (hT : T.IsTree)
    (hd : ((Fintype.card W : ℚ)-2) * Fintype.card V < 2*(G.edgeSet.ncard:ℚ)) : T ⊑ G := by
  classical
  exact contained_of_law (Prefix.law V) G T hT hd

/-- Erdős–Sós at average degree strictly greater than k−1. -/
theorem erdos_sos_strict (n k : ℕ) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n < (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) : T.IsContained G := by
  apply contained_of_density G T hT
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]; linarith only [H]

/-- Exact problem declaration, with no altered assumptions. -/
theorem erdos_548_at_spec (n k : ℕ) (_hk : k + 1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree) : T.IsContained G :=
  erdos_sos_strict n k G (by linarith only [H]) T hT

end
end Erdos548.Repair