import Submission.RootedBasics12
import Submission.ShadowLaws27

/-!
# Tree-side induction on components after root deletion

The supported copy rooted at `x` avoids the forbidden marker `y`. Its failure cost,
summed over darts, is at most one charge per vertex per non-root of the tree.
-/

namespace Erdos548.ShadowNative
open Finset Function SimpleGraph NativeBank RootCut ShadowGuest
universe u v
variable {W : Type v} [Fintype W] [DecidableEq W]
variable {H : SimpleGraph W} [DecidableRel H.Adj]
variable {sc : ℕ} {c : Finset W → (Finset W → Prop) → ℕ}

/-- The tree excluding its root must fit in the given palette and avoid the marker. -/
def Good (t : Rooted.{u}) (H : SimpleGraph W) (x y : W) (A : Finset W) : Prop :=
  ∃ e : t.T.Copy H, e t.root = x ∧ ∀ a, a ≠ t.root → e a ∈ A ∧ e a ≠ y

/-- One entire child tree fits, with its root adjacent to the planted vertex. -/
def Branch (t : Rooted.{u}) (H : SimpleGraph W) (x y : W) (A : Finset W) : Prop :=
  ∃ e : t.T.Copy H, H.Adj x (e t.root) ∧ ∀ a, e a ∈ A ∧ e a ≠ x ∧ e a ≠ y

omit [Fintype W] [DecidableEq W] in
lemma good_mono (t : Rooted.{u}) (H : SimpleGraph W) (x y : W) : Monotone (Good t H x y) := by
  rintro A B h ⟨e,hr,hf⟩
  exact ⟨e,hr,fun a w => ⟨h (hf a w).1,(hf a w).2⟩⟩

omit [Fintype W] [DecidableEq W] in
lemma branch_mono (t : Rooted.{u}) (H : SimpleGraph W) (x y : W) : Monotone (Branch t H x y) := by
  rintro A B h ⟨e,hr,hf⟩
  exact ⟨e,hr,fun a => ⟨h (hf a).1,(hf a).2⟩⟩

omit [Fintype W] [DecidableRel H.Adj] in
/-- First good neighbor creates the branch witness for every subsequent marker. -/
lemma extend {t : Rooted.{u}} {x y z : W} (ha : H.Adj x z) (hz : z ≠ y) {A : Finset W}
    (hy : y ∉ A) : Good t H z x A → Branch t H x y (insert z A) := by
  rintro ⟨e,he,hm⟩
  refine ⟨e,he.symm ▸ ha,fun a => ?_⟩
  by_cases hh : a=t.root
  · rw [hh,he]; exact ⟨mem_insert_self ..,ha.ne',hz⟩
  · exact ⟨mem_insert_of_mem (hm a hh).1,(hm a hh).2,fun eq => hy (eq ▸ (hm a hh).1)⟩

/-- Disjoint simultaneous occurrence on a finite set of rows. -/
def Joint {I : Type*} (s : Finset I) (F : I → Finset W → Prop) (A : Finset W) : Prop :=
  ∃ C : I → Finset W, (∀ i ∈ s, C i ⊆ A ∧ F i (C i)) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (C i) (C j)

omit [Fintype W] [DecidableEq W] in
lemma joint_mono {I : Type*} (s : Finset I) (F : I → Finset W → Prop) : Monotone (Joint s F) := by
  rintro A B h ⟨C,hw,hd⟩
  exact ⟨C,fun i hi => ⟨(hw i hi).1.trans h,(hw i hi).2⟩,hd⟩

omit [Fintype W] in
lemma add_joint {I : Type*} [DecidableEq I] {i : I} {s : Finset I} (hi : i ∉ s)
    {F : I → Finset W → Prop} {A B : Finset W} (hd : Disjoint A B) (ha : F i A)
    (hb : Joint s F B) : Joint (insert i s) F (A ∪ B) := by
  obtain ⟨C,hC,hD⟩ := hb
  let g (j : I) := if j=i then A else C j
  have e (j : I) (hj : j∈s) : g j = C j := if_neg (fun (he : j=i) => hi (he ▸ hj))
  refine ⟨g,?_,?_⟩
  · intro j hj; rcases mem_insert.mp hj with rfl|hj
    · simpa [g] using (show A ⊆ A ∪ B ∧ F j A from ⟨subset_union_left,ha⟩)
    · rw [e j hj]; exact ⟨(hC j hj).1.trans subset_union_right,(hC j hj).2⟩
  · intro j hj k hk hne
    by_cases he : j = i
    · subst j; rw [show g i = A by simp [g],e k ((mem_insert.mp hk).resolve_left hne.symm)]
      exact disjoint_of_subset_right (hC k ((mem_insert.mp hk).resolve_left hne.symm)).1 hd
    · have hjs := (mem_insert.mp hj).resolve_left he
      rw [e j hjs]
      by_cases hk' : k=i
      · subst k; rw [show g i = A by simp [g]]; exact disjoint_of_subset_left (hC j hjs).1 hd.symm
      · have hks := (mem_insert.mp hk).resolve_left hk'
        rw [e k hks]; exact hD j hjs k hks hne

lemma joint_cost {I : Type*} (L : Laws H sc c) (P : Finset W) (s : Finset I)
    (F : I → Finset W → Prop) (hF : ∀ i, Monotone (F i)) :
    c P (Joint s F) ≤ ∑ i ∈ s, c P (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : Joint ∅ F = fun _ => True := by
      funext a; apply propext; simp [Joint]
    rw [h,L.unit_cost]; simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (L.product _ _ _ _ (hF i) (joint_mono s F) (joint_mono (insert i s) F)
      (fun _ _ => add_joint hi)).trans (Nat.add_le_add_left ih _)

lemma cost_le_of_imp (L : Laws H sc c) (P : Finset W) {F K : Finset W → Prop}
    (hF : Monotone F) (hK : Monotone K) (h : ∀ A, F A → K A) : c P K ≤ c P F := by
  have he := L.product P F (fun _ => True) K hF (fun _ _ _ _ => trivial) hK
    (fun A B _ ha _ => hK subset_union_left (h A ha))
  simpa [L.unit_cost] using he

omit [Fintype W] [DecidableRel H.Adj] in
/-- Actual child witnesses with disjoint image palettes assemble into one copy. -/
lemma assemble (t : Rooted.{u}) [Fintype t.B] (x y : W) (A : Finset W)
    (hh : Joint univ (fun j => Branch (t.child j) H x y) A) : Good t H x y A := by
  classical
  obtain ⟨C,hd,hs⟩ := hh
  have he (j : t.B) : ∃ e : (t.child j).T.Copy H, H.Adj x (e (t.child j).root) ∧
      ∀ a, e a ∈ C j ∧ e a ≠ x ∧ e a ≠ y := (hd j (mem_univ j)).2
  choose em hm ha using he
  let f (v : Σ j : t.B, (t.child j).V) := em v.1 v.2
  have hf : Injective f := by
    rintro ⟨j,a⟩ ⟨k,b⟩ e
    change em j a = em k b at e
    by_cases eq : j = k
    · subst k; exact congrArg (Sigma.mk j) ((em j).injective e)
    · exact (Finset.disjoint_left.mp (hs j (mem_univ _) k (mem_univ _) eq)
        (ha j a).1 (e ▸ (ha k b).1)).elim
  let g : (Σ j : t.B, (t.child j).V) ↪ {v : W // v ≠ x} :=
    ⟨fun z => ⟨f z,(ha z.1 z.2).2.1⟩,fun _ _ e => hf (congrArg Subtype.val e)⟩
  let part : (Σ j : t.B, (t.child j).V) ≃ t.nonroot :=
    Equiv.sigmaFiberEquiv (cut t.T t.root).connectedComponentMk
  let sub := part.symm.toEmbedding.trans g
  let whole := (Equiv.optionSubtypeNe t.root).symm.toEmbedding.trans
    (sub.optionMap.trans (Equiv.optionSubtypeNe x).toEmbedding)
  have er : whole t.root = x := by simp [whole]
  have es (z : t.nonroot) : whole z.1 = (sub z).1 := by
    simp [whole,Equiv.optionSubtypeNe_symm_of_ne z.2]
  have ec (j : t.B) (z : (t.child j).V) : whole z.val.val = em j z := by
    rw [es z.val]
    have eq : part.symm z.val = ⟨j,z⟩ := part.symm_apply_eq.mpr rfl
    change (g (part.symm z.val)).val = _; rw [eq]; rfl
  have hrt (v : t.V) (h : t.T.Adj t.root v) : H.Adj (whole t.root) (whole v) := by
    let z : t.nonroot := ⟨v,h.ne'⟩
    let j := (cut t.T t.root).connectedComponentMk z
    let w : j := ⟨z,rfl⟩
    have ew : w = (t.child j).root := eq_gate_of_adj t.tree t.root w h
    rw [er,show whole v = em j w from ec j w,ew]; exact hm j
  have hmap {u v : t.V} (h : t.T.Adj u v) : H.Adj (whole u) (whole v) := by
    by_cases hu : u = t.root
    · subst u; exact hrt v h
    by_cases hv : v = t.root
    · subst v; exact (hrt u h.symm).symm
    let a : t.nonroot := ⟨u,hu⟩; let b : t.nonroot := ⟨v,hv⟩
    let j := (cut t.T t.root).connectedComponentMk a
    let s : j := ⟨a,rfl⟩
    let z : j := ⟨b,ConnectedComponent.connectedComponentMk_eq_of_adj
      (show (cut t.T t.root).Adj b a from h.symm)⟩
    rw [show whole u = em j s from ec j s,show whole v = em j z from ec j z]
    exact (em j).toHom.map_rel' (show (t.child j).T.Adj s z from h)
  refine ⟨⟨⟨whole,@hmap⟩,whole.injective⟩,er,fun a h => ?_⟩
  let z : t.nonroot := ⟨a,h⟩
  let j := (cut t.T t.root).connectedComponentMk z
  let w : j := ⟨z,rfl⟩
  change whole a ∈ A ∧ whole a ≠ y
  rw [show whole a = em j w from ec j w]
  exact ⟨(hd j (mem_univ _)).1 (ha j w).1,(ha j w).2.2⟩

/-- Raw dart mass of a family. -/
noncomputable def mass (H : SimpleGraph W) [DecidableRel H.Adj]
    (c : Finset W → (Finset W → Prop) → ℕ) (F : W → W → Finset W → Prop) : ℕ :=
  ∑ x, ∑ y ∈ H.neighborFinset x, c (pal x y) (F x y)

lemma pal_swap (x y : W) : pal x y = pal y x := by
  ext z; simp [pal, and_comm]

omit [DecidableEq W] in
lemma dart_swap (H : SimpleGraph W) [DecidableRel H.Adj] (g : W → W → ℕ) :
    ∑ x, ∑ y ∈ H.neighborFinset x, g x y = ∑ x, ∑ y ∈ H.neighborFinset x, g y x := by
  simp only [H.neighborFinset_eq_filter,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _
  simp only [H.adj_comm x y]

lemma branch_bound (L : Laws H sc c) (t : Rooted.{u}) :
    mass H c (Branch t H) ≤ Fintype.card W * sc + mass H c (Good t H) := by
  unfold mass
  calc
    _ ≤ ∑ x : W, (sc + ∑ z ∈ H.neighborFinset x, c (pal x z) (Good t H z x)) := by
      apply sum_le_sum; intro x _
      exact L.transfer x _ _ (fun z => good_mono t H z x) (branch_mono t H x)
        (fun z hz y _ hne A _ hy => extend ((H.mem_neighborFinset ..).mp hz) hne hy)
    _ = Fintype.card W * sc + ∑ x : W, ∑ z ∈ H.neighborFinset x, c (pal x z) (Good t H z x) := by
      simp [sum_add_distrib]
    _ = _ := by
      congr 1; rw [dart_swap H (fun x z => c (pal x z) (Good t H z x))]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
      rw [pal_swap y x]

lemma total_branches (t : Rooted.{u}) [Fintype t.B] :
    ∑ j : t.B, ((t.child j).m + 1) = t.m := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr t.slots

lemma child_lt (t : Rooted.{u}) (j : t.B) : (t.child j).m < t.m := by
  classical
  let _ := Fintype.ofFinite t.B
  rw [← total_branches t]
  exact Finset.single_le_sum_of_canonicallyOrdered (f := fun k : t.B => (t.child k).m+1) (mem_univ j)

/-- Actual rooted forests of children add at the level of costs. -/
lemma sum_child_mass (L : Laws H sc c) (t : Rooted.{u}) [Fintype t.B] :
    mass H c (Good t H) ≤ ∑ j : t.B, mass H c (Branch (t.child j) H) := by
  unfold mass
  calc
    _ ≤ ∑ x, ∑ y ∈ H.neighborFinset x, ∑ j : t.B, c (pal x y) (Branch (t.child j) H x y) := by
      apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
      refine (cost_le_of_imp L (pal x y) (joint_mono univ _) (good_mono t H x y)
        (fun A h => assemble t x y A h)).trans ?_
      exact joint_cost L _ _ _ (fun j => branch_mono _ _ _ _)
    _ = _ := by
      rw [sum_comm (t := univ) (s := univ) (f := fun j x =>
        ∑ y ∈ H.neighborFinset x, c (pal x y) (Branch (t.child j) H x y))]
      apply sum_congr rfl; intro x _; exact sum_comm

/-- One charge per host vertex per nonroot role. This is the rooted-tree induction,
independent of any chosen edge-induction grammar. -/
theorem rooted_cost (L : Laws H sc c) (t : Rooted.{u}) :
    mass H c (Good t H) ≤ t.m * (Fintype.card W * sc) := by
  classical
  let _ := Fintype.ofFinite t.B
  refine (sum_child_mass L t).trans ?_
  calc
    _ ≤ ∑ j : t.B, ((t.child j).m+1) * (Fintype.card W * sc) := by
      apply sum_le_sum; intro j _
      refine (branch_bound L (t.child j)).trans ?_
      have ih := rooted_cost L (t.child j)
      rw [Nat.add_mul,one_mul,add_comm _ (Fintype.card W * sc)]
      exact Nat.add_le_add_left ih _
    _ = _ := by rw [← sum_mul,total_branches t]
termination_by t.m
decreasing_by exact child_lt _ _

/-- At a leaf, all vertices other than the leaf lie in its unique branch. -/
lemma leaf_branch (t : Rooted.{u}) (h : ∃! v, t.T.Adj t.root v) : ∃ j : t.B, ∀ k, k = j := by
  classical
  obtain ⟨v,hv,hu⟩ := h
  let a : t.nonroot := ⟨v,hv.ne'⟩
  let π := (cut t.T t.root).connectedComponentMk
  refine ⟨π a, fun k => ?_⟩
  let b := gate t.tree t.root k
  have he : b.val.val = v := hu _ (gate_adj t.tree t.root k)
  have h0 : b.val = a := Subtype.ext he
  exact b.2.symm.trans (congrArg π h0)

omit [DecidableRel H.Adj] in
lemma grow_leaf (t : Rooted.{u}) [Fintype t.B] (j : t.B) (uniq : ∀ k, k = j)
    {x y : W} (hxy : H.Adj x y) {A : Finset W} (h : Good (t.child j) H x y A) : t.T.IsContained H := by
  obtain ⟨e,hr,hw⟩ := h
  have he : Branch (t.child j) H y y univ := by
    refine ⟨e,hr.symm ▸ hxy.symm,fun a => ?_⟩
    have ha : e a ≠ y := by
      by_cases eq : a = (t.child j).root
      · rw [eq,hr]; exact hxy.ne
      · exact (hw a eq).2
    exact ⟨mem_univ _,ha,ha⟩
  have hall : Joint univ (fun k => Branch (t.child k) H y y) univ := by
    refine ⟨fun _ => univ, ?_, ?_⟩
    · intro k _; rw [uniq k]; exact ⟨Subset.rfl,he⟩
    · intro k _ b _ hn; exact (hn ((uniq k).trans (uniq b).symm)).elim
  obtain ⟨g,_,_⟩ := assemble t y y univ hall
  exact ⟨g⟩

/-- Failed full containment forces the usual unscaled extremal edge inequality. -/
theorem extremal (L : Laws H sc c) (hsc : 0 < sc) (t : Rooted.{u})
    (h : ∃! v, t.T.Adj t.root v) (hbad : ¬t.T.IsContained H) :
    2 * H.edgeFinset.card ≤ (t.m - 1) * Fintype.card W := by
  classical
  let _ := Fintype.ofFinite t.B
  obtain ⟨j,hj⟩ := leaf_branch t h
  have hu : (univ : Finset t.B) = {j} := eq_singleton_iff_unique_mem.mpr ⟨mem_univ _,fun k _ => hj k⟩
  have hc := total_branches t
  rw [hu,sum_singleton] at hc
  let s := t.child j
  have hm (x y : W) (hxy : H.Adj x y) : Good s H x y = fun _ => False := by
    funext A; apply propext; simp only [iff_false]
    exact fun h => hbad (grow_leaf t j hj hxy h)
  have he : 2 * H.edgeFinset.card * sc = mass H c (Good s H) := by
    unfold mass
    rw [← H.sum_degrees_eq_twice_card_edges,sum_mul]
    apply sum_congr rfl; intro x _
    calc
      H.degree x * sc = ∑ _ ∈ H.neighborFinset x, sc := by simp
      _ = _ := by
        apply sum_congr rfl; intro y hy
        have hxy := (H.mem_neighborFinset x y).mp hy
        rw [hm x y hxy,L.empty_cost x y hxy]
  have hineq := rooted_cost L s
  rw [← he,← Nat.mul_assoc] at hineq
  have eq : t.m - 1 = s.m := by dsimp [s]; omega
  rw [eq]; exact Nat.le_of_mul_le_mul_right hineq hsc

/-- Direct endpoint in exactly the finite parameters of the problem. -/
theorem native_spec (n k : ℕ) (hk : k + 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree)
    {scale : ℕ} {cost : Finset (Fin n) → (Finset (Fin n) → Prop) → ℕ}
    (hs : 0 < scale) (L : Laws G scale cost) : T.IsContained G := by
  classical
  cases k with
  | zero =>
    let _ : Subsingleton (Fin (0+1)) := (inferInstance : Subsingleton (Fin 1))
    let f (_ : Fin (0+1)) : Fin n := ⟨0,by omega⟩
    exact ⟨⟨⟨f,fun {u v} e => (e.ne (Subsingleton.elim u v)).elim⟩,
      fun u v _ => Subsingleton.elim u v⟩⟩
  | succ k =>
    obtain ⟨v,hv⟩ := hT.exists_vert_degree_one_of_nontrivial
    let t : Rooted := ⟨_,T,hT,v⟩
    by_contra bad
    have hi := extremal L hs t (degree_eq_one_iff_existsUnique_adj.mp hv) bad
    have hcard := Fintype.card_congr (show Fin (t.m+1) ≃ Fin (k+1+1) from t.label)
    simp only [Fintype.card_fin] at hi hcard
    have hm : t.m - 1 = k := by omega
    have ee : G.edgeFinset.card = G.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    rw [hm,ee] at hi
    have hir : (2:ℚ) * G.edgeSet.ncard ≤ (k:ℚ)*n := by exact_mod_cast hi
    push_cast at H; nlinarith

end Erdos548.ShadowNative
