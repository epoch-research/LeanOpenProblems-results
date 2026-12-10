import Submission.HNGeom.ConeTags
import Submission.HNGeom.RawMesh
import Submission.HNGeom.GridFinish

/-!
# Following component tags around a subordinate square mesh

Each edge is assigned one walk in its two incident charts simultaneously.
The same walk therefore occurs in both cells, without separate choices of
approximating paths. At a boundary edge we use its incident chart twice.
-/

namespace HNMeshDriver
open Set HNCones HNMesh

private theorem along_imp {α : Type*} {P Q : α → Prop} {a b : α} {l : List α}
    (f : ∀ t, P t → Q t) (h : GridFinish.Along P a l b) : GridFinish.Along Q a l b :=
  ⟨f _ h.left, fun t ht => f t (h.middle t ht), f _ h.right⟩

private theorem chain_walk {α : Type*} (G : SimpleGraph α) (a : α) (l : List α) (b : α)
    (hc : (a :: l ++ [b]).IsChain (fun t s => t=s ∨ G.Adj t s)) :
    GridFill.WalkOK G a l b := by
  induction l generalizing a with
  | nil => exact (List.isChain_cons_cons.mp hc).1
  | cons t l ih =>
    exact ⟨(List.isChain_cons_cons.mp hc).1, ih t (List.isChain_cons_cons.mp hc).2⟩

section
variable {ι T : Type*} [Fintype ι] [Fintype T] [DecidableEq T] {O : ι → Set ℂ} {Q : Set ℂ}

private theorem join (A : Tags T O Q) (hO : ∀ i, IsOpen (O i))
    (hsep : Pairwise fun i j => Disjoint (O i) (O j)) (hc : ∀ z : ℂ, ∃ i, z∈closure (O i))
    {x y : ℂ} (V : A.Chart x) (Y : A.Chart y) {W : Set ℂ}
    (ho : IsOpen W) (hp : IsPreconnected W) (hQ : W ⊆ Q) (hV : W ⊆ V.U) (hY : W ⊆ Y.U)
    {a b : T} (ha : (W ∩ A.F a).Nonempty) (hb : (W ∩ A.F b).Nonempty) :
    ∃ l : List T, GridFinish.Along (fun t => (W ∩ A.F t).Nonempty) a l b ∧
      GridParity.Carried (A.graph x) (A.active x) a l b ∧
      GridParity.Carried (A.graph y) (A.active y) a l b := by
  obtain ⟨l,hm,hl⟩ := A.edgePath hO (fun _ _ h => hsep h) hc V Y ho hp hQ hV hY ha hb
  have hmem {t : T} (ht : t ∈ ((a :: l) ++ [b]).toFinset) : (W ∩ A.F t).Nonempty := by
    simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl | h) | rfl
    · exact ha
    · exact hm _ h
    · exact hb
  refine ⟨l,⟨ha,hm,hb⟩,⟨chain_walk _ _ _ _ (hl.imp (fun _ _ h => h.imp_right And.left)), ?_⟩,
                        ⟨chain_walk _ _ _ _ (hl.imp (fun _ _ h => h.imp_right And.right)), ?_⟩⟩
  · exact fun t ht => (A.mem_active x t).mpr (V.carries t ((hmem ht).mono (inter_subset_inter_left _ hV)))
  · exact fun t ht => (A.mem_active y t).mpr (Y.carries t ((hmem ht).mono (inter_subset_inter_left _ hY)))

/-- Simultaneous per-cell bounds and a root-determined triangle parity are
incompatible with a dense open independent palette. -/
theorem no_mesh (A : Tags T O (box 12)) (D : MeshVotes.Data T) (hO : ∀ i, IsOpen (O i))
    (hfree : ∀ i, UnitFree (O i)) (hsep : Pairwise fun i j => Disjoint (O i) (O j))
    (hc : ∀ z : ℂ, ∃ i, z∈closure (O i))
    (hpos : ∀ t, ∀ z∈A.F t, dist (D.pos t) z ≤ 3/2)
    (hcard : ∀ x∈box 10, (A.active x).card ≤ 4)
    (hchord : ∀ x∈box 10, GridFill.NoChordlessFour (A.graph x) (A.active x))
    (htri : ∀ x∈box 10, ∀ {a b c : T}, a∈A.active x → b∈A.active x → c∈A.active x →
      (A.graph x).Adj a b → (A.graph x).Adj b c → (A.graph x).Adj c a → D.Tri x {a,b,c}) : False := by
  classical
  let V (x : box 10) : A.Chart x := (A.exists_chart hO hfree hc x).some
  let U (x : box 10) := (V x).U
  obtain ⟨M⟩ := HNMesh.exists_mesh U (fun x => (V x).opn)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, (V ⟨z,hz⟩).ctr⟩)
  let N := M.N
  have hn : 0 < N := M.pos
  have hit (z : ℂ) (hz : z∈box 12) : ∃ t, z∈A.F t := by
    obtain ⟨i,hi⟩ := hc z
    obtain ⟨t,_,ht⟩ := A.cover z hz i hi
    exact ⟨t,ht⟩
  have pv (i j : ℕ) : ∃ t, M.pt (min i N) (min j N) ∈ A.F t :=
    hit _ (M.tube_inBox _ (min_le_right i N) _ (min_le_right j N) (M.start _ _))
  choose v hv using pv
  have vmem (i j : ℕ) (hi : i≤N) (hj : j≤N) : M.pt i j∈A.F (v i j) := by
    simpa only [min_eq_left hi, min_eq_left hj] using hv i j
  let X (i j : ℕ) : box 10 := M.chart i j
  let C (i j : ℕ) (a : T) (l : List T) (b : T) :=
    GridParity.Carried (A.graph (X i j)) (A.active (X i j)) a l b
  let P (i j : ℕ) (a : T) := (M.tube i j ∩ A.F a).Nonempty
  let down (k : ℕ) := k-1
  let up (k : ℕ) := min k (N-1)
  have hd (n : ℕ) : down (n+1) = n := by simp [down]
  have hu {n : ℕ} (h : n<N) : up n = n := min_eq_left (by omega)
  have hhor (i j : ℕ) (hi : i<N) (hj : j≤N) : ∃ l, GridFinish.Along (P i j) (v i j) l (v (i+1) j) ∧
      C i (down j) (v i j) l (v (i+1) j) ∧ C i (up j) (v i j) l (v (i+1) j) := by
    have h1 : M.tube i j ⊆ U (X i (down j)) := by
      cases j with
      | zero => exact M.baseSub _ hi _ hn
      | succ j => exact M.northSub _ hi _ (by omega : j<N)
    have h2 : M.tube i j ⊆ U (X i (up j)) := by
      by_cases H : j<N
      · rw [hu H]; exact M.baseSub _ hi _ H
      · have e : j = (N-1)+1 := by omega
        have e' : up j = N-1 := min_eq_right (by omega)
        rw [e']; conv_lhs => rw [e]
        exact M.northSub _ hi _ (by omega : N-1<N)
    exact join A hO hsep hc (V (X i (down j))) (V (X i (up j))) (M.isOpen i j)
      (M.isConnected i j).isPreconnected (M.tube_inBox _ hi.le _ hj) h1 h2
      ⟨_, M.start i j, vmem i j hi.le hj⟩ ⟨_, M.east i j, vmem (i+1) j hi hj⟩
  have hver (i j : ℕ) (hi : i≤N) (hj : j<N) : ∃ l, GridFinish.Along (P i j) (v i j) l (v i (j+1)) ∧
      C (down i) j (v i j) l (v i (j+1)) ∧ C (up i) j (v i j) l (v i (j+1)) := by
    have h1 : M.tube i j ⊆ U (X (down i) j) := by
      cases i with
      | zero => exact M.baseSub _ hn _ hj
      | succ i => exact M.eastSub _ (by omega : i<N) _ hj
    have h2 : M.tube i j ⊆ U (X (up i) j) := by
      by_cases H : i<N
      · rw [hu H]; exact M.baseSub _ H _ hj
      · have e : i = (N-1)+1 := by omega
        have e' : up i = N-1 := min_eq_right (by omega)
        rw [e']; conv_lhs => rw [e]
        exact M.eastSub _ (by omega : N-1<N) _ hj
    exact join A hO hsep hc (V (X (down i) j)) (V (X (up i) j)) (M.isOpen i j)
      (M.isConnected i j).isPreconnected (M.tube_inBox _ hi _ hj.le) h1 h2
      ⟨_, M.start i j, vmem i j hi hj.le⟩ ⟨_, M.north i j, vmem i (j+1) hi hj⟩
  let hr (i j : ℕ) := if hij : i<N ∧ j≤N then (hhor i j hij.1 hij.2).choose else []
  let vr (i j : ℕ) := if hij : i≤N ∧ j<N then (hver i j hij.1 hij.2).choose else []
  have hr_spec {i j : ℕ} (hi : i<N) (hj : j≤N) :
      GridFinish.Along (P i j) (v i j) (hr i j) (v (i+1) j) ∧
      C i (down j) (v i j) (hr i j) (v (i+1) j) ∧ C i (up j) (v i j) (hr i j) (v (i+1) j) := by
    simpa only [hr, dif_pos (And.intro hi hj)] using (hhor i j hi hj).choose_spec
  have vr_spec {i j : ℕ} (hi : i≤N) (hj : j<N) :
      GridFinish.Along (P i j) (v i j) (vr i j) (v i (j+1)) ∧
      C (down i) j (v i j) (vr i j) (v i (j+1)) ∧ C (up i) j (v i j) (vr i j) (v i (j+1)) := by
    simpa only [vr, dif_pos (And.intro hi hj)] using (hver i j hi hj).choose_spec
  have close {i j : ℕ} {t : T} (ht : P i j t) : M.Near i j (D.pos t) := by
    obtain ⟨w, hw, ht⟩ := ht
    exact ⟨w,hw,hpos t w ht⟩
  apply GridFinish.no_grid D N hn v hr vr
  · intro i hi j hj
    refine ⟨⟨X i j, A.graph (X i j), A.active (X i j), hcard _ (X i j).2,
      hchord _ (X i j).2, htri _ (X i j).2, ?_, ?_, ?_, ?_⟩⟩
    · simpa only [hu hj] using (hr_spec hi hj.le).2.2
    · simpa only [hd] using (vr_spec (i:=i+1) hi hj).2.1
    · simpa only [hd] using (hr_spec (j:=j+1) hi hj).2.1
    · simpa only [hu hi] using (vr_spec hi.le hj).2.2
  · exact fun j hj => along_imp (fun _ ht => (HNMesh.Mesh.Near.left_re M (close ht)).trans (by norm_num))
      (vr_spec (Nat.zero_le N) hj).1
  · exact fun j hj => along_imp (fun _ ht => le_trans (by norm_num) (HNMesh.Mesh.Near.right_re M (close ht)).le)
      (vr_spec (le_refl N) hj).1
  · exact fun i hi => along_imp (fun _ ht => lt_trans (by norm_num) (HNMesh.Mesh.Near.top_im M (close ht)))
      (hr_spec hi (le_refl N)).1
  · exact fun i hi => along_imp (fun _ ht => (HNMesh.Mesh.Near.bottom_im M (close ht)).le)
      (hr_spec hi (Nat.zero_le N)).1

end
end HNMeshDriver
#print axioms HNMeshDriver.no_mesh
