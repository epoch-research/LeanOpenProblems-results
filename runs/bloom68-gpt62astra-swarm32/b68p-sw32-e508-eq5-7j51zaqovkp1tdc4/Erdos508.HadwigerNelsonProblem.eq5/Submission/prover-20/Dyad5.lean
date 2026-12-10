import Mathlib

/-! # Connectivity of exact-dyad links

For a finite regular-closed cover of a metric space by closures of disjoint open
hues, define the graph at `p` using only pairs whose *exact* dyad accumulates at
`p`. Thus membership in several closed supports by itself does not create a clique.
If deleting the triple locus leaves every small ball about `p` preconnected,
all active labels are joined in this graph. -/

open Set Filter Topology Metric SimpleGraph
open scoped Function

namespace Dyad5

variable {ι X : Type*} [TopologicalSpace X]

/-- Nerve connectivity in the form needed for finite piece and hue graphs. -/
theorem reachable_of_closed_cover [Finite ι] (F : ι → Set X) (hF : ∀ i, IsClosed (F i))
    (G : SimpleGraph ι) {W : Set X} (hW : IsPreconnected W)
    (hcov : ∀ x ∈ W, ∃ i, x ∈ F i)
    (hadj : ∀ i j, i ≠ j → (W ∩ (F i ∩ F j)).Nonempty → G.Adj i j) {a b : ι}
    (ha : (W ∩ F a).Nonempty) (hb : (W ∩ F b).Nonempty) : G.Reachable a b := by
  classical
  by_contra! hn
  let L : Set X := ⋃ i : {i // G.Reachable a i}, F i
  let R : Set X := ⋃ i : {i // ¬G.Reachable a i}, F i
  have hL : IsClosed L := isClosed_iUnion_of_finite fun i => hF i
  have hR : IsClosed R := isClosed_iUnion_of_finite fun i => hF i
  have h : W ⊆ L ∪ R := by
    intro x hx
    obtain ⟨i,hi⟩ := hcov _ hx
    by_cases h : G.Reachable a i
    · exact .inl (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
    · exact .inr (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩)
  obtain ⟨x,xw,xa⟩ := ha
  obtain ⟨y,yw,yb⟩ := hb
  obtain ⟨z,zw,zl,zr⟩ := isPreconnected_closed_iff.mp hW L R hL hR h
    ⟨x,xw,mem_iUnion.mpr ⟨⟨a,Reachable.refl _⟩,xa⟩⟩ ⟨y,yw,mem_iUnion.mpr ⟨⟨b,hn⟩,yb⟩⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp zl
  obtain ⟨j,hj⟩ := mem_iUnion.mp zr
  have hd : i.val ≠ j.val := by
    intro e
    exact j.2 (e ▸ i.2)
  exact j.2 (i.2.trans (hadj i j hd ⟨z,zw,hi,hj⟩).reachable)

/-- Local upper semicontinuity of all membership bits in a finite closed family. -/
theorem active_usc [Finite ι] (F : ι → Set X) (hF : ∀ i, IsClosed (F i)) (p : X) :
    ∀ᶠ q in 𝓝 p, ∀ i, q ∈ F i → p ∈ F i := by
  apply eventually_all.mpr
  intro i
  by_cases hi : p ∈ F i
  · exact .of_forall fun _ _ => hi
  · filter_upwards [(hF i).isOpen_compl.mem_nhds hi] with q hq hqi using (hq hqi).elim

/-- Points where exactly the two distinct labels `i`, `j` meet (the distinctness is
imposed separately by `Gamma`). -/
def exactPair (F : ι → Set X) (i j : ι) : Set X :=
  {q | q ∈ F i ∧ q ∈ F j ∧ ∀ k, q ∈ F k → k = i ∨ k = j}

omit [TopologicalSpace X] in
theorem pair_comm (F : ι → Set X) (i j : ι) : exactPair F i j = exactPair F j i := by
  ext x
  change (_ ∧ _ ∧ ∀ _, _ → _ ∨ _) ↔ (_ ∧ _ ∧ ∀ _, _ → _ ∨ _)
  constructor <;> rintro ⟨a,b,h⟩ <;> exact ⟨b,a,fun _ he => (h _ he).symm⟩

/-- A graph on the ambient finite hue type. Vertices not active at `p` are isolated. -/
def Gamma (F : ι → Set X) (p : X) : SimpleGraph ι where
  Adj a b := a ≠ b ∧ p ∈ closure (exactPair F a b)
  symm := ⟨fun a b h => ⟨h.1.symm,by simpa only [pair_comm F b a] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem gamma_adj (F : ι → Set X) (p : X) (a b : ι) :
    (Gamma F p).Adj a b ↔ a ≠ b ∧ p ∈ closure (exactPair F a b) := Iff.rfl

theorem gamma_active {F : ι → Set X} (hc : ∀ i, IsClosed (F i)) {p : X} {i j : ι}
    (h : (Gamma F p).Adj i j) : p ∈ F i ∩ F j :=
  closure_minimal (fun _ hy => ⟨hy.1,hy.2.1⟩ : exactPair F i j ⊆ F i ∩ F j)
    ((hc i).inter (hc j)) h.2

/-- Simultaneous upper semicontinuity of vertices and *exact dyad* graph edges. -/
theorem gamma_usc [Finite ι] (F : ι → Set X) (hc : ∀ i, IsClosed (F i)) (p : X) :
    ∀ᶠ q in 𝓝 p, (∀ i, q ∈ F i → p ∈ F i) ∧ Gamma F q ≤ Gamma F p := by
  have h := active_usc (fun u : ι × ι => closure (exactPair F u.1 u.2)) (fun _ => isClosed_closure) p
  filter_upwards [active_usc F hc p,h] with q hv he
  exact ⟨hv,fun i j h => ⟨h.1,he (i,j) h.2⟩⟩

/-- If the center has adjacent active labels elsewhere connected by disk paths outside `T`,
they are joined by actual limiting dyads. Stated with local hypotheses so it works for
compact pieces near interior points of a padded window as well. -/
theorem local_link_reaches {Y : Type*} [PseudoMetricSpace Y] [Finite ι] (F : ι → Set Y)
    (hc : ∀ i, IsClosed (F i)) (p : Y) (T : Set Y)
    (hnsep : ∀ r > 0, IsPreconnected (ball p r \ T))
    (hcover : ∀ᶠ q in 𝓝 p, q ∉ T → ∃ i, q ∈ F i)
    (hdyad : ∀ᶠ q in 𝓝 p, q ∉ T → ∀ i j, i ≠ j → q ∈ F i → q ∈ F j → q ∈ exactPair F i j)
    (hnear : ∀ i, p ∈ F i → p ∈ closure (F i \ T))
    {a b : ι} (ha : p ∈ F a) (hb : p ∈ F b) : (Gamma F p).Reachable a b := by
  obtain ⟨r,hr,husc⟩ := eventually_nhds_iff_ball.mp ((gamma_usc F hc p).and (hcover.and hdyad))
  have hits (i : ι) (hi : p ∈ F i) : ((ball p r \ T) ∩ F i).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := mem_closure_iff.mp (hnear _ hi) r hr
    exact ⟨x, ⟨(mem_ball'.mpr hx'),hx.2⟩,hx.1⟩
  apply reachable_of_closed_cover F hc _ (hnsep r hr) (fun q hq => (husc q hq.1).2.1 hq.2) _ (hits _ ha) (hits _ hb)
  rintro i j hij ⟨x,hx,hi,hj⟩
  exact (husc x hx.1).1.2 ⟨hij, subset_closure ((husc x hx.1).2.2 hx.2 i j hij hi hj)⟩

/-- Triple locus in existential notation. This is definitionally `Triple5.tripleSet`. -/
def triple (F : ι → Set X) : Set X :=
  {x | ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x ∈ F a ∧ x ∈ F b ∧ x ∈ F c}

omit [TopologicalSpace X] in
theorem pair_off_triple {F : ι → Set X} {q : X} (hn : q ∉ triple F) {i j : ι}
    (hij : i ≠ j) (hi : q ∈ F i) (hj : q ∈ F j) : q ∈ exactPair F i j := by
  refine ⟨hi,hj,fun k hk => ?_⟩
  by_contra! h
  exact hn ⟨i,j,k,hij,Ne.symm h.1,Ne.symm h.2,hi,hj,hk⟩

theorem dense_link_reaches {Y : Type*} [PseudoMetricSpace Y] [Finite ι]
    (O : ι → Set Y) (ho : ∀ i, IsOpen (O i)) (hd : Pairwise (Disjoint on O))
    (hcov : ∀ q, ∃ i, q ∈ closure (O i)) (p : Y)
    (hnsep : ∀ r > 0, IsPreconnected (ball p r \ triple (fun i => closure (O i))))
    {a b : ι} (ha : p ∈ closure (O a)) (hb : p ∈ closure (O b)) :
    (Gamma (fun i => closure (O i)) p).Reachable a b := by
  apply local_link_reaches (fun i => closure (O i)) (fun _ => isClosed_closure) p _ hnsep
    (.of_forall fun q _ => hcov q) (.of_forall fun _ hq _ _ hne hi hj => pair_off_triple hq hne hi hj) _ ha hb
  intro i hi
  apply closure_mono _ hi
  rintro q hq
  refine ⟨subset_closure hq,?_⟩
  rintro ⟨a,b,c,hab,hac,hbc,h1,h2,h3⟩
  by_cases ia : a = i
  · have ihb : b ≠ i := fun e => hab (ia.trans e.symm)
    exact Set.disjoint_left.mp ((hd ihb).closure_left (ho i)) h2 hq
  · exact Set.disjoint_left.mp ((hd ia).closure_left (ho i)) h1 hq

/-- Reachability lifts to the active induced graph when every nontrivial edge has active endpoints. -/
theorem induce_reaches (G : SimpleGraph ι) {S : Set ι} (hS : ∀ ⦃i j⦄, G.Adj i j → i ∈ S)
    {a b : S} (h : G.Reachable a.val b.val) : (G.induce S).Reachable a b := by
  classical
  let ret (i : ι) : S := if h : i ∈ S then ⟨_,h⟩ else a
  let f : G →g G.induce S :=
    { toFun := ret
      map_rel' := by
        intro i j hij
        change G.Adj (ret i).val (ret j).val
        simpa [ret,hS hij,hS hij.symm] using hij }
  have hh := h.map f
  change (G.induce S).Reachable (ret a.val) (ret b.val) at hh
  simpa only [ret,dif_pos a.2,dif_pos b.2,Subtype.coe_eta] using hh

/-- At a full-rank center the link on all labels is connected. -/
theorem connected_of_active_all {Y : Type*} (F : ι → Set Y) (p : Y) (G : SimpleGraph ι)
    [Nonempty ι] (ha : ∀ i, p ∈ F i) (h : ∀ i j, p ∈ F i → p ∈ F j → G.Reachable i j) :
    G.Connected := ⟨fun i j => h i j (ha i) (ha j)⟩

/-- Connectedness on active labels at *any* center. -/
theorem active_induce_connected (F : ι → Set X) (hc : ∀ i, IsClosed (F i)) (p : X)
    (hcov : ∃ i, p ∈ F i) (h : ∀ i j, p ∈ F i → p ∈ F j → (Gamma F p).Reachable i j) :
    ((Gamma F p).induce {i | p ∈ F i}).Connected := by
  obtain ⟨i,hi⟩ := hcov
  have : Nonempty {i | p ∈ F i} := ⟨⟨i,hi⟩⟩
  refine ⟨fun a b => ?_⟩
  exact induce_reaches (Gamma F p) (fun _ _ e => (gamma_active hc e).1) (h _ _ a.2 b.2)

end Dyad5

#print axioms Dyad5.dense_link_reaches
