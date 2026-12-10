import Submission.HNTop.Lunes
import Submission.HNTop.Forest
import Submission.HNTop.Grid

/-! # A clean-pair link with a cycle

Use a parity cocycle on a fine square subdivision. The triple locus is covered by
mutually separated open islands, each in a single link chart. If every chart link
were a forest, the mod-two crossing count on its edges would have a primitive.
Use that primitive for all pairs within the island; at its frontier the two
recipes agree, because there are at most two colours and each clean pair belongs
to the chart link. The square boundary has odd total parity, a contradiction.
-/

namespace HNTop

open Filter Set
open scoped Topology

private theorem weight_symm_local : ∀ a b : Fin 3, weight a b = weight b a := by decide
private theorem weight_self_local : ∀ a : Fin 3, weight a a = 0 := by decide
private theorem double_zero : ∀ a : ZMod 2, a + a = 0 := by decide
private theorem sum_pot : ∀ a b c : ZMod 2, (a+b) + (b+c) + (c+a) = 0 := by decide
private theorem tri_repeated : ∀ a b c : Fin 3, (a = b ∨ b = c ∨ a = c) →
    weight a b + weight b c + weight c a = 0 := by decide

private theorem boundary_closed : IsClosed {x | OnBoundary x} := by
  let l : Square → ℝ := fun x ↦ x.1.val
  let d : Square → ℝ := fun x ↦ x.2.val
  have hl : Continuous l := continuous_subtype_val.comp continuous_fst
  have hd : Continuous d := continuous_subtype_val.comp continuous_snd
  exact ((isClosed_eq hl continuous_const).union ((isClosed_eq hl continuous_const).union
      ((isClosed_eq hd continuous_const).union (isClosed_eq hd continuous_const))))

private theorem boundary_small {x : Square} (hx : OnBoundary x) :
    ∃ k : Fin 3, ∀ i, SideOK x i → i ≠ k := by
  rcases hx with h|h|h|h
  · exact ⟨1, fun _ hi ↦ hi.left h⟩
  · exact ⟨0, fun _ hi ↦ hi.right h⟩
  · exact ⟨2, fun _ hi ↦ hi.bottom h⟩
  · refine ⟨1, fun i hi ↦ ?_⟩
    rw [hi.top h]; decide

private theorem small_fiber_pot : ∀ k : Fin 3, ∃ B : Fin 3 → ZMod 2,
    ∀ a b, a ≠ k → b ≠ k → weight a b = B a + B b := by decide

private theorem triple_closed {I : Type*} [Finite I] (F : I → Set Square)
    (hcl : ∀ i, IsClosed (F i)) : IsClosed {x | HasTriple F x} := by
  let J := {j : I × I × I // j.1 ≠ j.2.1 ∧ j.2.1 ≠ j.2.2 ∧ j.1 ≠ j.2.2}
  let C (j : J) := F j.val.1 ∩ F j.val.2.1 ∩ F j.val.2.2
  have hset : {x : Square | HasTriple F x} = ⋃ j, C j := by
    ext x
    constructor
    · rintro ⟨a, b, c, hab, hbc, hac, ha, hb, hc⟩
      exact mem_iUnion.mpr ⟨⟨(a, b, c), hab, hbc, hac⟩, ⟨ha, hb⟩, hc⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      exact ⟨_, _, _, j.prop.1, j.prop.2.1, j.prop.2.2, hj.1.1, hj.1.2, hj.2⟩
  rw [hset]
  exact isClosed_iUnion_of_finite fun j ↦ ((hcl _).inter (hcl _)).inter (hcl _)

private theorem clean_of_not_triple {I : Type*} {F : I → Set Square} {x : Square}
    (hx : ¬HasTriple F x) {a b : I} (hab : a ≠ b) (ha : x ∈ F a) (hb : x ∈ F b) :
    IsClean F a b x := by
  refine ⟨ha, hb, fun i hi ↦ ?_⟩
  by_contra! h
  exact hx ⟨a,b,i,hab,Ne.symm h.2,Ne.symm h.1,ha,hb,hi⟩

private theorem eventually_near_closed {X I : Type*} [TopologicalSpace X] [Finite I]
    (F : I → Set X) (hcl : ∀ i, IsClosed (F i)) (z : X) :
    ∀ᶠ x in 𝓝 z, ∀ i, x ∈ F i → z ∈ F i := by
  apply eventually_all.mpr; intro i
  by_cases hi : z ∈ F i
  · exact .of_forall fun _ _ ↦ hi
  · filter_upwards [(hcl i).isOpen_compl.mem_nhds hi] with _ h h' using (h h').elim

private structure Chart {I : Type*} (F : I → Set Square) (r : Square → I → Fin 3)
    (z y : Square) : Prop where
  active : ∀ i, y ∈ F i → z ∈ F i
  labels : ∀ i, y ∈ F i → r y i = r z i
  adj : ∀ a b, a ≠ b → IsClean F a b y → (cleanLink F z).Adj a b
  bdy : OnBoundary y → OnBoundary z

private theorem exists_link_chart {I : Type*} [Finite I] (F : I → Set Square)
    (hcl : ∀ i, IsClosed (F i)) (r : Square → I → Fin 3)
    (hloc : ∀ x, ∀ᶠ y in 𝓝 x, ∀ i, y ∈ F i → r y i = r x i) (z : Square) :
    ∃ V : Set Square, IsOpen V ∧ z ∈ V ∧ ∀ y ∈ V, Chart F r z y := by
  have hlink : ∀ᶠ y in 𝓝 z, ∀ a b, a ≠ b → IsClean F a b y → (cleanLink F z).Adj a b := by
    apply eventually_all.mpr; intro a; apply eventually_all.mpr; intro b
    filter_upwards [eventually_near_closed (I := Unit)
      (fun _ ↦ closure {t | IsClean F a b t}) (fun _ ↦ isClosed_closure) z] with y hy hab h
    exact ⟨hab, hy () (subset_closure h)⟩
  have hev : ∀ᶠ y in 𝓝 z, Chart F r z y := by
    filter_upwards [hloc z, eventually_near_closed F hcl z, hlink,
      eventually_near_closed (I := Unit) (fun _ ↦ {x | OnBoundary x}) (fun _ ↦ boundary_closed) z]
      with y h₁ h₂ h₃ h₄ using ⟨h₂, h₁, h₃, h₄ ()⟩
  rcases mem_nhds_iff.mp hev with ⟨V, hV, hopen, hz⟩
  exact ⟨V, hopen, hz, fun y hy ↦ hV hy⟩

private theorem chart_potential {I : Type*} [Finite I] (F : I → Set Square)
    (r : Square → I → Fin 3) (hside : ∀ x i, x ∈ F i → SideOK x (r x i)) (z : Square)
    (hacy : ¬OnBoundary z → (cleanLink F z).IsAcyclic) :
    ∃ B : I → ZMod 2, ∀ a b, z ∈ F a → z ∈ F b →
      (a = b ∨ OnBoundary z ∨ (cleanLink F z).Adj a b) → weight (r z a) (r z b) = B a + B b := by
  classical
  by_cases hz : OnBoundary z
  · obtain ⟨k, hk⟩ := boundary_small hz
    obtain ⟨B, hB⟩ := small_fiber_pot k
    exact ⟨fun a ↦ B (r z a), fun a b ha hb _ ↦ hB _ _ (hk _ (hside _ _ ha)) (hk _ (hside _ _ hb))⟩
  · obtain ⟨B, hB⟩ := forest_weight _ (hacy hz) (r z)
    refine ⟨B, fun a b _ _ h ↦ ?_⟩
    rcases h with rfl | h | h
    · rw [weight_self_local, double_zero]
    · exact (hz h).elim
    · exact hB _ _ h

/-- A cover by small-component closed sets and a totally disconnected triple locus has
an interior cycle in its clean-link graph. -/
theorem exists_cyclic_cleanLink {I : Type*} [Finite I] (F : I → Set Square)
    (hcl : ∀ i, IsClosed (F i)) (hcover : (⋃ i, F i) = univ)
    (hcomp : ∀ i, ∀ {K : Set Square}, K ⊆ F i → IsPreconnected K → ∀ x ∈ K, ∀ y ∈ K,
      dist x y < 1) (hTd : IsTotallyDisconnected {x | HasTriple F x}) :
    ∃ z : Square, ¬OnBoundary z ∧ ¬(cleanLink F z).IsAcyclic := by
  classical
  by_contra! hac
  obtain ⟨r, hr, hr'⟩ := exists_sideLabel F hcl hcomp
  choose V hV hVz hchart using exists_link_chart F hcl r hr'
  obtain ⟨n, z, U, _hz, hU, hTU, hdisj, hsub⟩ := compact_islands _
    (triple_closed F hcl) hTd V hV (fun x _ ↦ hVz x)
  choose B hB using fun j ↦ chart_potential F r hr (z j) (hac _)
  have hcol (x : Square) : ∃ i, x ∈ F i := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  choose col hc using hcol
  let c (x : Square) := r x (col x)
  let Common (a b : Square) := ∃ j, a ∈ U j ∧ b ∈ U j
  let w (a b : Square) : ZMod 2 := if h : Common a b then
      B h.choose (col a) + B h.choose (col b) else weight (c a) (c b)
  have hwin (j : Fin n) {a b} (ha : a ∈ U j) (hb : b ∈ U j) :
      w a b = B j (col a) + B j (col b) := by
    have h : Common a b := ⟨j, ha, hb⟩
    have he : h.choose = j := by
      by_contra hn
      exact Set.disjoint_left.mp (hdisj hn) (subset_closure h.choose_spec.1) (subset_closure ha)
    simp only [w, dif_pos h, he]
  have hout {a b} (h : ¬Common a b) : w a b = weight (c a) (c b) := dif_neg h
  apply no_local_parity c (fun x ↦ hr x _ (hc x)) w
  · intro a b
    by_cases h : Common a b
    · rcases h with ⟨j, ha, hb⟩
      rw [hwin j ha hb, hwin j hb ha, add_comm]
    · have h' : ¬Common b a := fun ⟨j, hb, ha⟩ ↦ h ⟨j,ha,hb⟩
      rw [hout h, hout h', weight_symm_local]
  · intro a b ha _
    by_cases h : Common a b
    · rcases h with ⟨j, haj, hbj⟩
      have ha' := hchart _ _ (hsub j (subset_closure haj))
      have hb' := hchart _ _ (hsub j (subset_closure hbj))
      rw [hwin j haj hbj, ← hB j (col a) (col b) (ha'.active _ (hc a)) (hb'.active _ (hc b))
        (.inr (.inl (ha'.bdy ha)))]
      simp only [c, ha'.labels _ (hc a), hb'.labels _ (hc b)]
    · exact hout h
  · intro x
    by_cases hx : x ∈ ⋃ j, U j
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      refine ⟨U j, hU j, hj, fun a ha b hb d hd ↦ ?_⟩
      rw [hwin j ha hb, hwin j hb hd, hwin j hd ha]
      exact sum_pot _ _ _
    have hxT : ¬HasTriple F x := fun h ↦ hx (hTU h)
    have hev := eventually_near_closed (fun j ↦ closure (U j)) (fun _ ↦ isClosed_closure) x
    rcases mem_nhds_iff.mp (hev.and ((hV x).mem_nhds (hVz x))) with ⟨W, hW, ho, hxW⟩
    have hW0 {a} (ha : a ∈ W) : ∀ j, a ∈ U j → x ∈ closure (U j) :=
      fun j hj ↦ (hW ha).1 j (subset_closure hj)
    have hWx {a} (ha : a ∈ W) := hchart _ _ (hW ha).2
    have hact {a} (ha : a ∈ W) : x ∈ F (col a) := (hWx ha).active _ (hc a)
    have hwW {a b} (ha : a ∈ W) (hb : b ∈ W) : w a b = weight (c a) (c b) := by
      by_cases h : Common a b
      · rcases h with ⟨j, haj, hbj⟩
        have hx' := hchart _ _ (hsub j (hW0 ha j haj))
        have ha' := hchart _ _ (hsub j (subset_closure haj))
        have hb' := hchart _ _ (hsub j (subset_closure hbj))
        have hij : col a = col b ∨ OnBoundary (z j) ∨ (cleanLink F (z j)).Adj (col a) (col b) := by
          by_cases e : col a = col b
          · exact .inl e
          exact .inr (.inr (hx'.adj _ _ e (clean_of_not_triple hxT e (hact ha) (hact hb))))
        rw [hwin j haj hbj, ← hB j _ _ (ha'.active _ (hc a)) (hb'.active _ (hc b)) hij]
        simp only [c, ha'.labels _ (hc a), hb'.labels _ (hc b)]
      · exact hout h
    refine ⟨W, ho, hxW, fun a ha b hb d hd ↦ ?_⟩
    rw [hwW ha hb, hwW hb hd, hwW hd ha]
    have hrep : col a = col b ∨ col b = col d ∨ col a = col d := by
      by_contra! hn
      exact hxT ⟨col a,col b,col d,hn.1,hn.2.1,hn.2.2,hact ha,hact hb,hact hd⟩
    simp only [c, (hWx ha).labels _ (hc a), (hWx hb).labels _ (hc b), (hWx hd).labels _ (hc d)]
    apply tri_repeated
    rcases hrep with e|e|e
    · exact .inl (congrArg _ e)
    · exact .inr (.inl (congrArg _ e))
    · exact .inr (.inr (congrArg _ e))

end HNTop

namespace HNTop
open Set

/-- `a,b` are precisely the active closed colours of the point. -/
def planePair (O : Fin 5 → Set ℂ) (a b : Fin 5) (x : ℂ) : Prop :=
  x ∈ closure (O a) ∧ x ∈ closure (O b) ∧
    ∀ i, x ∈ closure (O i) → i = a ∨ i = b

/-- The link has an edge `ab` if exact double points of these two different labels approach `x`. -/
noncomputable def planeLink (O : Fin 5 → Set ℂ) (x : ℂ) : SimpleGraph (Fin 5) where
  Adj a b := a ≠ b ∧ x ∈ closure {y | planePair O a b y}
  symm.symm := by
    intro a b h
    refine ⟨Ne.symm h.1, closure_mono ?_ h.2⟩
    intro y hy
    exact ⟨hy.2.1, hy.1, fun i hi ↦ (hy.2.2 i hi).symm⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem cleanLink_le_planeLink (O : Fin 5 → Set ℂ) (z : Square) :
    cleanLink (squareColor O) z ≤ planeLink O (physical z) := by
  intro a b h
  refine ⟨h.1, ?_⟩
  have hs : {x | IsClean (squareColor O) a b x} ⊆ physical ⁻¹' {y | planePair O a b y} :=
    fun _ h ↦ h
  exact continuous_physical.closure_preimage_subset _ (closure_mono hs h.2)

/-- Any putative dense open five-colouring has a point with a cyclic link of exact double colours. -/
theorem exists_cyclic_planeLink (O : Fin 5 → Set ℂ) (hop : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hproper : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) :
    ∃ z : ℂ, ¬(planeLink O z).IsAcyclic := by
  obtain ⟨z, _, hz⟩ := exists_cyclic_cleanLink (squareColor O) (squareColor_closed O)
    (squareColor_cover O hd) (squareColor_hcomp O hop hproper) (squareColor_hT O hop hd hproper)
  exact ⟨physical z, fun h ↦ hz (.anti (cleanLink_le_planeLink O z) h)⟩

#print axioms exists_cyclic_planeLink
end HNTop
