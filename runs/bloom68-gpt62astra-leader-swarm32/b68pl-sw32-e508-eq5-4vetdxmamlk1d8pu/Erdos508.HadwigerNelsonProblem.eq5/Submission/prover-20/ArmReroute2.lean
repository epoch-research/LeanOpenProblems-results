import Submission.ForestPatch
import Submission.ArmExtend15
import Submission.ArmCut21
import Submission.ArmGraph17

/-! Rerouting isolated exceptional points. Each absent continuum edge can be
cut in its own physical neighborhood. These neighborhoods need not coincide. -/
namespace HN.ArmReroute
noncomputable section
open Set Filter Metric
open scoped Topology
open HN.ForestFill (Δ Carried)
open HN.ForestPatch (mask)
variable {X V I : Type*} [MetricSpace X] [Fintype V]

theorem Arm.mono {S S' : Set X} {x : X} (h : Arm S x) (hs : S ⊆ S') : Arm S' x := by
  obtain ⟨A,hA,ha,hx,hn,h⟩ := h
  exact ⟨A,hA,ha,hx,hn,h.trans hs⟩

private abbrev E (V : Type*) := {e : Finset V // e.card ≤ 2}

omit [Fintype V] in
private lemma face_pair_eq [DecidableEq V] {e : E V} {i j : V} (hij : i ≠ j)
    (hi : i ∈ e.val) (hj : j ∈ e.val) : e.val = {i,j} := by
  apply Eq.symm <| Finset.eq_of_subset_of_card_le (s:={i,j}) (t:=e.val) ?_ ?_
  · exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
  · simpa [hij] using e.prop

private lemma zone (F : V → Set X) (hF : ∀ i, IsClosed (F i)) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ ball x ε ∧ ∀ y ∈ W, mask F y ⊆ mask F x := by
  classical
  have hev : ∀ᶠ y in 𝓝 x, mask F y ⊆ mask F x := by
    change ∀ᶠ y in 𝓝 x, ∀ i, y ∈ F i → x ∈ F i
    apply eventually_all.mpr; intro i
    by_cases h : x ∈ F i
    · exact Eventually.of_forall (fun _ _ => h)
    · filter_upwards [(hF i).isOpen_compl.mem_nhds h] with y hy hy'
      exact (hy hy').elim
  obtain ⟨W,hs,hW,hx⟩ := _root_.mem_nhds_iff.mp ((show ∀ᶠ y in 𝓝 x, y ∈ ball x ε from Metric.ball_mem_nhds x hε).and hev)
  exact ⟨W,hW,hx,fun y hy => (hs hy).1,fun y hy => (hs hy).2⟩

variable [Finite I] [CompactSpace X]

private structure Zones (F : V → Set X) (p : I → X) (ε : ℝ) where
  W : I → Set X
  U : I → E V → Set X
  O : I → Set X
  closedW : ∀ i, IsClosed (W i)
  openU : ∀ i e, IsOpen (U i e)
  openO : ∀ i, IsOpen (O i)
  center : ∀ i, p i ∈ O i
  OinU : ∀ i e, closure (O i) ⊆ U i e
  UinW : ∀ i e, closure (U i e) ⊆ W i
  disjs : Pairwise fun i j => Disjoint (W i) (W j)
  near : ∀ i, W i ⊆ ball (p i) ε
  faces : ∀ i x, x ∈ W i → mask F x ⊆ mask F (p i)
  front : ∀ i e x, x ∈ frontier (U i e) → (∀ j ∈ e.val, x ∈ F j) →
    ∀ a ∈ e.val, ∀ b ∈ e.val, a ≠ b → (armGraph F (p i)).Adj a b

omit [CompactSpace X] in
private lemma zones_exist (F : V → Set X) (hF : ∀ i, IsClosed (F i)) (p : I → X)
    (hi : Function.Injective p) {ε : ℝ} (hε : 0 < ε)
    (cut : ∀ (S : Set X), IsClosed S → ∀ (x : X) (W : Set X), IsOpen W → x ∈ W →
      ¬ Arm S x → ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ closure O ⊆ W ∧ Disjoint (frontier O) S) :
    Nonempty (Zones F p ε) := by
  classical
  choose Z hZ hctr hZball hface using fun i : I => zone F hF (p i) hε
  obtain ⟨r,hr,hc,hd⟩ := HN.Dust.disjoint_uniform_thickening (C:=fun i => ({p i} : Set X))
    (fun _ => isCompact_singleton) (fun i j hij => Set.disjoint_singleton.mpr (hi.ne hij))
    hZ (fun i => singleton_subset_iff.mpr (hctr i))
  let W (i : I) := cthickening r {p i}
  let S (i : I) := thickening r {p i}
  have hp (i : I) : p i ∈ S i := self_subset_thickening hr _ (mem_singleton _)
  have hu (i : I) (e : E V) : ∃ U : Set X, IsOpen U ∧ p i ∈ U ∧ closure U ⊆ W i ∧
      ∀ x ∈ frontier U, (∀ j ∈ e.val, x ∈ F j) → ∀ a ∈ e.val, ∀ b ∈ e.val, a ≠ b →
          (armGraph F (p i)).Adj a b := by
    let A : Set X := ⋂ v ∈ e.val, F v
    by_cases h : Arm A (p i)
    · obtain ⟨U,hU,hp',hu'⟩ := normal_exists_closure_subset (s:=({p i}:Set X)) isClosed_singleton
        (t:=S i) isOpen_thickening (singleton_subset_iff.mpr (hp i))
      refine ⟨U,hU,hp' (mem_singleton _),hu'.trans (thickening_subset_cthickening _ _),?_⟩
      intro x _ _ a ha b hb hab
      exact ⟨hab,h.mono (subset_inter (iInter₂_subset a ha) (iInter₂_subset b hb))⟩
    · obtain ⟨U,hU,hp',hu',hh⟩ := cut A (isClosed_iInter fun i => isClosed_iInter fun _ => hF i) (p i) (S i)
        isOpen_thickening (hp i) h
      exact ⟨U,hU,hp',hu'.trans (thickening_subset_cthickening _ _),fun x hx hm =>
        (Set.disjoint_left.mp hh hx (mem_iInter₂.mpr hm)).elim⟩
  choose U hU hpU hUW hfr using hu
  choose O hO hpO hOU using fun i : I => normal_exists_closure_subset (s:={p i})
    isClosed_singleton (t:=⋂ e, U i e) (isOpen_iInter_of_finite (hU i))
    (singleton_subset_iff.mpr (mem_iInter.mpr (hpU i)))
  exact ⟨⟨W,U,O,fun _ => isClosed_cthickening,hU,hO,fun i => hpO _ (mem_singleton _),
    fun i e => (hOU _).trans (iInter_subset _ e),hUW,hd,fun i => (hc i).trans (hZball i),
    fun i x hx => hface i x (hc i hx),hfr⟩⟩

omit [CompactSpace X] in
private lemma paste {J Y : Type*} [Finite J] [TopologicalSpace Y]
    (A : J → Set X) (hA : ∀ i, IsClosed (A i)) (hc : ∀ x, ∃ i, x ∈ A i)
    (f : J → X → Y) (hf : ∀ i, Continuous (f i))
    (he : ∀ i j x, x ∈ A i → x ∈ A j → f i x = f j x) :
    ∃ g : X → Y, Continuous g ∧ ∀ i x, x ∈ A i → g x = f i x := by
  choose i hi using hc
  let g (x : X) := f (i x) x
  have hg (j : J) (x : X) (hx : x ∈ A j) : g x = f j x := he _ _ _ (hi x) hx
  refine ⟨g,?_,hg⟩
  rw [continuous_iff_isClosed]
  intro C hC
  have heq : g ⁻¹' C = ⋃ a, A a ∩ (f a ⁻¹' C) := by
    ext x; constructor
    · intro hx; exact mem_iUnion.mpr ⟨i x,hi x,hx⟩
    · intro hx; obtain ⟨a,ha,ha'⟩ := mem_iUnion.mp hx
      change g x ∈ C; rw [hg a x ha]; exact ha'
  rw [heq]; exact isClosed_iUnion_of_finite (fun a => (hA _).inter (hC.preimage (hf _)))

/-- If the proper two-tag partition exists away from finitely many exceptional points,
acyclicity of the actual continuum-edge graph at each exceptional point suffices
to obtain it on the whole compact space. -/
theorem globalize [Nonempty V] (F : V → Set X) (hF : ∀ i, IsClosed (F i))
    (hc : ∀ x, ∃ i, x ∈ F i) (p : I → X) (hi : Function.Injective p)
    (hArm : ∀ i, (armGraph F (p i)).IsAcyclic)
    (safe : ∀ K : Set X, IsClosed K → (∀ i, p i ∉ K) → ∀ δ > 0, ∃ ω : K → Δ V,
      Continuous ω ∧ (∀ x, ∃ a b : V, ∀ j, ω x j ≠ 0 → j = a ∨ j = b) ∧
      ∀ x j, ω x j ≠ 0 → x.val ∈ thickening δ (F j))
    (ε : ℝ) (hε : 0 < ε) : ∃ f : X → Δ V, Continuous f ∧
      (∀ x, ∃ a b : V, ∀ j, f x j ≠ 0 → j = a ∨ j = b) ∧
      ∀ x j, f x j ≠ 0 → x ∈ thickening ε (F j) := by
  classical
  obtain ⟨Z⟩ := zones_exist F hF p hi hε cut
  let K : Set X := (⋃ i, Z.O i)ᶜ
  have hK : IsClosed K := (isOpen_iUnion Z.openO).isClosed_compl
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < ε ∧
      (∀ i x, x ∈ Z.W i → ∃ y ∈ Z.W i, ∀ j, x ∈ thickening δ (F j) → y ∈ F j) ∧
      ∀ i e x, x ∈ frontier (Z.U i e) → ∃ y ∈ frontier (Z.U i e),
        ∀ j, x ∈ thickening δ (F j) → y ∈ F j :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
      (((eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds).and
      ((eventually_all.mpr fun i => HN.ForestPatch.uniform_cap (Z.closedW i).isCompact F hF).and
       (eventually_all.mpr fun i => eventually_all.mpr fun e =>
        HN.ForestPatch.uniform_cap (C:=frontier (Z.U i e)) isClosed_frontier.isCompact F hF)))
  obtain ⟨δ,hδ,hδε,hδW,hδfr⟩ := hev.exists
  obtain ⟨ω,hω,hw,hωnear⟩ := safe K hK (fun i h => h (mem_iUnion.mpr ⟨i,Z.center _⟩)) δ hδ
  obtain ⟨g,hg,hge⟩ := extend K hK ω hω
  have gtwo (x : X) (hx : x ∈ K) : ∃ a b : V, ∀ j, g x j ≠ 0 → j=a ∨ j=b := by
    rw [show g x = ω ⟨x,hx⟩ from hge ⟨x,hx⟩]; exact hw _
  have gnear {x : X} (hx : x ∈ K) (j : V) (hj : g x j ≠ 0) : x ∈ thickening δ (F j) := by
    simpa only [hge ⟨x,hx⟩] using (hωnear ⟨x,hx⟩ j (by rwa [← hge ⟨x,hx⟩]))
  choose R hR hRtag hRtwo hfix using fun i : I =>
    HN.ForestPatch.forest_face (mask F (p i)) (hc _) (armGraph F (p i)) (hArm i)
  let Face (e : E V) : Set X := ⋂ j ∉ e.val, {x | g x j = 0}
  have hFace (e : E V) : IsClosed (Face e) := isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (((continuous_apply j).comp continuous_subtype_val).comp hg) continuous_const
  have fmember {e : E V} {x : X} (hf : x ∈ Face e) {j : V} (hj : g x j ≠ 0) : j ∈ e.val :=
    by_contra (fun h => hj (mem_iInter₂.mp hf j h))
  have hfexists (x : X) (hx : x ∈ K) : ∃ e, x ∈ Face e := by
    obtain ⟨a,b,ht⟩ := gtwo x hx
    refine ⟨⟨{a,b},Finset.card_insert_le .. |>.trans (by simp)⟩,mem_iInter₂.mpr ?_⟩
    intro j hj; by_contra h; apply hj
    rcases ht j h with rfl | rfl <;> simp
  let D (i : I) : Set X := closure (Z.O i) ∪ ⋃ e, (K ∩ Face e) ∩ closure (Z.U i e)
  let C : Set X := ⋃ e, (K ∩ Face e) ∩ (⋃ i, Z.U i e)ᶜ
  have hD i : IsClosed (D i) := isClosed_closure.union (isClosed_iUnion_of_finite fun e =>
    (hK.inter <| hFace e).inter isClosed_closure)
  have hC : IsClosed C := isClosed_iUnion_of_finite fun e =>
    (hK.inter <| hFace e).inter (isOpen_iUnion fun i => Z.openU i e).isClosed_compl
  have dW (i : I) : D i ⊆ Z.W i := by
    rintro x (hx|hx)
    · let e : E V := ⟨∅,by simp⟩
      exact Z.UinW i e (subset_closure (Z.OinU i e hx))
    · obtain ⟨e,_,hx'⟩ := mem_iUnion.mp hx; exact Z.UinW i e hx'
  have cK : C ⊆ K := by intro x hx; obtain ⟨_,h,_⟩ := mem_iUnion.mp hx; exact h.1
  have cover (x : X) : x ∈ C ∨ ∃ i, x ∈ D i := by
    by_cases hx : x ∈ K
    · obtain ⟨e,he⟩ := hfexists x hx
      by_cases h : x ∈ ⋃ i, Z.U i e
      · obtain ⟨i,hi'⟩ := mem_iUnion.mp h
        exact Or.inr ⟨i,Or.inr (mem_iUnion.mpr ⟨e,⟨hx,he⟩,subset_closure hi'⟩)⟩
      · exact Or.inl (mem_iUnion.mpr ⟨e,⟨hx,he⟩,h⟩)
    · obtain ⟨i,hx'⟩ := mem_iUnion.mp (not_not.mp hx)
      exact Or.inr ⟨i,Or.inl (subset_closure hx')⟩
  have freeze (i : I) (x : X) (hxC : x ∈ C) (hxD : x ∈ D i) : R i (g x) = g x := by
    obtain ⟨e,hKe,hout⟩ := mem_iUnion.mp hxC
    have hn : x ∉ Z.U i e := fun h => hout (mem_iUnion.mpr ⟨i,h⟩)
    obtain ⟨y,hyw,hsupp⟩ := hδW i x (dW _ hxD)
    refine hfix i _ (fun a ha => Z.faces i y hyw (hsupp a (gnear hKe.1 a ha))) ?_
    intro a b hab ha hb
    obtain hx | hx := hxD
    · exact (hn (Z.OinU i e hx)).elim
    obtain ⟨e',hKe',hU⟩ := mem_iUnion.mp hx
    have he := face_pair_eq hab (fmember hKe.2 ha) (fmember hKe.2 hb)
    have he' := face_pair_eq hab (fmember hKe'.2 ha) (fmember hKe'.2 hb)
    have hh : e' = e := Subtype.ext (he'.trans he.symm); subst e'
    obtain ⟨w,hfr,hs⟩ := hδfr i e x ⟨hU,fun h => hn (interior_subset h)⟩
    apply Z.front i e w hfr _ a (fmember hKe.2 ha) b (fmember hKe.2 hb) hab
    intro j hj; rw [he] at hj; simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hs _ (gnear hKe.1 _ ha)
    · exact hs _ (gnear hKe.1 _ hb)
  let A : Option I → Set X := Option.elim' C D
  let act : Option I → X → Δ V := Option.elim' g (fun i => R i ∘ g)
  obtain ⟨f,hf,heq⟩ := paste A (fun i => Option.recOn i hC hD) (fun x => by
    rcases cover x with h | ⟨i,h⟩
    · exact ⟨none,h⟩
    · exact ⟨some i,h⟩) act (fun i => Option.recOn i hg (fun i => (hR i).comp hg)) (by
      intro i j x hi hj
      cases i with
      | none => cases j with
        | none => rfl
        | some j => exact (freeze _ _ hi hj).symm
      | some i => cases j with
        | none => exact freeze _ _ hj hi
        | some j =>
          obtain rfl | h := eq_or_ne i j
          · rfl
          · exact (Set.disjoint_left.mp (Z.disjs h) (dW i hi) (dW j hj)).elim)
  refine ⟨f,hf,?_,?_⟩
  · intro x; rcases cover x with h | ⟨i,h⟩
    · rw [heq none x h]; exact gtwo _ (cK h)
    · rw [heq (some i) x h]; exact hRtwo i _
  · intro x j hj; rcases cover x with h | ⟨i,h⟩
    · rw [heq none x h] at hj
      exact thickening_mono hδε.le _ (gnear (cK h) _ hj)
    · rw [heq (some i) x h] at hj
      exact mem_thickening_iff.mpr ⟨p i,hRtag i _ _ hj,Z.near _ (dW i h)⟩

end
end HN.ArmReroute
