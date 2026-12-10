import Submission.DenseRoute
import Submission.ApexGraph

/-! Assembly of disjoint routes into a copy of the prescribed two-apex subdivision. -/
namespace Erdos571.DenseRoute
open Finset Function SimpleGraph Apex
open scoped BigOperators

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private lemma openPath_coords {m : ℕ} {S : Finset V} {x y : V} (h : OpenPath G (m+1) x y S) :
    ∃ p : Fin m → V, (x :: (List.ofFn p ++ [y])).IsChain G.Adj ∧ Injective p ∧
      ∀ i, p i ∉ S := by
  obtain ⟨L,hl,hc,hn,_hne,hh⟩ := h
  have he : L.length=m := by omega
  subst m
  exact ⟨L.get, by rwa [List.ofFn_get], List.nodup_ofFn.mp (by rwa [List.ofFn_get]),
    fun i ↦ (hh _ (List.get_mem L i)).1⟩

/-- Choose private path coordinates jointly over all edge roles, reserving the tips and apices. -/
lemma private_routes {E : Type*} [Fintype E] (x y : E → V) {W : Finset V} {m T : ℕ}
    (hT : #W + Fintype.card E * m ≤ T) (h : ∀ e, Fresh G (m+1) T (x e) (y e)) :
    ∃ p : E × Fin m → V, Injective p ∧ (∀ z, p z ∉ W) ∧
      ∀ e, (x e :: (List.ofFn (fun i ↦ p (e,i)) ++ [y e])).IsChain G.Adj := by
  classical
  let ok (e : E) (p : Fin m → V) :=
    (x e :: (List.ofFn p ++ [y e])).IsChain G.Adj ∧ Injective p ∧ ∀ i, p i ∉ W
  have aux (s : Finset E) : ∃ f : E → Fin m → V,
      (∀ e ∈ s, ok e (f e)) ∧
      ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → ∀ i i', f e i ≠ f e' i' := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun e _ ↦ x e,by simp,by simp⟩
    | @insert e s he ih =>
      obtain ⟨f,hf,hd⟩ := ih
      let U := (s ×ˢ (univ : Finset (Fin m))).image (fun w ↦ f w.1 w.2)
      have hu : #U ≤ Fintype.card E * m := by
        calc _ ≤ #(s ×ˢ (univ : Finset (Fin m))) := card_image_le
             _ ≤ _ := by simpa using Nat.mul_le_mul_right m (card_le_univ s)
      have hS := (card_union_le W U).trans ((Nat.add_le_add_left hu _).trans hT)
      obtain ⟨p,hp,hi,hw⟩ := openPath_coords (h e _ hS)
      have hm (z : E) (hz : z ∈ s) (i i' : Fin m) : p i ≠ f z i' := by
        intro heq; apply hw i; apply mem_union_right; exact mem_image.mpr ⟨(z,i'), by simp [hz], heq.symm⟩
      refine ⟨Function.update f e p, ?_, ?_⟩
      · intro z hz; rcases mem_insert.mp hz with rfl|hz
        · rw [Function.update_self]; exact ⟨hp,hi,fun i hw' ↦ hw i (mem_union_left _ hw')⟩
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hz he)]; exact hf z hz
      · intro z hz u huu hne i i'
        rcases mem_insert.mp hz with rfl|hz <;> rcases mem_insert.mp huu with rfl|huu
        · exact (hne rfl).elim
        · rw [Function.update_self, Function.update_of_ne hne.symm]; exact hm _ huu _ _
        · rw [Function.update_self, Function.update_of_ne hne]; exact Ne.symm (hm _ ((mem_insert.mp hz).resolve_left hne) _ _)
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hz he),Function.update_of_ne (ne_of_mem_of_not_mem huu he)]
          exact hd z hz u huu hne i i'
  obtain ⟨f,hf,hd⟩ := aux univ
  refine ⟨Function.uncurry f, ?_, fun z ↦ (hf z.1 (mem_univ _)).2.2 z.2, fun e ↦ (hf e (mem_univ e)).1⟩
  rintro ⟨e,i⟩ ⟨u,j⟩ eq
  by_cases he : e=u
  · subst u; exact Prod.ext rfl ((hf e (mem_univ _)).2.1 eq)
  · exact (hd e (mem_univ _) u (mem_univ _) he i j eq).elim

/-- No connectedness hypothesis is needed to lift the given bicolored skeleton into a grid. -/
theorem Grid.contains_cone {U V : Type} [Fintype U] [DecidableEq V] {G : SimpleGraph V}
    {m T : ℕ} (S : Skel U) (h : Grid G (m+1) (Fintype.card U) T)
    (hT : 2 + 2*Fintype.card U + Nat.card S.Edge * m ≤ T) : S.cone m ⊑ G := by
  classical
  let eL : U ≃ h.X := Fintype.equivOfCardEq (by simpa using h.xcard.symm)
  let eR : U ≃ h.Y := Fintype.equivOfCardEq (by simpa using h.ycard.symm)
  let c (b : Bool) := if b then h.b else h.a
  let t (u : U) : V := if S.side u then (eR u).1 else (eL u).1
  have hc : Injective c := by
    rintro (_|_) (_|_) h' <;> simp_all [c,h.apex_ne,h.apex_ne.symm]
  have ht : Injective t := by
    intro u v hv
    cases eu : S.side u <;> cases ev : S.side v <;> simp [t,eu,ev] at hv
    · exact hv
    · exact (Finset.disjoint_left.mp h.disj (eL u).2 (hv ▸ (eR v).2)).elim
    · exact (Finset.disjoint_left.mp h.disj (eL v).2 (hv ▸ (eR u).2)).elim
    · exact hv
  let W := insert h.a (insert h.b (h.X ∪ h.Y))
  have hW : #W + Fintype.card S.Edge * m ≤ T := by
    have h1 := card_insert_le h.a (insert h.b (h.X ∪ h.Y))
    have h2 := card_insert_le h.b (h.X ∪ h.Y)
    have h3 := card_union_le h.X h.Y
    rw [h.xcard,h.ycard] at h3
    rw [Nat.card_eq_fintype_card] at hT; dsimp only [W]; omega
  have hr (e : S.Edge) : Fresh G (m+1) T (t e.1.1) (t e.1.2) := by
    simpa only [t,e.2.2,S.right_side e, Bool.false_eq_true, if_false,if_true] using
      h.cross _ (eL e.1.1).2 _ (eR e.1.2).2
  obtain ⟨p,hp,hpf,hchain⟩ := private_routes (G := G) (fun e : S.Edge ↦ t e.1.1) (fun e ↦ t e.1.2) hW hr
  let f : S.ConeV m → V := Sum.elim c (Sum.elim t p)
  have hcW (b) : c b ∈ W := by cases b <;> simp [c,W]
  have htW (u) : t u ∈ W := by
    cases h' : S.side u <;> simp [t,W,h',(eL u).2,(eR u).2]
  have hct (b u) : c b ≠ t u := by
    cases h' : S.side u <;> cases b <;> simp only [c,t,h', Bool.false_eq_true,if_false,if_true]
    · intro he; exact h.a_not_left (he ▸ (eL u).2)
    · intro he; exact h.b_not_left (he ▸ (eL u).2)
    · intro he; exact h.a_not_right (he ▸ (eR u).2)
    · intro he; exact h.b_not_right (he ▸ (eR u).2)
  have hf : Injective f := hc.sumElim (ht.sumElim hp (fun u e he ↦ hpf e (he ▸ htW u))) (by
    rintro b (u|e) he
    · exact hct b u he
    · change c b = p e at he; exact hpf e (he ▸ hcW b))
  refine S.cone_le_of ⟨f,hf⟩ ?_ ?_
  · intro x; change G.Adj (c (S.side x)) (t x)
    cases h' : S.side x <;> simp [c,t,h',h.left _ (eL x).2,h.right _ (eR x).2]
  · intro e i
    let g := f ∘ S.pos m e
    have hlist : List.ofFn g = t e.1.1 :: (List.ofFn (fun i ↦ p (e,i)) ++ [t e.1.2]) := by
      rw [List.ofFn_succ,List.ofFn_succ']; simp [g,Function.comp_def,f]
    have hh : (List.ofFn g).IsChain G.Adj := by rw [hlist]; exact hchain e
    exact (List.isChain_ofFn.mp hh) i.val (by omega)

/-- Convert a coordinate witness to the private-list representation. -/
lemma openPath_of_coords {m : ℕ} (p : Fin (m+2) → V) {S : Finset V}
    (hwalk : ∀ i : Fin (m+1), G.Adj (p i.castSucc) (p i.succ)) (hi : Injective p)
    (hf : ∀ i : Fin m, p i.castSucc.succ ∉ S) :
    OpenPath G (m+1) (p 0) (p (Fin.last (m+1))) S := by
  let t (i : Fin m) := p i.castSucc.succ
  have hl : List.ofFn p = p 0 :: (List.ofFn t ++ [p (Fin.last (m+1))]) := by
    rw [List.ofFn_succ,List.ofFn_succ']; simp [t]
  refine ⟨List.ofFn t,by simp,hl ▸ List.isChain_ofFn.mpr (fun i hi ↦ hwalk ⟨i,by omega⟩),
    List.nodup_ofFn.mpr (fun i j he ↦ Fin.ext (by simpa using congrArg Fin.val (hi he))),
    fun he ↦ (by simpa using congrArg Fin.val (hi he) : False), ?_⟩
  intro z hz; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  refine ⟨hf i,fun he ↦ ?_,fun he ↦ ?_⟩
  · have hh := congrArg Fin.val (hi he); simp at hh
  · have hh := congrArg Fin.val (hi he); simp at hh; omega

/-- In a finite host of degree at most `K*d`, a dense two-ended family of
replaceable paths of length `2 ≤ j ≤ m+1` forces an entire apex subdivision.
The thresholds can be chosen before the host and degree scale. -/
theorem force_cone {U : Type} [Fintype U] (S : Skel U) (m j C K : ℕ) (hj : 2 ≤ j)
    (hjm : j ≤ m+1) (hC : 0 < C) (hK : 0 < K) :
    ∃ M D₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), D₀ ≤ d →
      (∀ z, G.degree z ≤ K*d) → ∀ (a₀ : V) (A B : Finset V) (R : V → V → Prop) [DecidableRel R],
      (∀ x ∈ A, G.Adj a₀ x) → d ≤ C * #A → d^(j-1) ≤ C * #B →
      (∀ b ∈ B, #A ≤ C * #(A.filter fun x ↦ R x b)) →
      (∀ x ∈ A, ∀ b ∈ B, R x b → Fresh G j M x b) → S.cone m ⊑ G := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hj
  let r := (m+1)/(n+2)-1
  let s := (m+1)%(n+2)
  let T := 2 + 2 * Fintype.card U + Nat.card S.Edge * m
  have he : (r+1)*(n+2)+s = m+1 := by
    have hh := Nat.div_pos hjm (by omega : 0 < n+2)
    dsimp [r,s]; rw [Nat.sub_add_cancel hh]; exact Nat.div_add_mod' _ _
  obtain ⟨M,D₀,h⟩ := force_grid_QR n r s (Fintype.card U) T C K (Nat.mod_lt _ (by omega)) hC hK
  refine ⟨M,D₀,?_⟩
  intro V _ _ G _ d hd hd' a A B R _ ha hA hB hR hfr
  obtain ⟨Q⟩ := h G d hd hd' a A B R ha hA (by simpa using hB) hR hfr
  rw [he] at Q; exact Q.contains_cone S le_rfl

end Erdos571.DenseRoute
