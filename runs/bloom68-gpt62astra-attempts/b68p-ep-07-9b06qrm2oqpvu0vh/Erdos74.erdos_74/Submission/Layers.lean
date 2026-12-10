import Submission.Core

/-! Four-coloring by the parity and the bicoloring of the first ball layer. -/

namespace E74Proof

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

section Centers

variable [DecidableEq V]

private def endpoints (d : Finset (Sym2 V)) : Finset V := d.biUnion Sym2.toFinset

/-- All possible restart points through stage `i`, together with the component root. -/
private def centers (root : V) (D : ℕ → Finset (Sym2 V)) (i : ℕ) : Finset V :=
  insert root ((Finset.range (i + 1)).biUnion fun j => endpoints (D j))

private lemma root_mem_centers (root : V) (D : ℕ → Finset (Sym2 V)) (i : ℕ) :
    root ∈ centers root D i := Finset.mem_insert_self ..

private lemma centers_step (root : V) (D : ℕ → Finset (Sym2 V)) (i : ℕ) :
    centers root D i ⊆ centers root D (i + 1) :=
  Finset.insert_subset_insert root <|
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.le_succ _))

private lemma endpoint_mem_centers (root : V) (D : ℕ → Finset (Sym2 V)) {j i : ℕ}
    (hji : j ≤ i) {e : Sym2 V} (he : e ∈ D j) {v : V} (hv : v ∈ e) :
    v ∈ centers root D i :=
  Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hji),
      Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩⟩

private lemma card_endpoints_le (d : Finset (Sym2 V)) : (endpoints d).card ≤ d.card * 2 := by
  apply Finset.card_biUnion_le_card_mul
  intro e _
  rw [Sym2.card_toFinset]
  split <;> decide

private lemma card_centers_le (root : V) (D : ℕ → Finset (Sym2 V))
    (hD : ∀ j, (D j).card ≤ j) (i : ℕ) :
    (centers root D i).card ≤ 1 + 2 * ((i + 1) * (i + 1)) := by
  let s := Finset.range (i + 1)
  let f := fun j => endpoints (D j)
  have h (j : ℕ) (hj : j ∈ s) : (f j).card ≤ (i + 1) * 2 :=
    (card_endpoints_le _).trans
      (Nat.mul_le_mul_right 2 ((hD j).trans (Finset.mem_range.mp hj).le))
  calc
    (centers root D i).card ≤ (s.biUnion f).card + 1 := Finset.card_insert_le ..
    _ ≤ s.card * ((i + 1) * 2) + 1 :=
      Nat.add_le_add_right (Finset.card_biUnion_le_card_mul s f _ h) 1
    _ = _ := by simp only [s, Finset.card_range]; ring

end Centers

private lemma inBalls_center {C : Finset V} {v : V} (hv : v ∈ C) (r : ℕ) : InBalls G C r v :=
  ⟨v, hv, .nil, Nat.zero_le _⟩

private lemma inBalls_step {C C' : Finset V} {r : ℕ} {x y : V} (hC : C ⊆ C')
    (hx : InBalls G C r x) (hxy : G.Adj x y) : InBalls G C' (r + 1) y := by
  obtain ⟨a, ha, p, hp⟩ := hx
  exact ⟨a, hC ha, p.concat hxy, by simpa only [Walk.length_concat] using Nat.succ_le_succ hp⟩

/-- Restart a walk at its new endpoint whenever its last edge is deleted. -/
private lemma inBalls_deleteEdges {d : Finset (Sym2 V)} {C : Finset V}
    (hend : ∀ {x y : V}, s(x, y) ∈ d → y ∈ C) {r : ℕ} {v : V}
    (hv : InBalls G C r v) : InBalls (G.deleteEdges (↑d)) C r v := by
  classical
  have lift_walk {a b : V} (p : G.Walk a b) :
      a ∈ C → InBalls (G.deleteEdges (↑d)) C p.length b := by
    induction p using Walk.concatRec with
    | Hnil => exact fun ha => inBalls_center ha _
    | @Hconcat a b w p h ih =>
      intro ha
      by_cases hd : s(b, w) ∈ d
      · exact inBalls_center (hend hd) _
      · simpa only [Walk.length_concat] using
          inBalls_step (C' := C) (fun _ hx => hx) (ih ha) (deleteEdges_adj.mpr ⟨h, hd⟩)
  obtain ⟨a, ha, p, hp⟩ := hv
  obtain ⟨b, hb, q, hq⟩ := lift_walk p ha
  exact ⟨b, hb, q, hq.trans hp⟩

/-- The vertices first covered at stage `i`. -/
private def layer (B : ℕ → V → Prop) (i : ℕ) (v : V) : Prop :=
  B i v ∧ ∀ j < i, ¬ B j v

private theorem colorable_component_of_layers (K : G.ConnectedComponent) (B : ℕ → V → Prop)
    (hcover : ∀ v : K, ∃ i, B i v)
    (hstep : ∀ i {x y : V}, B i x → G.Adj x y → B (i + 1) y)
    (hlayers : ∀ i, BicolOn G (layer B i)) : K.toSimpleGraph.Colorable 4 := by
  classical
  choose c hc using hlayers
  let level (v : K) := Nat.find (hcover v)
  have hit (v : K) : layer B (level v) v :=
    ⟨Nat.find_spec (hcover v), fun _ h => Nat.find_min (hcover v) h⟩
  have near {v w : K} (h : G.Adj v.val w.val) : level w ≤ level v + 1 :=
    Nat.find_min' (hcover w) (hstep _ (hit v).1 h)
  let color (v : K) : Fin 2 × Fin 2 :=
    (⟨level v % 2, Nat.mod_lt _ (by decide)⟩, c (level v) v)
  have valid {v w : K} (hvw : K.toSimpleGraph.Adj v w) : color v ≠ color w := by
    intro heq
    have hvw' : G.Adj v.val w.val := hvw
    have h₁ := near (v := v) (w := w) hvw'
    have h₂ := near (v := w) (w := v) hvw'.symm
    have hp : level v % 2 = level w % 2 :=
      congrArg (fun z : Fin 2 × Fin 2 => (z.1 : ℕ)) heq
    have he : level v = level w := by omega
    have hs : c (level v) v = c (level w) w := congrArg Prod.snd heq
    have hw := hit w
    rw [← he] at hs hw
    exact hc (level v) (hit v) hw hvw' hs
  simpa using (Coloring.mk (G := K.toSimpleGraph) color @valid).colorable

/-- Short even walks at each deletion scale give bicolorings on successive layers;
combining the local color with the parity of the layer gives four colors. -/
theorem colorable_of_scales {V : Type*} (G : SimpleGraph V)
    (hballs : ∀ (Q : SimpleGraph V) (C : Finset V) (m r : ℕ), C.card ≤ m →
      ShortEven Q (ballCost m r) → BicolOn Q (InBalls Q C r))
    (hD : ∀ i : ℕ, ∃ D : Finset (Sym2 V), D.card ≤ i ∧
      ShortEven (G.deleteEdges (↑D)) (scale i)) : G.Colorable 4 := by
  classical
  choose D hcard hshort using hD
  have hd0 : D 0 = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hcard 0))
  apply colorable_iff_forall_connectedComponent.mpr
  intro K
  obtain ⟨root, hroot⟩ := K.nonempty_supp
  let C := centers root D
  let B (i : ℕ) := InBalls G (C i) i
  apply colorable_component_of_layers K B
  · intro v
    obtain ⟨p⟩ := K.reachable_of_mem_supp hroot v.property
    exact ⟨p.length, root, root_mem_centers root D _, p, le_rfl⟩
  · intro i x y hx hxy
    exact inBalls_step (centers_step root D i) hx hxy
  · intro i
    cases i with
    | zero =>
      have h0 {v : V} : B 0 v → v = root := by
        rintro ⟨a, ha, p, hp⟩
        have ha' : a = root := by simpa [C, centers, hd0, endpoints] using ha
        exact (Walk.eq_of_length_eq_zero (p := p) (Nat.le_zero.mp hp)).symm.trans ha'
      refine ⟨fun _ => 0, ?_⟩
      intro x y hx hy hxy
      exact False.elim <| hxy.ne ((h0 hx.1).trans (h0 hy.1).symm)
    | succ i =>
      let Q := G.deleteEdges (↑(D i))
      obtain ⟨c, hc⟩ := hballs Q (C (i + 1)) (1 + 2 * ((i + 2) * (i + 2))) (i + 1)
        (card_centers_le root D hcard (i + 1)) (hshort i)
      have covered {v : V} (hv : B (i + 1) v) : InBalls Q (C (i + 1)) (i + 1) v :=
        inBalls_deleteEdges (fun {x y} hd => endpoint_mem_centers root D (Nat.le_succ i) hd
          (Sym2.mem_mk_right x y)) hv
      refine ⟨c, ?_⟩
      intro x y hx hy hxy
      apply hc (covered hx.1) (covered hy.1)
      refine deleteEdges_adj.mpr ⟨hxy, ?_⟩
      intro hd
      exact hx.2 i (Nat.lt_succ_self _) <| inBalls_center
        (endpoint_mem_centers root D (le_refl i) hd (Sym2.mem_mk_left x y)) i

end E74Proof
