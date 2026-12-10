import Submission.HubLightLayers
import Submission.HubLightCopy

/-! The simple shadow of the packed links has at most `2*Δ` vertices.
Its two branch layers are actual disjoint subsets of the neighborhoods. -/
namespace Hub.Light
open SimpleGraph Finset Function
variable {V I E : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The shadow itself is placed using all its representative links. An
ordinary copy in it would therefore give a placement of the forbidden core. -/
theorem packed_card_le {D : Diagram I E} (hc : D.graph.Connected) {m Δ A : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) (hA : ∀ N ≤ 2*Δ, extremalNumber N D.graph ≤ A)
    (avoid : ¬ Nonempty (Placement G D m)) (T : Finset (Full V m)) (h : V × V) (c : V → Layer)
    (valid : ∀ p ∈ T, Injective p ∧ IsWalk G p) (pins : ∀ p ∈ T, hubs p = h)
    (colors : ∀ p ∈ T, ∀ i, c (p i) = word m i) (single : Set.InjOn branches (T : Set (Full V m)))
    (apart : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Disjoint (interior p) (interior q)) : T.card ≤ A := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨p₀,hp₀⟩
  · simp
  let hub (b : Bool) := if b then h.2 else h.1
  let X := (G.neighborFinset h.1).filter fun v => c v = .inr (.inl false)
  let Y := (G.neighborFinset h.2).filter fun v => c v = .inr (.inl true)
  let tag : X ⊕ Y → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let vert : X ⊕ Y → V := Sum.elim Subtype.val Subtype.val
  have chub (b : Bool) : c (hub b) = (Sum.inl b : Layer) := by
    cases b
    · change c h.1 = _
      rw [← show p₀ 0 = h.1 from congrArg Prod.fst (pins p₀ hp₀)]
      exact (colors p₀ hp₀ 0).trans word_start
    · change c h.2 = _
      rw [← show p₀ (Fin.last _) = h.2 from congrArg Prod.snd (pins p₀ hp₀)]
      exact (colors p₀ hp₀ _).trans word_end
  have cvert : ∀ x, c (vert x) = (Sum.inr (.inl (tag x)) : Layer) := by
    rintro (x|y)
    · exact (mem_filter.mp x.property).2
    · exact (mem_filter.mp y.property).2
  let left (p : T) : X := ⟨(branches p.val).1, by
    apply mem_filter.mpr
    refine ⟨(G.mem_neighborFinset ..).mpr ?_, (colors _ p.property _).trans word_left⟩
    rw [← show p.val 0 = h.1 from congrArg Prod.fst (pins _ p.property)]
    exact (valid _ p.property).2 0⟩
  let right (p : T) : Y := ⟨(branches p.val).2, by
    apply mem_filter.mpr
    refine ⟨(G.mem_neighborFinset ..).mpr ?_, (colors _ p.property _).trans word_right⟩
    rw [← show p.val (Fin.last _) = h.2 from congrArg Prod.snd (pins _ p.property)]
    exact ((valid _ p.property).2 (Fin.last (m+2))).symm⟩
  let B : Diagram (X ⊕ Y) T := {
    side := tag, left := fun p => .inl (left p), right := fun p => .inr (right p)
    left_side := fun _ => rfl, right_side := fun _ => rfl
    simple := by
      intro p q he
      apply Subtype.ext
      apply single p.property q.property
      exact Prod.ext (congrArg Subtype.val (Sum.inl.inj (congrArg Prod.fst he)))
        (congrArg Subtype.val (Sum.inr.inj (congrArg Prod.snd he))) }
  let inner (z : T × Fin m) := mid (center z.1.val) z.2
  have cinner (z) : c (inner z) = (Sum.inr (.inr ()) : Layer) :=
    (colors _ z.1.property _).trans (word_inside z.2)
  have ii : Injective inner := by
    rintro ⟨p,i⟩ ⟨q,j⟩ he
    change mid (center p.val) i = mid (center q.val) j at he
    by_cases hpq : p = q
    · subst q
      have hj : i.succ.castSucc.succ.castSucc = j.succ.castSucc.succ.castSucc := (valid _ p.property).1 he
      have hij : i = j := Fin.ext (by simpa using congrArg Fin.val hj)
      rw [hij]
    · have dis := apart p.val p.property q.val q.property (fun h => hpq (Subtype.ext h))
      have hi : mid (center p.val) i ∈ interior p.val := mem_image_of_mem _ (mem_univ i)
      have hj : mid (center q.val) j ∈ interior q.val := mem_image_of_mem _ (mem_univ j)
      exact (disjoint_left.mp dis hi (he.symm ▸ hj)).elim
  have vi : Injective vert := by
    apply Injective.sumElim Subtype.val_injective Subtype.val_injective
    intro x y hxy
    have bad := (cvert (.inl x)).symm.trans ((congrArg c hxy).trans (cvert (.inr y)))
    exact Bool.noConfusion (Sum.inl.inj (Sum.inr.inj bad))
  have hi : Injective hub := fun {x y} he => Sum.inl.inj ((chub x).symm.trans ((congrArg c he).trans (chub y)))
  have total : Injective (Sum.elim hub (Sum.elim vert inner)) := by
    apply hi.sumElim
    · apply vi.sumElim ii
      intro x z he
      exact Sum.inl_ne_inr (Sum.inr.inj ((cvert x).symm.trans ((congrArg c he).trans (cinner z))))
    · rintro b (x|z) he
      · exact Sum.inl_ne_inr ((chub b).symm.trans ((congrArg c he).trans (cvert x)))
      · exact Sum.inl_ne_inr ((chub b).symm.trans ((congrArg c he).trans (cinner z)))
  let R : Placement G B m := {
    hub := hub, branch := vert, route := fun p => center p.val
    inj := total, start_eq := fun _ => rfl, end_eq := fun _ => rfl
    walk := fun p i => (valid p.val p.property).2 i.succ.castSucc
    spoke := by
      rintro (x|y)
      · exact (G.mem_neighborFinset ..).mp (mem_filter.mp x.property).1
      · exact (G.mem_neighborFinset ..).mp (mem_filter.mp y.property).1 }
  have hN : Fintype.card (X ⊕ Y) ≤ 2*Δ := by
    rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,two_mul]
    exact Nat.add_le_add ((card_filter_le ..).trans (hΔ h.1)) ((card_filter_le ..).trans (hΔ h.2))
  simpa only [Fintype.card_coe] using (rows_le_extremalNumber hc R avoid).trans (hA _ hN)

end Hub.Light
