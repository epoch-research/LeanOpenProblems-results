import Submission.CaptureSoft

/-! # Cleaning soft completions, counting each ordered path only once

We only need a fresh flexible spine at each used witness. Consequently a **single**
low-degree deletion in the flexible-edge graph suffices; no assumption about a core
surviving an iterative peel is needed. -/
namespace E713.Capture
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {Γ G : SimpleGraph V}

abbrev Path (V : Type*) := (V × V) × V
abbrev Quad (V : Type*) := (V × V) × V × V
/-- Endpoints first, then the middle. A second witness is existential, not counted. -/
def paths (Γ G : SimpleGraph V) (a : ℕ) : Finset (Path V) := univ.filter (fun p => ∃ c, SoftSq Γ G a p.1.1 p.1.2 p.2 c)
@[simp] lemma mem_paths {a : ℕ} {q : Path V} : q ∈ paths Γ G a ↔ ∃ c, SoftSq Γ G a q.1.1 q.1.2 q.2 c := by simp [paths]

def flexGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ Flexible G x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩
def cleaned (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := (flexGraph G).Adj x y ∧ 1000 < (N (flexGraph G) x).card ∧ 1000 < (N (flexGraph G) y).card
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩
lemma cleaned_ready (G : SimpleGraph V) : PinReady (cleaned G) G := by
  refine ⟨fun _ _ h => h.1.1,?_⟩
  rintro v ⟨u,h⟩ T hT
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card (hT.trans_lt h.2.1)
  exact ⟨z,hn,(memN.mp hz).1,(memN.mp hz).2⟩

lemma SoftSq.turn {x y b c : V} {a : ℕ} (h : SoftSq Γ G a x y b c) : SoftSq Γ G a b c y x :=
  ⟨h.bc,h.xy.symm,h.by'.symm,h.cy.symm,h.bx.symm,h.cx.symm,h.light',(cg_swap G x y) ▸ h.light⟩

private def traces (q : Quad V) : Finset (Path V) :=
  let ((u,v),(w,z)) := q
  {((u,w),v),((v,z),w),((w,u),z),((z,v),u)}
omit [Fintype V] in
private lemma trace_bound (q : Quad V) : (traces q).card ≤ 4 := by
  obtain ⟨⟨u,v⟩,w,z⟩ := q; unfold traces
  calc _ ≤ _ := card_insert_le ..
       _ ≤ _ := by have h1 := card_insert_le ((v,z),w) ({((w,u),z),((z,v),u)} : Finset (Path V)); have h2 := card_le_two (a := ((w,u),z)) (b := ((z,v),u)); omega

private def rims (G : SimpleGraph V) (a : ℕ) (e : V × V) : Finset (V × V) :=
  univ.filter (fun wz => SoftSq G G a e.1 wz.1 e.2 wz.2 ∧ ¬ Flexible G e.1 e.2)

private lemma rim_bound (G : SimpleGraph V) (a : ℕ) (e : V × V) : (rims G a e).card ≤ 2000*a := by
  by_cases h : Flexible G e.1 e.2
  · simp [rims,h]
  simp only [Flexible,not_forall] at h
  obtain ⟨T,fail⟩ := h
  push Not at fail
  obtain ⟨hT,hit⟩ := fail
  let left (t : V) := if cg G e.1 t ≤ a then ({t} : Finset V) ×ˢ common G e.1 t else ∅
  let right (t : V) := if cg G e.2 t ≤ a then common G e.2 t ×ˢ ({t} : Finset V) else ∅
  have cov : rims G a e ⊆ T.biUnion (fun t => left t ∪ right t) := by
    rintro ⟨w,z⟩ h
    have q := (mem_filter.mp h).2.1
    have hz : z ∈ T ∨ w ∈ T := by by_contra! hn; exact hit z hn.1 w hn.2 q.cx.symm q.cy q.by'.symm
    rcases hz with hz|hw
    · exact mem_biUnion.mpr ⟨z,hz,mem_union_right _ (by simp [right,q.light',q.by',q.cy])⟩
    · exact mem_biUnion.mpr ⟨w,hw,mem_union_left _ (by simp [left,q.light,q.cx.symm,q.cy.symm])⟩
  have bl (t : V) : (left t).card ≤ a := by dsimp only [left]; split_ifs with h <;> simp_all [common_card]
  have br (t : V) : (right t).card ≤ a := by dsimp only [right]; split_ifs with h <;> simp_all [common_card]
  have le := (card_le_card cov).trans (card_biUnion_le_card_mul _ _ (a+a) (fun t _ => (card_union_le ..).trans (Nat.add_le_add (bl t) (br t))))
  nlinarith [Nat.mul_le_mul_right a hT]

/-- Finite cleanup estimate: bad-edge rims cost `O(n Δ a)`, and vertices with few
flexible edges cost `O(n Δ)` (not `O(n Δ²)`). -/
theorem clean_loss (G : SimpleGraph V) (a M : ℕ) (deg : ∀ v, (N G v).card ≤ M) :
    (paths G G a).card ≤ (paths (cleaned G) G a).card +
      4*(Fintype.card V*M*(2000*a) + Fintype.card V*(1000^2*M)) := by
  let E := pairs G.Adj univ univ
  have ecard : E.card ≤ Fintype.card V*M := by
    rw [show E.card = _ from card_pairs G.Adj univ univ]; apply (sum_le_sum (g := fun _ => M) ?_).trans_eq (by simp)
    intro v _; have eq : row G.Adj univ v = N G v := by ext; simp [row]
    rw [eq]; exact deg _
  let bad := E.biUnion (fun e => (rims G a e).image (fun wz => (e,wz)))
  have bcard : bad.card ≤ Fintype.card V*M*(2000*a) :=
    (card_biUnion_le_card_mul _ _ _ (fun e _ => card_image_le.trans (rim_bound G a e))).trans (Nat.mul_le_mul_right _ ecard)
  have inbad {u v w z : V} (q : SoftSq G G a u w v z) (h : ¬Flexible G u v) : ((u,v),w,z) ∈ bad := by
    apply mem_biUnion.mpr; refine ⟨(u,v),by simp [E,pairs,q.bx.symm],mem_image_of_mem _ ?_⟩
    exact mem_filter.mpr ⟨mem_univ _,q,h⟩
  let B := flexGraph G
  let cut (u : V) := if (N B u).card ≤ 1000 then (N B u ×ˢ N B u).biUnion (fun vz =>
    (N G vz.1).image (fun w => ((u,vz.1),w,vz.2))) else ∅
  let low := univ.biUnion cut
  have cutBd (u : V) : (cut u).card ≤ 1000^2*M := by
    dsimp only [cut]; split_ifs with h
    · apply (card_biUnion_le_card_mul _ _ M (fun vz _ => card_image_le.trans (deg vz.1))).trans
      simp only [card_product,sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)
    · simp
  have lc : low.card ≤ Fintype.card V*(1000^2*M) := by simpa only [card_univ] using card_biUnion_le_card_mul univ cut _ fun v _ => cutBd v
  have inlow {u v w z : V} (q : SoftSq G G a u w v z) (h : (N B u).card ≤ 1000) (v1 : B.Adj u v) (v2 : B.Adj u z) : ((u,v),w,z) ∈ low := by
    apply mem_biUnion.mpr; refine ⟨u,mem_univ _,?_⟩; simp only [cut,if_pos h]; apply mem_biUnion.mpr
    exact ⟨(v,z),mem_product.mpr ⟨memN.mpr v1,memN.mpr v2⟩,mem_image_of_mem _ (memN.mpr q.by')⟩
  let loss := (bad ∪ low).biUnion traces
  have count : loss.card ≤ 4*(Fintype.card V*M*(2000*a) + Fintype.card V*(1000^2*M)) := by
    rw [mul_comm 4]; exact (card_biUnion_le_card_mul _ _ _ (fun q _ => trace_bound q)).trans (Nat.mul_le_mul_right _ ((card_union_le ..).trans (Nat.add_le_add bcard lc)))
  apply (card_le_card (t := paths (cleaned G) G a ∪ loss) ?_).trans ((card_union_le ..).trans (Nat.add_le_add_left count _))
  rintro ⟨⟨x,y⟩,v⟩ hp; obtain ⟨z,q⟩ := mem_paths.mp hp
  by_cases hl : ((x,y),v) ∈ loss; · exact mem_union_right _ hl
  have nothit {u v' w z' : V} (ht : ((x,y),v) ∈ traces ((u,v'),w,z')) : ((u,v'),w,z') ∉ bad ∪ low := fun h => hl (mem_biUnion.mpr ⟨_,h,ht⟩)
  have surv {u v' w z' : V} (q : SoftSq G G a u w v' z') (ht : ((x,y),v) ∈ traces ((u,v'),w,z')) :
      B.Adj u v' ∧ (B.Adj u z' → 1000 < (N B u).card) := by
    have h := notMem_union.mp (nothit ht)
    have fl : Flexible G u v' := by by_contra hf; exact h.1 (inbad q hf)
    exact ⟨⟨q.bx.symm,fl⟩,fun hz => lt_of_not_ge fun le => h.2 (inlow q le ⟨q.bx.symm,fl⟩ hz)⟩
  change SoftSq G G a x y v z at q
  have h1 := surv q (by simp [traces]); have h2 := surv q.turn (by simp [traces])
  have h3 := surv q.turn.turn (by simp [traces]); have h4 := surv q.turn.turn.turn (by simp [traces])
  have d1 := h1.2 h4.1.symm; have d2 := h2.2 h1.1.symm; have d3 := h3.2 h2.1.symm; have d4 := h4.2 h3.1.symm
  exact mem_union_left _ (mem_paths.mpr ⟨z,q.xy,q.bc,⟨h1.1.symm,d2,d1⟩,⟨h2.1,d2,d3⟩,⟨h4.1,d4,d1⟩,⟨h3.1.symm,d4,d3⟩,q.light,q.light'⟩)

end
end E713.Capture
