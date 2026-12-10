import Submission.SplitApexOpenSelection
import Submission.SplitApexOpenEmbedding

/-!
# The actual finite simple link, and lifting an ordinary connected parent

Link vertices are a SUBTYPE of physical host vertices, not cloned domains.
Each selected full path supplies an edge. The independent-set certificate
removes duplicate edges and all interior intersections. The role partition
separates all branch and middle resources. Connectedness supplies precisely
one global reversal for the two physical unit apices.
-/
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Open
open SimpleGraph Finset OrientedTheta
variable {W : Type*} [Fintype W] {G : SimpleGraph W} {n : ℕ}

def branches (S : Finset (Path G (n+3))) : Finset W :=
  S.biUnion (fun p => {left p,right p})

@[simp] theorem mem_branches (S : Finset (Path G (n+3))) (v : W) :
    v ∈ branches S ↔ ∃ p ∈ S, v = left p ∨ v = right p := by
  simp [branches]

abbrev LinkVertex (S : Finset (Path G (n+3))) := {v : W // v ∈ branches S}

def linkLeft (S : Finset (Path G (n+3))) (p : S) : LinkVertex S :=
  ⟨left p.val,(mem_branches S _).mpr ⟨p.val,p.property,Or.inl rfl⟩⟩
def linkRight (S : Finset (Path G (n+3))) (p : S) : LinkVertex S :=
  ⟨right p.val,(mem_branches S _).mpr ⟨p.val,p.property,Or.inr rfl⟩⟩

/-- A simple graph on actual branch vertices, with each entire payload stored. -/
def linkGraph (S : Finset (Path G (n+3))) : SimpleGraph (LinkVertex S) where
  Adj u v := ∃ p ∈ S, (left p = u.val ∧ right p = v.val) ∨ (left p = v.val ∧ right p = u.val)
  symm.symm := by
    rintro u v ⟨p,hp,h⟩
    exact ⟨p,hp,h.symm⟩
  loopless.irrefl := by
    rintro u ⟨p,_,h | h⟩ <;>
      exact (connector p).first_ne_last (by omega) (h.1.trans h.2.symm)

def linkEdge (S : Finset (Path G (n+3))) (p : S) : (linkGraph S).edgeSet :=
  ⟨s(linkLeft S p,linkRight S p),p.val,p.property,Or.inl ⟨rfl,rfl⟩⟩

/-- Artificial A/B labels define the proper coloring of the coarse link. -/
def linkColor (S : Finset (Path G (n+3))) (χ : W → Fin 3)
    (hr : ∀ p ∈ S, RoleGood χ p) : (linkGraph S).Coloring Bool where
  toFun v := decide (χ v.val = 1)
  map_rel' := by
    rintro u v ⟨p,hp,⟨hl,ht⟩ | ⟨hl,ht⟩⟩
    · change decide (χ u.val = 1) ≠ decide (χ v.val = 1)
      rw [←hl,←ht,role_left (hr p hp),role_right (hr p hp)]
      decide
    · change decide (χ u.val = 1) ≠ decide (χ v.val = 1)
      rw [←hl,←ht,role_left (hr p hp),role_right (hr p hp)]
      decide

@[simp] theorem linkColor_left (S : Finset (Path G (n+3))) (χ : W → Fin 3)
    (hr : ∀ p ∈ S, RoleGood χ p) (p : S) : linkColor S χ hr (linkLeft S p) = false := by
  change decide (χ (left p.val) = 1) = false
  rw [role_left (hr p.val p.property)]
  decide

@[simp] theorem linkColor_right (S : Finset (Path G (n+3))) (χ : W → Fin 3)
    (hr : ∀ p ∈ S, RoleGood χ p) (p : S) : linkColor S χ hr (linkRight S p) = true := by
  change decide (χ (right p.val) = 1) = true
  rw [role_right (hr p.val p.property)]
  decide

/-- No parallel edge survives, and reversed duplicates cannot cross A/B roles. -/
theorem linkEdge_injective (S : Finset (Path G (n+3))) (χ : W → Fin 3)
    (hr : ∀ p ∈ S, RoleGood χ p)
    (hi : (S : Set (Path G (n+3))).Pairwise (fun p q => ¬ Conflict p q)) :
    Function.Injective (linkEdge S) := by
  intro p q he
  have hs := congrArg Subtype.val he
  rcases Sym2.eq_iff.mp hs with h | h
  · apply Subtype.ext
    by_contra hpq
    have hleft : left p.val = left q.val := congrArg Subtype.val h.1
    have hright : right p.val = right q.val := congrArg Subtype.val h.2
    exact hi p.property q.property hpq (Or.inl ⟨hleft,hright⟩)
  · have hh := congrArg (fun v : LinkVertex S => χ v.val) h.1
    change χ (left p.val) = χ (right q.val) at hh
    rw [role_left (hr _ p.property),role_right (hr _ q.property)] at hh
    exact (by decide : (0 : Fin 3) ≠ 1) hh |>.elim

theorem link_edges_ge (S : Finset (Path G (n+3))) (χ : W → Fin 3)
    (hr : ∀ p ∈ S, RoleGood χ p)
    (hi : (S : Set (Path G (n+3))).Pairwise (fun p q => ¬ Conflict p q)) :
    S.card ≤ (linkGraph S).edgeFinset.card := by
  have h := Fintype.card_le_of_injective (linkEdge S) (linkEdge_injective S χ hr hi)
  simpa only [Fintype.card_coe,edgeFinset_card] using h

/-- Every branch vertex lies in one of the two actual apex neighborhoods. -/
theorem link_order_le (S : Finset (Path G (n+3))) (z w : W)
    (he : ∀ p ∈ S, p.first = z ∧ p.last = w) :
    Fintype.card (LinkVertex S) ≤ G.degree z+G.degree w := by
  have hs : branches S ⊆ G.neighborFinset z ∪ G.neighborFinset w := by
    intro v hv
    obtain ⟨p,hp,rfl | rfl⟩ := (mem_branches S v).mp hv
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr (by rw [←(he p hp).1]; exact left_arm p))
    · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr (by rw [←(he p hp).2]; exact right_arm p))
  calc
    _ = (branches S).card := Fintype.card_coe _
    _ ≤ (G.neighborFinset z ∪ G.neighborFinset w).card := card_le_card hs
    _ ≤ (G.neighborFinset z).card+(G.neighborFinset w).card := card_union_le _ _
    _ = _ := by simp

theorem branch_ne_endpoints (p : Path G (n+3)) {v : W} (hv : v = left p ∨ v = right p) :
    v ≠ p.first ∧ v ≠ p.last := by
  rcases hv with rfl | rfl
  · refine ⟨(left_arm p).ne.symm,?_⟩
    intro h
    rw [left_eq] at h
    have hh := congrArg Fin.val (p.injective h)
    change 1 = n+3 at hh
    omega
  · refine ⟨?_,(right_arm p).ne.symm⟩
    intro h
    rw [right_eq] at h
    have hh := congrArg Fin.val (p.injective h)
    change n+2 = 0 at hh
    omega

theorem branch_avoids_apices (S : Finset (Path G (n+3))) (z w : W)
    (he : ∀ p ∈ S, p.first = z ∧ p.last = w) (v : LinkVertex S) :
    v.val ≠ z ∧ v.val ≠ w := by
  obtain ⟨p,hp,hv⟩ := (mem_branches S v.val).mp v.property
  simpa only [(he p hp).1,(he p hp).2] using branch_ne_endpoints p hv

theorem middle_avoids_branches (S : Finset (Path G (n+3))) (χ : W → Fin 3)
    (hr : ∀ p ∈ S, RoleGood χ p) (p : S) (v : LinkVertex S) :
    v.val ∉ middle p.val := by
  intro hv
  have hmiddle := role_middle (hr p.val p.property) hv
  obtain ⟨q,hq,hv⟩ := (mem_branches S v.val).mp v.property
  rcases hv with hv | hv
  · rw [hv,role_left (hr q hq)] at hmiddle
    exact (by decide : (0 : Fin 3) ≠ 2) hmiddle
  · rw [hv,role_right (hr q hq)] at hmiddle
    exact (by decide : (1 : Fin 3) ≠ 2) hmiddle

/-- The two unit arms are already included in every stored full path. -/
theorem link_arms (S : Finset (Path G (n+3))) (χ : W → Fin 3)
    (hr : ∀ p ∈ S, RoleGood χ p) (z w : W)
    (he : ∀ p ∈ S, p.first = z ∧ p.last = w) (v : LinkVertex S) :
    G.Adj (if linkColor S χ hr v then w else z) v.val := by
  obtain ⟨p,hp,hv⟩ := (mem_branches S v.val).mp v.property
  rcases hv with hv | hv
  · have hvc : linkColor S χ hr v = false := by
      change decide (χ v.val = 1) = false
      rw [hv,role_left (hr p hp)]
      decide
    simp only [hvc,Bool.false_eq_true,if_false,hv]
    simpa only [(he p hp).1] using left_arm p
  · have hvc : linkColor S χ hr v = true := by
      change decide (χ v.val = 1) = true
      rw [hv,role_right (hr p hp)]
      decide
    simp only [hvc,ite_true,hv]
    simpa only [(he p hp).2] using right_arm p

@[simp] theorem interior_reverse {a : ℕ} (p : Path G a) : p.reverse.interior = p.interior := by
  simp only [Path.interior,Path.support_reverse,Path.reverse_first,Path.reverse_last,pair_comm]

/-- An ordinary connected copy in the ACTUAL simple link lifts to the whole
frozen envelope. The old coloring is respected up to one global reversal. -/
theorem envelope_of_link {V : Type*} [Fintype V] (B : SimpleGraph V) (σ : B.Coloring Bool)
    (hB : B.Connected) (S : Finset (Path G (n+3))) (χ : W → Fin 3)
    (hr : ∀ p ∈ S, RoleGood χ p)
    (hi : (S : Set (Path G (n+3))).Pairwise (fun p q => ¬ Conflict p q))
    (z w : W) (hzw : z ≠ w) (he : ∀ p ∈ S, p.first = z ∧ p.last = w)
    (f : Copy B (linkGraph S)) : Nonempty (Copy (envelope σ n) G) := by
  let old : V ↪ W := ⟨fun v => (f v).val,fun _ _ h => f.injective (Subtype.ext h)⟩
  let τ := linkColor S χ hr
  have horient : ∃ b : Bool, ∀ v, τ (f v) = if b then !(σ v) else σ v := by
    rcases color_reversal (linkGraph S) hB τ σ f.toHom with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨b,hb⟩ := horient
  let apex : Bool ↪ W := {
    toFun := fun c => if (if b then !c else c) then w else z
    inj' := by
      intro c d h
      cases b <;> cases c <;> cases d <;> simp_all }
  have hsep : ∀ c v, apex c ≠ old v := by
    intro c v
    have hv := branch_avoids_apices S z w he (f v)
    dsimp [apex,old]
    split_ifs <;> exact (by tauto)
  have harms : ∀ v, G.Adj (apex (σ v)) (old v) := by
    intro v
    have hh := link_arms S χ hr z w he (f v)
    change G.Adj (if τ (f v) then w else z) (old v) at hh
    rw [hb v] at hh
    exact hh
  have hpayload (e : OEdge B σ) : ∃ p ∈ S,
      s(old (OEdge.left σ e),old (OEdge.right σ e)) = s(left p,right p) ∧
      ∃ q : Path G (n+1), q.interior = middle p ∧
        q.first = old (OEdge.left σ e) ∧ q.last = old (OEdge.right σ e) := by
    obtain ⟨p,hp,h | h⟩ := f.toHom.map_rel (OEdge.adjacent σ e)
    · refine ⟨p,hp,?_,connector p,rfl,h.1,h.2⟩
      exact congrArg₂ Sym2.mk h.1.symm h.2.symm
    · refine ⟨p,hp,?_,(connector p).reverse,by simp [middle],?_,?_⟩
      · rw [h.1,h.2]
        exact Sym2.eq_swap
      · exact (Path.reverse_first (connector p)).trans h.2
      · exact (Path.reverse_last (connector p)).trans h.1
  let p (e : OEdge B σ) : Path G (n+3) := (hpayload e).choose
  have hp (e : OEdge B σ) := (hpayload e).choose_spec
  let q (e : OEdge B σ) : Path G (n+1) := (hp e).2.2.choose
  have hq (e : OEdge B σ) := (hp e).2.2.choose_spec
  have hpi : Function.Injective p := by
    intro e e' hee
    have hedges : s(old (OEdge.left σ e),old (OEdge.right σ e)) =
        s(old (OEdge.left σ e'),old (OEdge.right σ e')) := by
      exact (hp e).2.1.trans (by rw [show (hpayload e).choose = (hpayload e').choose from hee]; exact (hp e').2.1.symm)
    rcases Sym2.eq_iff.mp hedges with h | h
    · exact Subtype.ext (Prod.ext (old.injective h.1) (old.injective h.2))
    · have hc := congrArg σ (old.injective h.1)
      simp only [OEdge.left_color,OEdge.right_color] at hc
      cases hc
  let C : PhysicalEnvelope (G := G) σ n := {
    old := old
    apex := apex
    roots_separate := hsep
    path := q
    endpoints := fun e => (hq e).2
    interior_old := by
      intro e v hv
      rw [(hq e).1] at hv
      exact middle_avoids_branches S χ hr ⟨p e,(hp e).1⟩ (f v) hv
    interior_apex := by
      intro e c hv
      rw [(hq e).1] at hv
      have hz := middle_ne_first (p e) hv
      have hw := middle_ne_last (p e) hv
      rw [(he (p e) (hp e).1).1] at hz
      rw [(he (p e) (hp e).1).2] at hw
      dsimp [apex] at hz hw
      split_ifs at hz hw <;> contradiction
    disjoint := by
      intro e e' hne
      rw [(hq e).1,(hq e').1]
      exact not_not.mp ((not_or.mp (hi (hp e).1 (hp e').1 (fun h => hne (hpi h)))).2)
    arms := harms }
  exact ⟨C.copy⟩

end Erdos571.SplitApex.Open
