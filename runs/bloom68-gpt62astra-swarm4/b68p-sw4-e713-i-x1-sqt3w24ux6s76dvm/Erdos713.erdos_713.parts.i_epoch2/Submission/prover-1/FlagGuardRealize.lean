import Submission.FlagRouteNodes
import Submission.FlagRoutePack

/-! # From an ordinary-label-disjoint route to the guarded graph

Specialization of the guarded core/book construction in `FlagRoutingEmbed713` to the
actual active states of a `FlagWalk.Complex`. No bipartiteness of the host is used.
The returned (non-induced) copy even preserves slot coordinates and station lines. -/
namespace FlagWalk
open Finset SimpleGraph Function FlagGraph713

private def coreName {k : ℕ} : CP k ⊕ CL k → (RouteNode k × Bool) ⊕ Option (Fin 2)
  | .inl none => .inr none
  | .inl (some s) => .inl (.inl s, false)
  | .inr (.inl s) => .inl (.inl s, true)
  | .inr (.inr (.inl l)) => .inl (.inr l, true)
  | .inr (.inr (.inr d)) => .inr (some d)

private theorem coreName_inj (k : ℕ) : Injective (coreName (k := k)) := by
  rintro ((_ | p) | s | l | d) ((_ | q) | t | m | e) h <;> simp_all [coreName]

private def hingeValue {V : Type*} (z d₀ d₁ : V) : Option (Fin 2) → V
  | none => z
  | some i => if i = 0 then d₀ else d₁

private theorem hingeValue_inj {V : Type*} {z d₀ d₁ : V} (h : z ≠ d₀) (h' : z ≠ d₁) (h'' : d₀ ≠ d₁) :
    Injective (hingeValue z d₀ d₁) := by
  rintro (_|i) (_|j) e <;> (try fin_cases i) <;> (try fin_cases j) <;>
    simp_all [hingeValue, Ne.symm h, Ne.symm h', Ne.symm h'']

/-- Place the hinge without touching *either* coordinate of *any* route node. -/
private theorem place_core {V : Type*} {G : SimpleGraph V} {k : ℕ} (C : Complex G)
    (fresh : Fresh C (guardBudget k)) (r : FlagRoute C k) :
    ∃ old : CP k ⊕ CL k ↪ V,
      (∀ p l, core k p l → G.Adj (old (.inl p)) (old (.inr l))) ∧
      (∀ l, ∃ x, (x, old (.inr l)) ∈ C.flags) ∧
      (∀ s, old (.inl (some s)) = (r.route (.inl s)).val.1 ∧ old (.inr (.inl s)) = (r.route (.inl s)).val.2) ∧
      ∀ l, old (.inr (.inr (.inl l))) = (r.route (.inr l)).val.2 := by
  classical
  let base : RouteNode k × Bool ↪ V := ⟨labels C r.route, r.disjoint⟩
  let T := univ.map base
  have room : T.card + 1 ≤ guardBudget k := by
    simp only [T, card_map, card_univ, Fintype.card_prod, Fintype.card_bool, guardBudget]; omega
  let a : RouteNode k := .inl (.inl 0)
  let f := r.route a
  obtain ⟨q, hq, _, qout⟩ := fresh f T (by omega)
  let g : C.F := ⟨(f.val.1, q.val.2), hq.1⟩
  obtain ⟨w, hw, wo₁, wo₂⟩ := fresh g (insert q.val.2 T) ((card_insert_le ..).trans room)
  simp only [mem_insert, not_or] at wo₁ wo₂
  have apart := hingeValue_inj wo₁.1 (C.inc _ w.prop).ne (Ne.symm wo₂.1)
  let hinge := hingeValue w.val.1 q.val.2 w.val.2
  have out : ∀ d, hinge d ∉ T := by
    rintro (_|i)
    · exact wo₁.2
    · dsimp only [hinge, hingeValue]; split <;> first | exact qout | exact wo₂.2
  have sep (i) (d) : base i ≠ hinge d := fun h => out d (mem_map.mpr ⟨i, mem_univ _, h⟩)
  let old : CP k ⊕ CL k ↪ V := ⟨(Sum.elim base hinge) ∘ coreName,
    (base.injective.sumElim apart sep).comp (coreName_inj k)⟩
  have square (d : Fin 2) : (f.val.1, hinge (some d)) ∈ C.flags ∧ (w.val.1, hinge (some d)) ∈ C.flags := by
    dsimp only [hinge, hingeValue]; split
    · exact ⟨g.prop,hw.2⟩
    · exact ⟨hw.1,w.prop⟩
  refine ⟨old, ?_, ?_, fun _ => ⟨rfl,rfl⟩, fun _ => rfl⟩
  · rintro (_|p) (t|l|d) h
    · exact h.elim
    · exact h.elim
    · exact C.inc _ (square d).2
    · change p = t ∨ forward p t ∨ forward t p at h
      rcases h with rfl | pf | tf
      · exact C.inc _ (r.route (.inl p)).prop
      · exact C.inc _ (r.linked (i := .inl p) (j := .inl t) pf).1
      · exact C.inc _ (r.linked (i := .inl t) (j := .inl p) tf).2
    · rcases p with i|⟨e,j⟩
      · exact h.elim
      · exact C.inc _ (r.linked (i := .inl (.inr (e,j))) (j := .inr l) h).1
    · rcases p with i|⟨e,j⟩
      · change i = 0 at h; subst i; exact C.inc _ (square d).1
      · exact h.elim
  · rintro (s|l|d)
    · exact ⟨_, (r.route (.inl s)).prop⟩
    · exact ⟨_, (r.route (.inr l)).prop⟩
    · exact ⟨_, (square d).1⟩

private abbrev SpineNames (P L : Type*) := (P ⊕ L) ⊕ L × Unit
private abbrev BookNames (P L : Type*) (s : ℕ) := SpineNames P L ⊕ (L × Fin s) × Bool

private def guardName {P L : Type*} {s : ℕ} : GP P L s ⊕ GLine L s → BookNames P L s
  | .inl (.inl p) => .inl (.inl (.inl p))
  | .inl (.inr (l, none)) => .inl (.inr (l, ()))
  | .inl (.inr (l, some i)) => .inr ((l,i), false)
  | .inr (.inl l) => .inl (.inl (.inr l))
  | .inr (.inr (l,i)) => .inr ((l,i), true)

private theorem guardName_inj {P L : Type*} (s : ℕ) : Injective (@guardName P L s) := by
  rintro ((p|⟨g,_|i⟩)|l|⟨m,j⟩) ((q|⟨a,_|b⟩)|c|⟨d,e⟩) h <;> simp_all [guardName]

private theorem coord_inj {V : Type*} {f : V × V} (h : f.1 ≠ f.2) : Injective (flagCoord f) := by
  rintro (_|_) (_|_) e <;> simp_all [flagCoord, Ne.symm h]

/-- Every rooted core line gets a fresh spine and all its private square pages.
A page is given by a fresh opposite flag; its two cross incidences need not be transitions. -/
theorem copy_guarded_of_active {P L V : Type*} [Fintype P] [Fintype L] {G : SimpleGraph V}
    (C : Complex G) {M s : ℕ} (fresh : Fresh C M) (R : P → L → Prop) (old : P ⊕ L ↪ V)
    (budget : Fintype.card (P ⊕ L) + Fintype.card L * (1 + 2*s) ≤ M)
    (inc : ∀ p l, R p l → G.Adj (old (.inl p)) (old (.inr l)))
    (root : ∀ l, ∃ x, (x, old (.inr l)) ∈ C.flags) :
    ∃ f : (guarded R s).Copy G, (∀ p, f (.inl (.inl p)) = old (.inl p)) ∧
      ∀ l, f (.inr (.inl l)) = old (.inr l) := by
  classical
  let ok (l : L) (b : Unit → V) := (b (), old (.inr l)) ∈ C.flags
  have room₁ : Fintype.card (P ⊕ L) + Fintype.card L * Fintype.card Unit ≤ M := by
    simpa only [Fintype.card_unit, mul_one] using le_trans (Nat.add_le_add_left
      (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+2*s)) _) budget
  obtain ⟨sp, keep, active⟩ := pack_tuples old ok M room₁ (by
    intro l T hT
    obtain ⟨x,hx⟩ := root l
    obtain ⟨q,hq,hout,_⟩ := fresh ⟨_,hx⟩ T hT
    exact ⟨⟨fun _ => q.val.1, fun _ _ _ => Subsingleton.elim ..⟩, hq.2, fun _ => hout⟩)
  let spine (l : L) : C.F := ⟨(sp (.inr (l, ())), old (.inr l)),active l⟩
  let pg (t : L × Fin s) (b : Bool → V) := (b false, b true) ∈ C.flags ∧
    (sp (.inr (t.1,())), b true) ∈ C.flags ∧ (b false,old (.inr t.1)) ∈ C.flags
  have room₂ : Fintype.card (SpineNames P L) + Fintype.card (L × Fin s) * Fintype.card Bool ≤ M := by
    convert budget using 1
    simp [SpineNames, Fintype.card_sum, Fintype.card_prod]; ring
  obtain ⟨all, keep', steps⟩ := pack_tuples sp pg M room₂ (by
    intro t T hT
    obtain ⟨q,hq,qa,qb⟩ := fresh (spine t.1) T hT
    exact ⟨⟨flagCoord q.val,coord_inj (C.inc _ q.prop).ne⟩, ⟨q.prop,hq.1,hq.2⟩, by rintro (_|_) <;> assumption⟩)
  let f := all ∘ guardName (P := P) (L := L) (s := s)
  have cross (a : GP P L s) (b : GLine L s) (h : gRel R s a b) : G.Adj (f (.inl a)) (f (.inr b)) := by
    rcases a with p|⟨g,_|i⟩ <;> rcases b with l|⟨l,j⟩
    · simpa [f, guardName, keep', keep] using inc p l h
    · exact h.elim
    · change g = l at h; subst l; simpa [f, guardName, keep', keep] using C.inc _ (active g)
    · change g = l at h; subst l
      simpa [f, guardName, keep'] using C.inc _ (steps (g,j)).2.1
    · change g = l at h; subst l
      simpa [f, guardName, keep', keep] using C.inc _ (steps (g,i)).2.2
    · change g=l ∧ i=j at h; obtain ⟨rfl,rfl⟩ := h
      exact C.inc _ (steps (g,i)).1
  refine ⟨⟨⟨f, ?_⟩, all.injective.comp (guardName_inj s)⟩, fun p => ?_, fun l => ?_⟩
  · rintro (a|b) (p|l) h
    · exact h.elim
    · exact cross a l h
    · exact (cross p b h).symm
    · exact h.elim
  · exact (keep' _).trans (keep _)
  · exact (keep' _).trans (keep _)

/-- An actual graph copy agreeing with the route where the concrete core uses it. -/
theorem copy_of_flagRoute {V : Type*} {G : SimpleGraph V} {k : ℕ} (C : Complex G)
    (fresh : Fresh C (guardBudget k)) (r : FlagRoute C k) :
    ∃ f : (H k).Copy G,
      (∀ s, f (.inl (.inl (some s))) = (r.route (.inl s)).val.1 ∧
            f (.inr (.inl (.inl s))) = (r.route (.inl s)).val.2) ∧
      ∀ l, f (.inr (.inl (.inr (.inl l)))) = (r.route (.inr l)).val.2 := by
  obtain ⟨old, inc, root, slots, stations⟩ := place_core C fresh r
  have bud : Fintype.card (CP k ⊕ CL k) + Fintype.card (CL k) * (1 + 2*pages k) ≤ guardBudget k := by
    simp only [guardBudget, Nat.add_le_add_iff_right]
    simp [RouteNode, CP, CL, Fintype.card_sum]; omega
  obtain ⟨f,hp,hl⟩ := copy_guarded_of_active C fresh (core k) old bud inc root
  exact ⟨f, fun s => ⟨(hp _).trans (slots s).1, (hl _).trans (slots s).2⟩,
    fun l => (hl _).trans (stations l)⟩

theorem contained_of_flagRoute {V : Type*} {G : SimpleGraph V} {k : ℕ} (C : Complex G)
    (fresh : Fresh C (guardBudget k)) (r : FlagRoute C k) : H k ⊑ G :=
  ⟨(copy_of_flagRoute C fresh r).choose⟩

end FlagWalk
