import Submission.Erdos713.PPath
import Submission.Erdos713.HubCompiler

/-! A private decorated run per incidence, together with controller mates,
compiles into the bare core of the equality-test graph. -/

namespace E713.PPath

open Pattern
variable {F : Pattern} {k : ℕ} {V W : Type*}

/-- The labels of all roles and on-run core slots, before any mate is installed. -/
def preMateSet [DecidableEq V] (ι : V ↪ W) (R : F.Role → V) (r : F.IEdge → Trace k V) :
    Finset W := ((Finset.univ.image R) ∪ Finset.univ.biUnion (fun e ↦ coreSet (r e))).map ι

/-- Attach a bare-core label to every core vertex. -/
def coreLabel (ι : V ↪ W) (R : F.Role → V) (M : F.Role → W) (r : F.IEdge → Trace k V) :
    Core F k → W
  | .role s => ι (R s)
  | .mate s => M s
  | .atCell e j c => ι (locals (r e) (j,c))

/-- Only core/core separation is required; the original critical book pools may
meet any of these labels. They are trimmed after all cores have been fixed. -/
structure CoreSeparated [DecidableEq V] (ι : V ↪ W) (R : F.Role → V) (M : F.Role → W)
    (r : F.IEdge → Trace k V) : Prop where
  role_inj : Function.Injective R
  mate_inj : Function.Injective M
  cell_inj : ∀ e, Function.Injective (locals (r e))
  private_paths : Pairwise fun e f ↦ Disjoint (coreSet (r e)) (coreSet (r f))
  no_role : ∀ e, Disjoint (coreSet (r e)) (Finset.univ.image R)
  new_mates : ∀ u, M u ∉ preMateSet ι R r

private theorem mem_coreSet [DecidableEq V] (r : Trace k V) (p : Fin k × Cell) :
    locals r p ∈ coreSet r := Finset.mem_image_of_mem _ (Finset.mem_univ _)

variable {ι : V ↪ W} {R : F.Role → V} {M : F.Role → W} {r : F.IEdge → Trace k V}

@[simp] theorem label_prev (e : F.IEdge) (j : Fin k) :
    coreLabel ι R M r (Core.prev e j) = ι (preAt (R (.inr (F.right e))) (r e) j.castSucc) := by
  by_cases hj : j.val = 0
  · have h0 : j.castSucc = 0 := Fin.ext hj
    simp [Core.prev, hj, coreLabel, h0, preAt]
  · let p : Fin k := ⟨j.val - 1, by omega⟩
    have hp : p.succ = j.castSucc := Fin.ext (show (j.val-1)+1 = j.val by omega)
    simp only [Core.prev, hj, ↓reduceDIte, coreLabel, locals]
    rw [← hp, preAt, Fin.cons_succ]

@[simp] theorem label_last (e : F.IEdge) :
    coreLabel ι R M r (Core.last k e) = ι (last (R (.inr (F.right e))) (r e)) := by
  by_cases hk : k = 0
  · subst k; simp [Core.last, coreLabel, last, preAt]
  · let p : Fin k := ⟨k-1, by omega⟩
    have hp : p.succ = Fin.last k := Fin.ext (show (k-1)+1 = k by omega)
    simp only [Core.last, hk, ↓reduceDIte, coreLabel, locals, last]
    rw [← hp, preAt, Fin.cons_succ]

theorem coreLabel_injective [DecidableEq V] (h : CoreSeparated ι R M r) :
    Function.Injective (coreLabel ι R M r) := by
  have hrole (s : F.Role) : ι (R s) ∈ preMateSet ι R r :=
    Finset.mem_map.mpr ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl⟩
  have hcell (e : F.IEdge) (p : Fin k × Cell) : ι (locals (r e) p) ∈ preMateSet ι R r :=
    Finset.mem_map.mpr ⟨_, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e, Finset.mem_univ _, mem_coreSet (r e) p⟩), rfl⟩
  have hrp (e : F.IEdge) (p : Fin k × Cell) (s : F.Role) : locals (r e) p ≠ R s := by
    intro hh
    exact Finset.disjoint_left.mp (h.no_role e) (mem_coreSet (r e) p)
      (hh ▸ Finset.mem_image_of_mem R (Finset.mem_univ s))
  intro a b hh
  cases a with
  | role a =>
    cases b with
    | role b => exact congrArg Core.role (h.role_inj (ι.injective hh))
    | mate b => simp only [coreLabel] at hh; exact (h.new_mates b (hh ▸ hrole a)).elim
    | atCell f l d => exact (hrp f (l,d) a (ι.injective hh).symm).elim
  | mate a =>
    cases b with
    | role b => simp only [coreLabel] at hh; exact (h.new_mates a (hh.symm ▸ hrole b)).elim
    | mate b => exact congrArg Core.mate (h.mate_inj hh)
    | atCell f l d => simp only [coreLabel] at hh; exact (h.new_mates a (hh.symm ▸ hcell f (l,d))).elim
  | atCell e j c =>
    cases b with
    | role b => exact (hrp e (j,c) b (ι.injective hh)).elim
    | mate b => simp only [coreLabel] at hh; exact (h.new_mates b (hh ▸ hcell e (j,c))).elim
    | atCell f l d =>
      have eqv : locals (r e) (j,c) = locals (r f) (l,d) := ι.injective hh
      by_cases hef : e = f
      · subst f
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.cell_inj e eqv)
        rfl
      · exact (Finset.disjoint_left.mp (h.private_paths hef) (mem_coreSet (r e) (j,c))
          (eqv ▸ mem_coreSet (r f) (l,d))).elim

/-- The graph incidences furnished by each positive-weight decorated run.
No disjointness is needed here. Ports are in the regularized vertex subset `V`
and the three edges at each wing are viewed in the ambient graph `G`. -/
structure Wired (ι : V ↪ W) (G : SimpleGraph W) (a b : V) (r : Trace k V) : Prop where
  old_wing : ∀ j s, G.Adj (ι (preAt a r j.castSucc)) (ι (locals r (j,.wing s)))
  new_wing : ∀ j s, G.Adj (ι (locals r (j,.value))) (ι (locals r (j,.wing s)))
  cell_book : ∀ j s, G.Adj (ι (locals r (j,.center))) (ι (locals r (j,.wing s)))
  final_edge : G.Adj (ι (last a r)) (ι b)

variable {G : SimpleGraph W}

theorem coreLabel_rel
    (hw : ∀ e : F.IEdge, Wired ι G (R (.inr (F.right e))) (R (.inl (F.left e))) (r e))
    (hm : ∀ u, G.Adj (ι (R u)) (M u)) :
    ∀ ⦃a b⦄, CoreArc F k a b → G.Adj (coreLabel ι R M r a) (coreLabel ι R M r b) := by
  intro a b h
  cases h with
  | book b =>
    cases b with
    | role u => exact hm u
    | tester e j s => exact (hw e).cell_book j s
  | oldWing e j s => rw [label_prev]; exact (hw e).old_wing j s
  | newWing e j s => exact (hw e).new_wing j s
  | cross e => rw [label_last]; exact (hw e).final_edge

/-- Apply the common `bareCopy` compiler to separated, wired private traces. -/
def traceBareCopy [DecidableEq V] (hs : CoreSeparated ι R M r)
    (hw : ∀ e : F.IEdge, Wired ι G (R (.inr (F.right e))) (R (.inl (F.left e))) (r e))
    (hm : ∀ u, G.Adj (ι (R u)) (M u)) : SimpleGraph.Copy (F.bareGraph k) G :=
  bareCopy (coreLabel ι R M r) (coreLabel_injective hs) (coreLabel_rel hw hm)

@[simp] theorem traceBareCopy_apply [DecidableEq V] (hs : CoreSeparated ι R M r)
    (hw : ∀ e : F.IEdge, Wired ι G (R (.inr (F.right e))) (R (.inl (F.left e))) (r e))
    (hm : ∀ u, G.Adj (ι (R u)) (M u)) (c : Core F k) :
    traceBareCopy hs hw hm c = coreLabel ι R M r c := rfl

end E713.PPath
