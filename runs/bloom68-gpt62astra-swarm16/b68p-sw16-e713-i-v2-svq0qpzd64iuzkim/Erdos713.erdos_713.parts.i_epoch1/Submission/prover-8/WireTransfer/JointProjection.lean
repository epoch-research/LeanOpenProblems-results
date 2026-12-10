import Submission.WireTransfer.JPRecover

/-! # Joint endpoint stars, terminal pins, and a genuine ordinary detour

`Joint` retains the seven actual macro witnesses. The ordinary embedding is
on **all 25** reserved roles, not on two separately colored copies of the
labels. `Family.jointOfGeneric` needs only the already-counted sample test;
`exists_joint` also retains arbitrary robustness predicates on those macros.
-/

namespace Erdos713.WT.JP

open WGeo

variable {P : Type*} [Fintype P] {q : ℕ}

/-- A joint realization with the ordinary footprint reserved before requesting
private routes. `left`, `right`, `terminal`, `pin` and `reserve` are actual
embeddings, all restrictions of `D.embedding ordinary`. -/
structure Joint (G : Plane P q) (F : Frame G.I) (r U V : P) where
  lookup : Lookup F U
  family : Family F r U V lookup
  D : ProjData F r U V
  ordinary : D.Ordinary

namespace Family

variable {G : Plane P q} {F : Frame G.I} {r U V : P} {T : Lookup F U} (K : Family F r U V T)

/-- One obligation: ordinary injectivity of the data we recovered, not an
assumed consistent collection of long and short state equalities. -/
def toJoint (h : K.data.Ordinary) : Joint G F r U V := ⟨T, K, K.data, h⟩

/-- Ready for frame selection: the sufficient genericity test is independent
of the chosen macro realizations and costs at most `454*q^5` triples per frame. -/
def jointOfGeneric (hi : ∀ p, ¬G.I p p) (hg : G.ProjGeneric F r U V) : Joint G F r U V :=
  K.toJoint (G.ordinary_of_projGeneric hi hg K.data)

end Family

namespace Joint

variable {G : Plane P q} {F : Frame G.I} {r U V : P} (J : Joint G F r U V)

/-- All 25 roles, with both sides in the *same* ordinary host. -/
def reserve : ProjRole ↪ P := J.D.embedding J.ordinary

/-- Both endpoint stars in one embedding. -/
def endpoints : (Bool × Slot 7) ↪ P :=
  ⟨fun k => J.reserve (.inl k), fun _ _ e => Sum.inl.inj (J.reserve.injective e)⟩

def left : Slot 7 ↪ P :=
  ⟨J.D.left, fun a b e => (Prod.mk.inj (show (false, a) = (false, b) from J.endpoints.injective e)).2⟩

def right : Slot 7 ↪ P :=
  ⟨J.D.right, fun a b e => (Prod.mk.inj (show (true, a) = (true, b) from J.endpoints.injective e)).2⟩

def terminal : Slot 3 ↪ P :=
  ⟨J.D.terminal, fun a b e => Sum.inl.inj (Sum.inr.inj (show (Sum.inr (.inl a) : ProjRole) =
    .inr (.inl b) from J.reserve.injective e))⟩

/-- `false = UZ`, `true = Z`. These are fresh *ordinary* labels. -/
def pin : Bool ↪ P :=
  ⟨J.D.pin, fun a b e => Sum.inr.inj (Sum.inr.inj (show (Sum.inr (.inr a) : ProjRole) =
    .inr (.inr b) from J.reserve.injective e))⟩

theorem endpoints_apart (a b : Slot 7) : J.left a ≠ J.right b :=
  J.endpoints.injective.ne (by simp : (false, a) ≠ (true, b))

theorem ends_terminal_apart (k : Bool × Slot 7) (s : Slot 3) : J.endpoints k ≠ J.terminal s :=
  J.reserve.injective.ne (by simp : (Sum.inl k : ProjRole) ≠ .inr (.inl s))

theorem ends_pin_apart (k : Bool × Slot 7) (d : Bool) : J.endpoints k ≠ J.pin d :=
  J.reserve.injective.ne (by simp : (Sum.inl k : ProjRole) ≠ .inr (.inr d))

theorem terminal_pin_apart (s : Slot 3) (d : Bool) : J.terminal s ≠ J.pin d :=
  J.reserve.injective.ne (by simp : (Sum.inr (.inl s) : ProjRole) ≠ .inr (.inr d))

/-- Point leaves at the left (row) endpoint, line leaves at the right
(pencil) endpoint, and point leaves at the last intermediate row. -/
theorem left_flag (i : Option (Fin 7)) : G.I (J.left (some i)) (J.left none) := J.D.x_r i

theorem right_flag (i : Option (Fin 7)) : G.I (J.right none) (J.right (some i)) := J.D.v_y i

theorem terminal_flag (i : Track) : G.I (J.terminal (some i)) (J.terminal none) := J.D.terminal_flags i

/-- The actual macros agree on the original ordered slots (equalities of
functions, so routes with these endpoint states transport without reordering). -/
theorem sec_A (s : Fin 6) : ⇑(J.family.sec s).d.A.lab = J.left ∘ liftSlot (secIndex s) :=
  J.family.sec_A J.D s

theorem sec_C (s : Fin 6) : ⇑(J.family.sec s).d.C.lab = Family.secRow J.D s := J.family.sec_C J.D s

theorem sec_B (s : Fin 6) : ⇑(J.family.sec s).B.lab = J.right ∘ liftSlot (secIndex s) :=
  J.family.sec_B J.D s

theorem term_A : ⇑J.family.term.d.A.lab = J.left ∘ liftSlot diag := J.family.term_A J.D

theorem term_C : J.family.term.d.C.lab = J.terminal :=
  Function.Embedding.ext (congrFun (J.family.term_C J.D))

theorem term_B_kept (s : Slot 3) (hs : s ≠ some (some 2)) :
    J.family.term.B.lab s = J.right (liftSlot diag s) := J.family.term_B_kept J.D s hs

/-- The retained links at the terminal are precisely the marked baseline,
X and Y. No assumption that `V tip` equals `VZ` at the fourth track. -/
theorem terminal_link (i : Track) (hi : i ≠ some 2) :
    G.I (J.terminal (some i)) (J.right (liftSlot diag (some i))) := by
  rw [← J.term_C, ← J.term_B_kept (some i) (fun e => hi (Option.some.inj e))]
  exact J.family.term.cb.link i

/-- Ordered three incidences, respecting the asymmetry of `I`. In ordinary
adjacency the middle one is traversed in reverse. -/
theorem detour :
    G.I (J.terminal (some (some 2))) (J.pin false) ∧ G.I (J.pin true) (J.pin false) ∧
      G.I (J.pin true) (J.right (liftSlot diag (some (some 2)))) :=
  ⟨J.D.tip_h, J.D.pt_ray 6, J.D.pt_out 6⟩

/-- It really is a missing terminal flag in the capped incidence relation:
`tip` and `Z` are distinct, while `UZ` and `VZ` are distinct. If also
`tip ∈ VZ` the two actual joins of this pair would have to coincide. -/
theorem not_last_flag : ¬G.I (J.terminal (some (some 2))) (J.right (liftSlot diag (some (some 2)))) := by
  intro h
  have el := G.line_unique (J.terminal_pin_apart (some (some 2)) true) J.detour.1 J.detour.2.1
    h J.detour.2.2
  exact J.ends_pin_apart (true, liftSlot diag (some (some 2))) false el.symm

/-- The actual unused fourth terminal output is a *different line* from the
right star's Z slot. It is not part of the roles reserved for the detour. -/
theorem terminal_wrong_output : J.family.term.B.leaf (some 2) ≠ J.right (liftSlot diag (some (some 2))) := by
  intro e
  apply J.not_last_flag
  rw [← J.term_C, ← e]
  exact J.family.term.cb.link (some 2)

/-- One-call host-facing pin/edge data. No symmetry of `G.I` is required:
only use the symmetry of actual ambient adjacency. -/
theorem host_flags (H : SimpleGraph P) (hI : G.I ≤ H.Adj) :
    (∀ b i, H.Adj (J.endpoints (b, none)) (J.endpoints (b, some i))) ∧
    (∀ i, H.Adj (J.terminal none) (J.terminal (some i))) ∧
    (∀ i, i ≠ some 2 → H.Adj (J.terminal (some i)) (J.endpoints (true, liftSlot diag (some i)))) ∧
    H.Adj (J.terminal (some (some 2))) (J.pin false) ∧ H.Adj (J.pin false) (J.pin true) ∧
      H.Adj (J.pin true) (J.endpoints (true, liftSlot diag (some (some 2)))) := by
  refine ⟨?_, fun i => (hI _ _ (J.terminal_flag i)).symm, fun i hi => hI _ _ (J.terminal_link i hi),
    hI _ _ J.detour.1, (hI _ _ J.detour.2.1).symm, hI _ _ J.detour.2.2⟩
  rintro (_ | _) i
  · exact (hI _ _ (J.left_flag i)).symm
  · exact hI _ _ (J.right_flag i)

end Joint

/-- Finite, pointwise interface for the selector. `long` and `short` can be
any desired route-resilience predicates. They hold on the stored macros, not
on possibly different representatives of their free-input fibers. -/
theorem exists_joint {G : Plane P q} {F : Frame G.I} {r U V : P} (T : Lookup F U)
    (hi : ∀ p, ¬G.I p p) (hg : G.ProjGeneric F r U V)
    (long : Fin 6 → Macro G.I → Prop) (short : Macro G.I → Prop)
    (hs : ∀ s, ∃ m, m.input = secInput F r U V s ∧ long s m)
    (ht : ∃ m, m.input = T.input r V ∧ short m) :
    ∃ J : Joint G F r U V, J.lookup = T ∧ (∀ s, long s (J.family.sec s)) ∧ short J.family.term := by
  obtain ⟨K, hL, hS⟩ := Family.exists_of_inputs long short hs ht
  exact ⟨K.jointOfGeneric hi hg, rfl, hL, hS⟩

end Erdos713.WT.JP
