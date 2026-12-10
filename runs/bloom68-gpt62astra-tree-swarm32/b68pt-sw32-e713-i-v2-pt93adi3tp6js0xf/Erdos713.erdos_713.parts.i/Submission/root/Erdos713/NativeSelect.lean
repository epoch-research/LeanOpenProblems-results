import Submission.Erdos713.NativeData
import Submission.Erdos713.PPathGuard

/-! # Native path and role certificates assembled from finite analytic data -/

namespace E713.NativeData
open Finset PPath RoleSelect RoleMate NativeSpec
open scoped Classical BigOperators
variable {F : Pattern} {k t : ℕ} {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    {ι : V ↪ W} {G : SimpleGraph W} [DecidableRel G.Adj]

abbrev weightAt (B : NativeData F k t ι G) (R : F.Role → V) (e : F.IEdge) :=
  B.raw (R (.inr (F.right e))) (R (.inl (F.left e)))

/-- All incidence traces, with simultaneous weight, separation, and spectator guarantees. -/
theorem routes (B : NativeData F k t ι G) :
    ∃ (a : F.Role ↪ V) (r : F.IEdge → Trace k V),
      Selected a B.pin B.near (B.weightAt a) r ∧
      (∀ e, Good B.pin B.near (a (.inr (F.right e))) (a (.inl (F.left e))) (r e)) ∧
      ∀ i j, i ≠ j → loss B.Δ B.N B.ctl B.near (a i) (a j) ≤ B.δ := by
  classical
  refine route_good F k B.pin B.near B.raw (fun _ _ x y ↦ loss B.Δ B.N B.ctl B.near x y)
    (u k) (v k B.q) B.J B.p B.C B.γ B.δ B.c B.m (me k B.q B.J _ B.C) (mm B.q B.J _)
    B.pnonneg B.Cpos B.γnonneg B.δpos B.cnonneg B.mnonneg B.nonneg B.total B.clean
    (fun a b r _ ↦ coreSet_card_le r) ?_ B.nearWidth B.hitCore B.hitMark le_rfl ?_
    (fun _ _ x y ↦ loss_nonneg B.Δpos.le _ _ _ x y) (fun _ _ _ x ↦ avg_loss B.Δpos B.N B.ctl B.near _ _ x
      (B.deg _) (B.ctlWidth _) B.nearWidth) B.gap B.traceRoom
  · intro a b r _
    apply markSet_card_le
    intro j
    exact (card_union_le ..).trans (by
      have h₁ := B.pinWidth (r j).2.2.2 (r j).2.1
      have h₂ := B.pinWidth (r j).2.2.2 (r j).2.2.1
      omega)
  · unfold mm; positivity

/-- The concrete role certificates that conform to the labels of the selected traces. -/
abbrev RolePicks (B : NativeData F k t ι G) (a : F.Role ↪ V) (r : F.IEdge → Trace k V) :=
  Picks (fun i ↦ B.N (a i)) (fun i z l ↦ LinkConfig G l (ι (a i)) z) (fun {_ _ _} e ↦ e.supportList)
    (len t) (preMateSet ι a r) (testerUnion B.pin r)

/-- Convert the local link rerouting and unsafe-candidate bounds into all required role books. -/
theorem role_picks (B : NativeData F k t ι G) (a : F.Role ↪ V) (r : F.IEdge → Trace k V)
    (sel : Selected a B.pin B.near (B.weightAt a) r)
    (hbad : ∀ i j, i ≠ j → loss B.Δ B.N B.ctl B.near (a i) (a j) ≤ B.δ)
    (safe : V → Finset W → W → Prop)
    (hunsafe : ∀ x (S : Finset W), ((G.neighborFinset (ι x)).filter (fun z ↦ ¬safe x S z)).card ≤
      S.card * (1 + 2*B.s*(B.K+1)))
    (route : ∀ x z (S T U : Finset W) (e : LinkConfig G B.q (ι x) z),
      Disjoint e.supportList T → safe x S z → (∀ w ∈ S, ¬G.Adj z w) → S.card + T.card + U.card + 2*B.q ≤ B.K →
      ∃ e' : LinkConfig G (B.q-U.card) (ι x) z, Disjoint e'.supportList (S∪T∪U)) :
    Nonempty (B.RolePicks a r) := by
  refine picks_after_traces ι G sel B.N (fun x z l ↦ LinkConfig G l (ι x) z)
    (fun {_ _ _} e ↦ e.supportList) B.ctl safe B.Δ B.δ (len t) B.q B.q B.K B.s B.H B.D B.Δpos B.ambN B.ctlCert
    hbad (fun p b ↦ B.pinWidth _ _) B.dangerWidth B.light (fun x S _ _ ↦ hunsafe x S)
    B.reserve B.qrole B.mateRoom route (fun _ _ _ e h ↦ ⟨e.pickPrefix h,e.supportList_pickPrefix_subset h⟩)
    (fun _ _ e ↦ e.second_notMem_supportList) (fun _ _ e ↦ e.card_supportList.le)

end E713.NativeData
