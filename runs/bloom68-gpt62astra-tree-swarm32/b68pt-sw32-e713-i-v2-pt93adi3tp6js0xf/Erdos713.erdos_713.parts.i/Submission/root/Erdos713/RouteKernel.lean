import Submission.Erdos713.TraceChoose
import Submission.Erdos713.RoleTupleSelection
import Submission.Erdos713.Spectator

/-! # Joint role and path selection from a normalized route kernel -/
namespace E713.RoleSelect
open Finset E713.PPath
open scoped BigOperators Classical
variable {V W : Type*} [Fintype V] [Nonempty V] [DecidableEq V] [DecidableEq W]
set_option maxHeartbeats 400000
/-- Select all roles and their internally clean traces. The trace is oriented from the
right role (its initial endpoint) to the left role (its final connector endpoint).
`mw` is already normalized by `|V|`. -/
theorem route_kernel (F : Pattern) (k : ℕ) (marks : V → V → Finset W) (near : W → Finset V)
    (mw : V → V → Trace k V → ℝ) (lossM : F.Role → F.Role → V → V → ℝ)
    (u v J : ℕ) (p C γ δ c m βE βM : ℝ)
    (hp : 0 ≤ p) (hC : 0 < C) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hμ : ∀ x y r, 0 ≤ mw x y r) (ht : ∀ x y, (∑ r, mw x y r) ≤ C)
    (hd : p ≤ 𝔼 x, 𝔼 y, ∑ r, mw y x r)
    (hg : ∀ x y r, 0 < mw x y r → Good marks near x y r)
    (hu : ∀ x y r, 0 < mw x y r → (coreSet r).card ≤ u)
    (hv : ∀ x y r, 0 < mw x y r → (markSet marks r).card ≤ v)
    (hJ : ∀ w, (near w).card ≤ J)
    (hcore : ∀ x y z, evMass (mw x y) (fun r ↦ z ∈ coreSet r) ≤ c)
    (hmark : ∀ x y w, x ∉ near w → y ∉ near w → evMass (mw x y) (fun r ↦ w ∈ markSet marks r) ≤ m)
    (hβE : (((v : ℝ) * J / Fintype.card V) * C) ≤ βE)
    (hβM : 0 ≤ βM) (hM0 : ∀ r s x z, 0 ≤ lossM r s x z)
    (hM : ∀ r s, r ≠ s → ∀ x, (𝔼 z, lossM r s x z) ≤ βM)
    (gap : γ + (Fintype.card F.Role : ℝ)^2 / (Fintype.card V : ℝ) +
        ((F.edgeCount : ℝ)*(Fintype.card F.Role : ℝ)*βE + (Fintype.card F.Role : ℝ)^2*βM)/δ <
      (p/C)^((F.leftSize*F.rightSize)*F.edgeCount))
    (room : ((Fintype.card F.Role : ℝ) + F.edgeCount*u)*c + F.edgeCount*v*m +
      (Fintype.card F.Role : ℝ)*δ < γ*C) :
    ∃ (a : F.Role ↪ V) (routes : F.IEdge → Trace k V),
      Selected a marks near (fun e ↦ mw (a (.inr (F.right e))) (a (.inl (F.left e)))) routes ∧
      ∀ r s, r ≠ s → lossM r s (a r) (a s) ≤ δ := by
  classical
  let K (x y : V) := ∑ r, mw y x r
  let L (x y z : V) := evMass (mw y x) (fun r ↦ ∃ w ∈ markSet marks r, z ∈ near w)
  have hK (x y : V) : 0 ≤ K x y ∧ K x y ≤ C := ⟨sum_nonneg (fun _ _ ↦ hμ ..), ht y x⟩
  have hL (x y z : V) : 0 ≤ L x y z := by
    unfold L evMass
    refine sum_nonneg fun r _ ↦ ?_
    split_ifs <;> first | exact hμ .. | exact le_refl 0
  have hLs (x y : V) : (𝔼 z, L x y z) ≤ βE := by
    refine le_trans ?_ hβE
    unfold L evMass
    refine le_trans (le_of_eq ?_) (spectator_marks (V := V) (X := Trace k V)
      (mw y x) (markSet marks) near v J (hμ y x) (ht y x) (hv y x) hJ)
    apply Finset.expect_congr rfl
    intro z _
    apply sum_congr rfl
    intro r _
    by_cases hs : ∃ w ∈ markSet marks r, z ∈ near w <;> simp [hs]
  have hLe (x y z : V) (hz : z = x ∨ z = y) : L x y z = 0 := by
    unfold L evMass
    refine sum_eq_zero fun r _ ↦ ?_
    split_ifs with hr
    · obtain ⟨w,hw,hz'⟩ := hr
      by_contra hpos
      have hgr := hg y x r ((hμ y x r).lt_of_ne' hpos)
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hw
      exact hz.elim (fun h ↦ (hgr.light i w hi).2 (h ▸ hz')) (fun h ↦ (hgr.light i w hi).1 (h ▸ hz'))
    · rfl
  have hβ0 : 0 ≤ βE := le_trans (by positivity) hβE
  obtain ⟨a,haK,haE,haM⟩ :=
    select_role_tuple F K (fun _ _ ↦ L) lossM p C γ δ βE βM hp hC hγ hδ hβ0 hβM
      hK hd (fun _ _ ↦ hL) hM0 (fun _ _ _ _ ↦ hLs) hM gap
  let μ (e : F.IEdge) := mw (a (.inr (F.right e))) (a (.inl (F.left e)))
  have hE (e : F.IEdge) (z : F.Role) :
      L (a (.inl (F.left e))) (a (.inr (F.right e))) (a z) ≤ δ := by
    by_cases hx : z = .inl (F.left e)
    · rw [hLe _ _ _ (Or.inl (congrArg a hx))]; exact hδ.le
    by_cases hy : z = .inr (F.right e)
    · rw [hLe _ _ _ (Or.inr (congrArg a hy))]; exact hδ.le
    exact haE e z hx hy
  obtain ⟨rs,hrs⟩ := choose_traces a marks near μ (γ*C) c m δ u v
    (fun _ ↦ hμ _ _) haK hc hm (fun _ ↦ hu _ _) (fun _ ↦ hv _ _) (fun _ ↦ hcore _ _)
    (fun _ w hl hr ↦ hmark _ _ w hr hl) hE room
  exact ⟨a,rs,hrs,haM⟩
end E713.RoleSelect
