import Submission.SmallBounds

/-!
# A maximality certificate for the 12-vertex cube-free coloring

We prove that the explicit 12-vertex coloring of `SmallBounds` cannot be
extended by even one vertex without creating a monochromatic, ordinary copy
of the 3-cube.  In fact, the new copy contains the added vertex.

The certificate consists of 21 triples of old vertices.  For each triple,
there is an explicitly exhibited copy of `Q₃` minus one vertex whose missing
vertex has precisely that triple as its neighborhood.  The 21 corresponding
clauses in the 11 relevant new-edge colors are inconsistent; Lean checks this
small finite Boolean statement by `decide +kernel`.  The lower-bound graph
itself is the one independently verified in `SmallBounds`.

This proves maximality of that one coloring (and all of its relabelings), not
that every 12-vertex cube-free coloring is isomorphic to it.  It therefore does
not establish `R(Q₃) ≤ 13` or any uniform upper bound.

Lidický and Pfender, *Semidefinite Programming and Ramsey Numbers*,
arXiv:1704.03592, report the equality `R(Q₃,Q₃) = 13` by complete enumeration.
-/

namespace Erdos181Partial

open SimpleGraph

/-- A non-induced copy whose image contains the specified vertex. -/
def CubeAt {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ f : (hypercube 3).Copy G, ∃ u, f u = v

/-- Cube vertices, ordered as `000, 100, 010, 001, 110, 101, 011, 111`. -/
private def shellVertex : Fin 8 → Fin 3 → Bool :=
  ![![false, false, false], ![true, false, false],
    ![false, true, false], ![false, false, true],
    ![true, true, false], ![true, false, true],
    ![false, true, true], ![true, true, true]]

private theorem shellVertex_bijective : Function.Bijective shellVertex := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · decide +kernel
  · simp

private noncomputable def shellEquiv : Fin 8 ≃ (Fin 3 → Bool) :=
  Equiv.ofBijective shellVertex shellVertex_bijective

private def shellAdjacent (i j : Fin 8) : Prop :=
  (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3)) ∨
  (i = 1 ∧ (j = 0 ∨ j = 4 ∨ j = 5)) ∨
  (i = 2 ∧ (j = 0 ∨ j = 4 ∨ j = 6)) ∨
  (i = 3 ∧ (j = 0 ∨ j = 5 ∨ j = 6)) ∨
  (i = 4 ∧ (j = 1 ∨ j = 2 ∨ j = 7)) ∨
  (i = 5 ∧ (j = 1 ∨ j = 3 ∨ j = 7)) ∨
  (i = 6 ∧ (j = 2 ∨ j = 3 ∨ j = 7)) ∨
  (i = 7 ∧ (j = 4 ∨ j = 5 ∨ j = 6))

private theorem shell_adj_iff : ∀ i j : Fin 8,
    (hypercube 3).Adj (shellVertex i) (shellVertex j) ↔ shellAdjacent i j := by
  change ∀ i j : Fin 8,
    (Finset.univ.filter fun k : Fin 3 => shellVertex i k ≠ shellVertex j k).card = 1 ↔
      shellAdjacent i j
  unfold shellAdjacent
  decide +kernel

/-- The twelve listed edges are the edges of a cube, and extra edges are harmless. -/
theorem cube_at_of_shell {V : Type*} (G : SimpleGraph V)
    (v a b c x y z t : V)
    (hinj : Function.Injective ![v, a, b, c, x, y, z, t])
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hax : G.Adj a x) (hay : G.Adj a y)
    (hbx : G.Adj b x) (hbz : G.Adj b z)
    (hcy : G.Adj c y) (hcz : G.Adj c z)
    (htx : G.Adj t x) (hty : G.Adj t y) (htz : G.Adj t z) : CubeAt G v := by
  classical
  let lab : Fin 8 → V := ![v, a, b, c, x, y, z, t]
  have hedge (i j : Fin 8) (h : (hypercube 3).Adj (shellVertex i) (shellVertex j)) :
      G.Adj (lab i) (lab j) := by
    have h' := (shell_adj_iff i j).mp h
    fin_cases i <;> fin_cases j <;>
      simp_all [shellAdjacent, lab, hva.symm, hvb.symm, hvc.symm, hax.symm, hay.symm,
        hbx.symm, hbz.symm, hcy.symm, hcz.symm, htx.symm, hty.symm, htz.symm]
  let f : (hypercube 3).Copy G :=
    { toHom :=
        { toFun := fun q => lab (shellEquiv.symm q)
          map_rel' := by
            intro u w huw
            apply hedge
            have hs (q : Fin 3 → Bool) : shellVertex (shellEquiv.symm q) = q :=
              shellEquiv.apply_symm_apply q
            simpa only [hs] using huw }
      injective' := hinj.comp shellEquiv.symm.injective }
  refine ⟨f, shellVertex 0, ?_⟩
  simp [f, lab, shellEquiv]


/- A shell records the three neighbors `a,b,c` of the new vertex, the three
   intermediate vertices `x,y,z`, and the opposite vertex `t`. -/
private structure Shell where
  col : Bool
  a : Fin 12
  b : Fin 12
  c : Fin 12
  x : Fin 12
  y : Fin 12
  z : Fin 12
  t : Fin 12
  deriving DecidableEq

private def shells : List Shell := [
  ⟨true, 4, 6, 11, 0, 2, 8, 10⟩,
  ⟨true, 4, 5, 8, 2, 6, 7, 0⟩,
  ⟨true, 3, 7, 8, 4, 10, 0, 2⟩,
  ⟨true, 3, 6, 7, 4, 5, 8, 0⟩,
  ⟨true, 2, 6, 9, 4, 10, 0, 3⟩,
  ⟨true, 2, 6, 7, 4, 5, 8, 0⟩,
  ⟨true, 2, 4, 9, 0, 10, 6, 8⟩,
  ⟨true, 1, 5, 10, 0, 2, 3, 4⟩,
  ⟨true, 1, 4, 11, 0, 2, 3, 5⟩,
  ⟨false, 8, 9, 11, 1, 4, 5, 10⟩,
  ⟨false, 5, 7, 11, 10, 4, 6, 1⟩,
  ⟨false, 4, 7, 9, 10, 8, 1, 5⟩,
  ⟨false, 4, 6, 10, 11, 5, 7, 1⟩,
  ⟨false, 4, 5, 6, 8, 10, 11, 1⟩,
  ⟨false, 3, 5, 11, 8, 6, 4, 1⟩,
  ⟨false, 2, 8, 11, 9, 6, 4, 1⟩,
  ⟨false, 2, 4, 7, 8, 6, 10, 1⟩,
  ⟨false, 2, 3, 4, 6, 8, 9, 1⟩,
  ⟨false, 1, 6, 8, 7, 9, 3, 2⟩,
  ⟨false, 1, 5, 6, 8, 10, 11, 4⟩,
  ⟨false, 1, 4, 6, 8, 10, 11, 5⟩
]

/-- The color-specific adjacency on the fixed twelve vertices. -/
private def oldEdge (col : Bool) (a b : Fin 12) : Prop :=
  if col then twelveCubeRedAdj a b else a ≠ b ∧ ¬ twelveCubeRedAdj a b

private instance oldEdgeDecidable (col : Bool) (a b : Fin 12) : Decidable (oldEdge col a b) := by
  unfold oldEdge
  infer_instance

private def Shell.Valid (s : Shell) : Prop :=
  Function.Injective ![(12 : Fin 13), s.a.castSucc, s.b.castSucc, s.c.castSucc,
    s.x.castSucc, s.y.castSucc, s.z.castSucc, s.t.castSucc] ∧
  oldEdge s.col s.a s.x ∧ oldEdge s.col s.a s.y ∧
  oldEdge s.col s.b s.x ∧ oldEdge s.col s.b s.z ∧
  oldEdge s.col s.c s.y ∧ oldEdge s.col s.c s.z ∧
  oldEdge s.col s.t s.x ∧ oldEdge s.col s.t s.y ∧ oldEdge s.col s.t s.z

private instance shellValidDecidable (s : Shell) : Decidable s.Valid := by
  unfold Shell.Valid
  infer_instance

private def Shell.hit (q : Fin 12 → Bool) (s : Shell) : Bool :=
  (q s.a == s.col) && (q s.b == s.col) && (q s.c == s.col)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem shell_list_valid : shells.Forall Shell.Valid := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem shell_core : ∀ q : Fin 12 → Bool,
    shells.any (Shell.hit q) = true := by
  decide +kernel


private def hostColor (G : SimpleGraph (Fin 13)) (col : Bool) : SimpleGraph (Fin 13) :=
  if col then G else Gᶜ

/-- Every extension of the exhibited 12-vertex coloring contains a monochromatic
cube through the new vertex. No condition is imposed on the new edges. -/
theorem twelve_coloring_extension_forces_rooted_cube (G : SimpleGraph (Fin 13))
    (hG : G.comap Fin.castSucc = twelveCubeColoring) :
    CubeAt G 12 ∨ CubeAt Gᶜ 12 := by
  classical
  have hold (i j : Fin 12) : G.Adj i.castSucc j.castSucc ↔ twelveCubeRedAdj i j := by
    change (G.comap Fin.castSucc).Adj i j ↔ twelveCubeColoring.Adj i j
    rw [hG]
  let q : Fin 12 → Bool := fun i => decide (G.Adj 12 i.castSucc)
  obtain ⟨s, hs, hhit⟩ := List.any_eq_true.mp (shell_core q)
  have hvalid : s.Valid := List.forall_iff_forall_mem.mp shell_list_valid s hs
  have hhit' : q s.a = s.col ∧ q s.b = s.col ∧ q s.c = s.col := by
    simpa [Shell.hit, and_assoc] using hhit
  have old_adj (i j : Fin 12) (e : oldEdge s.col i j) :
      (hostColor G s.col).Adj i.castSucc j.castSucc := by
    cases hc : s.col with
    | true =>
        have e' : twelveCubeRedAdj i j := by simpa [oldEdge, hc] using e
        simpa [hostColor, hc] using (hold i j).mpr e'
    | false =>
        have e' : i ≠ j ∧ ¬ twelveCubeRedAdj i j := by simpa [oldEdge, hc] using e
        have hcompl : Gᶜ.Adj i.castSucc j.castSucc := by
          rw [SimpleGraph.compl_adj]
          exact ⟨(Fin.castSucc_injective 12).ne e'.1, fun hadj => e'.2 ((hold i j).mp hadj)⟩
        simpa [hostColor, hc] using hcompl
  have new_adj (i : Fin 12) (e : q i = s.col) :
      (hostColor G s.col).Adj 12 i.castSucc := by
    cases hc : s.col with
    | true =>
        change G.Adj 12 i.castSucc
        have : q i = true := by simpa [hc] using e
        simpa [q] using this
    | false =>
        change Gᶜ.Adj 12 i.castSucc
        have hnot : ¬ G.Adj 12 i.castSucc := by
          have : q i = false := by simpa [hc] using e
          simpa [q] using this
        rw [SimpleGraph.compl_adj]
        exact ⟨(Fin.castSucc_ne_last i).symm, hnot⟩
  rcases hvalid with ⟨hinj, hax, hay, hbx, hbz, hcy, hcz, htx, hty, htz⟩
  have hcub : CubeAt (hostColor G s.col) 12 :=
    cube_at_of_shell (hostColor G s.col) 12 s.a.castSucc s.b.castSucc s.c.castSucc
      s.x.castSucc s.y.castSucc s.z.castSucc s.t.castSucc hinj
      (new_adj _ hhit'.1) (new_adj _ hhit'.2.1) (new_adj _ hhit'.2.2)
      (old_adj _ _ hax) (old_adj _ _ hay) (old_adj _ _ hbx) (old_adj _ _ hbz)
      (old_adj _ _ hcy) (old_adj _ _ hcz) (old_adj _ _ htx) (old_adj _ _ hty)
      (old_adj _ _ htz)
  cases hc : s.col with
  | true => left; simpa [hostColor, hc] using hcub
  | false => right; simpa [hostColor, hc] using hcub

/-- Forgetting the new vertex, every extension has an ordinary monochromatic cube. -/
theorem twelve_coloring_extension_forces_cube (G : SimpleGraph (Fin 13))
    (hG : G.comap Fin.castSucc = twelveCubeColoring) :
    (hypercube 3).IsContained G ∨ (hypercube 3).IsContained Gᶜ := by
  rcases twelve_coloring_extension_forces_rooted_cube G hG with h | h
  · exact Or.inl ⟨h.choose⟩
  · exact Or.inr ⟨h.choose⟩

#print axioms twelve_coloring_extension_forces_rooted_cube
#print axioms twelve_coloring_extension_forces_cube

end Erdos181Partial
