import Submission.Erdos713.TraceChoose
import Submission.Erdos713.TraceCaps

/-! From selected private runs, compile the original tester pools and bare-core separation. -/

namespace E713.PPath

open Pattern

variable {F : Pattern} {k : ℕ} {V W : Type*}

/-- The original tester pool at one specified wing of one gate. Its points are
in the ambient `W`; in particular they are *not* assumed to lie in the restricted `V`. -/
def wingSet (marks : V → V → Finset W) (r : F.IEdge → Trace k V)
    (p : F.IEdge × Fin k) (s : Bool) : Finset W :=
  marks (locals (r p.1) (p.2,.center)) (locals (r p.1) (p.2,.wing s))

/-- Both wing pools together are one gate block. No internal separation is claimed. -/
def gateSet [DecidableEq W] (marks : V → V → Finset W) (r : F.IEdge → Trace k V)
    (p : F.IEdge × Fin k) : Finset W := mr marks (r p.1 p.2)

def testerUnion [DecidableEq W] (marks : V → V → Finset W) (r : F.IEdge → Trace k V) : Finset W :=
  Finset.univ.biUnion fun e ↦ markSet marks (r e)

variable [DecidableEq W] {marks : V → V → Finset W} {r : F.IEdge → Trace k V}

theorem gateSet_eq (p : F.IEdge × Fin k) : gateSet marks r p =
    wingSet marks r p false ∪ wingSet marks r p true := rfl

theorem wingSet_subset (p : F.IEdge × Fin k) (s : Bool) :
    wingSet marks r p s ⊆ gateSet marks r p := by
  rw [gateSet_eq]; cases s <;> first | exact Finset.subset_union_left | exact Finset.subset_union_right

theorem gateSet_subset_markSet (p : F.IEdge × Fin k) :
    gateSet marks r p ⊆ markSet marks (r p.1) :=
  Finset.subset_biUnion_of_mem (fun j ↦ mr marks (r p.1 j)) (Finset.mem_univ p.2)

theorem markSet_subset_testerUnion (e : F.IEdge) :
    markSet marks (r e) ⊆ testerUnion marks r :=
  Finset.subset_biUnion_of_mem (fun i ↦ markSet marks (r i)) (Finset.mem_univ e)

theorem wingSet_subset_testerUnion (p : F.IEdge × Fin k) (s : Bool) :
    wingSet marks r p s ⊆ testerUnion marks r := (wingSet_subset p s).trans
      ((gateSet_subset_markSet p).trans (markSet_subset_testerUnion p.1))

variable [DecidableEq V] {near : W → Finset V} {roles : F.Role → V}
    {μ : F.IEdge → Trace k V → ℝ}

/-- The two wings of the *same* gate may conflict, but the combined pools at
different gates are disjoint, including gates on the same trace. -/
theorem Selected.gates_disjoint (h : Selected roles marks near μ r)
    (hg : ∀ e, Good marks near (roles (.inr (F.right e))) (roles (.inl (F.left e))) (r e)) :
    Pairwise (fun p q : F.IEdge × Fin k ↦ Disjoint (gateSet marks r p) (gateSet marks r q)) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ hne
  by_cases hed : e = f
  · subst f
    exact (hg e).sep i j (fun hij ↦ hne (hij ▸ rfl))
  · exact ((h.mark_sep e f hed).mono_left (gateSet_subset_markSet (e,i))).mono_right
      (gateSet_subset_markSet (f,j))

theorem Selected.wings_disjoint (h : Selected roles marks near μ r)
    (hg : ∀ e, Good marks near (roles (.inr (F.right e))) (roles (.inl (F.left e))) (r e))
    {p q : F.IEdge × Fin k} (hpq : p ≠ q) (s t : Bool) :
    Disjoint (wingSet marks r p s) (wingSet marks r q t) :=
  ((h.gates_disjoint hg hpq).mono_left (wingSet_subset _ _)).mono_right (wingSet_subset _ _)

/-- Lightness for every tester label, including at roles nonincident to its trace. -/
theorem Selected.tester_light (h : Selected roles marks near μ r) (u : F.Role) {w : W}
    (hw : w ∈ testerUnion marks r) : roles u ∉ near w := by
  obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp hw
  exact h.light e u w he

omit [DecidableEq V] in
/-- The total of the original tester labels is bounded by twice the number of
wing pools times their common capacity. -/
theorem testerUnion_card (q : ℕ)
    (hc : ∀ p s, (wingSet marks r p s).card ≤ 2*q) :
    (testerUnion marks r).card ≤ F.edgeCount * (k*(4*q)) := by
  apply allMarkSet_card_le marks r (4*q)
  intro e j
  have h := Finset.card_union_le (wingSet marks r (e,j) false) (wingSet marks r (e,j) true)
  change (wingSet marks r (e,j) false ∪ wingSet marks r (e,j) true).card ≤ _
  have h1 := hc (e,j) false; have h2 := hc (e,j) true
  omega

theorem Selected.coreSeparated (h : Selected roles marks near μ r)
    (hg : ∀ e, Good marks near (roles (.inr (F.right e))) (roles (.inl (F.left e))) (r e))
    (ι : V ↪ W) (M : F.Role → W) (hR : Function.Injective roles) (hM : Function.Injective M)
    (hf : ∀ u, M u ∉ preMateSet ι roles r) : CoreSeparated ι roles M r where
  role_inj := hR
  mate_inj := hM
  cell_inj e := (hg e).inj
  private_paths _ _ := h.core_sep _ _
  no_role e := by
    apply Finset.disjoint_left.mpr
    rintro x hx hrole
    obtain ⟨u,-,rfl⟩ := Finset.mem_image.mp hrole
    exact h.roles_free e u hx
  new_mates := hf

omit [DecidableEq V] [DecidableEq W] in
/-- A positive native weight forces each successive gate to be supported and
the final connector to be present. Set `localW j` to the gate factor evaluated
at `preAt a r j.castSucc` and `tailW` to the final cross-edge weight. -/
theorem wired_of_pos {ι : V ↪ W} {G : SimpleGraph W} {a b : V} {r : Trace k V}
    (localW : Fin k → ℝ) (tailW : ℝ) (hN : ∀ j, 0 ≤ localW j) (hT : 0 ≤ tailW)
    (hpos : 0 < (∏ j, localW j) * tailW)
    (hgate : ∀ j, 0 < localW j → ∀ s : Bool,
      G.Adj (ι (preAt a r j.castSucc)) (ι (locals r (j,.wing s))) ∧
      G.Adj (ι (locals r (j,.value))) (ι (locals r (j,.wing s))) ∧
      G.Adj (ι (locals r (j,.center))) (ι (locals r (j,.wing s))))
    (hend : 0 < tailW → G.Adj (ι (last a r)) (ι b)) : Wired ι G a b r := by
  have hj (j : Fin k) : 0 < localW j := lt_of_le_of_ne (hN j)
    (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hpos.ne') j (Finset.mem_univ _)).symm
  exact ⟨fun j s ↦ (hgate j (hj j) s).1, fun j s ↦ (hgate j (hj j) s).2.1,
    fun j s ↦ (hgate j (hj j) s).2.2, hend (lt_of_le_of_ne hT (right_ne_zero_of_mul hpos.ne').symm)⟩

end E713.PPath
