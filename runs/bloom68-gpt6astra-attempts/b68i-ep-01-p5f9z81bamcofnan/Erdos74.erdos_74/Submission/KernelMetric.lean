import Submission.Core

/-! Elementary bounds on the component diameters after deleting an edge. -/

open SimpleGraph
namespace E74
namespace Kernel

universe u
variable {V : Type u}

/-- A diameter bound within each connected component; no connectedness is assumed. -/
def ComponentDiamBound (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ x y, G.Reachable x y → G.edist x y ≤ D

lemma componentDiamBound_of_diamBound {G : SimpleGraph V} {D : ℕ}
    (h : DiamBound G D) : ComponentDiamBound G D := fun x y _ => h x y

lemma exists_short_walk {G : SimpleGraph V} {x y : V} {D : ℕ}
    (h : G.edist x y ≤ D) : ∃ p : G.Walk x y, p.length ≤ D := by
  have hn : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hn
  exact ⟨p, by exact_mod_cast (hp ▸ h : (p.length : ℕ∞) ≤ D)⟩

/-- Every subsegment of a shortest walk realizes the distance of its endpoints. -/
lemma shortest_segment {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (hp : p.length = G.dist x y) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have h := length_eq_dist_of_subwalk hp
    (((p.drop i).isSubwalk_take (j-i)).trans (p.isSubwalk_drop i))
  have hlen : j-i ≤ p.length-i := Nat.sub_le_sub_right hj i
  simpa only [Walk.take_length, Walk.drop_length, inf_eq_left.mpr hlen,
    Walk.drop_getVert, Nat.add_sub_of_le hij] using h.symm

/-- A geodesic cannot visit more well-separated vertices than the number of covering balls. -/
lemma dist_le_of_cover {G : SimpleGraph V} {x y : V} {D : ℕ} (C : Finset V)
    (hxy : G.Reachable x y)
    (hcover : ∀ v, G.Reachable x v → ∃ c ∈ C, G.edist v c ≤ D) :
    G.dist x y ≤ C.card * (2*D+1) := by
  classical
  obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
  by_contra hbound
  have hlong : C.card * (2*D+1) ≤ p.length := by omega
  have hex (i : Fin (C.card+1)) :
      ∃ c ∈ C, G.edist (p.getVert (i.val*(2*D+1))) c ≤ D :=
    hcover _ (p.take _).reachable
  choose f hf using hex
  have sep (i j : Fin (C.card+1)) (hij : i.val < j.val) : f i ≠ f j := by
    intro he
    have hji : i.val*(2*D+1) ≤ j.val*(2*D+1) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt hij)
    have hjp : j.val*(2*D+1) ≤ p.length :=
      (Nat.mul_le_mul_right _ (by omega : j.val ≤ C.card)).trans hlong
    have hr : G.Reachable (p.getVert (i.val*(2*D+1)))
        (p.getVert (j.val*(2*D+1))) :=
      (p.take _).reachable.symm.trans (p.take _).reachable
    have hd : G.edist (p.getVert (i.val*(2*D+1)))
        (p.getVert (j.val*(2*D+1))) ≤ (D : ℕ∞) + D := by
      apply (G.edist_triangle (v := f i)).trans
      apply add_le_add (hf i).2
      simpa only [he, G.edist_comm] using (hf j).2
    rw [← hr.coe_dist_eq_edist] at hd
    have hd' : G.dist (p.getVert (i.val*(2*D+1)))
        (p.getVert (j.val*(2*D+1))) ≤ 2*D := by
      simpa only [two_mul] using (show G.dist (p.getVert (i.val*(2*D+1)))
        (p.getVert (j.val*(2*D+1))) ≤ D+D by exact_mod_cast hd)
    rw [shortest_segment p hp hji hjp] at hd'
    have hgap := Nat.mul_le_mul_right (2*D+1) (show i.val+1 ≤ j.val by omega)
    rw [Nat.add_mul, one_mul] at hgap
    omega
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim (sep i j h he)
    · exact h
    · exact False.elim (sep j i h he.symm)
  have hc : C.card+1 ≤ C.card := by
    simpa using Fintype.card_le_of_injective
      (fun i : Fin (C.card+1) => (⟨f i, (hf i).1⟩ : C))
      (fun i j h => hinj (congrArg Subtype.val h))
  omega

/-- Stop a walk just before its first deleted edge, if there is one. -/
lemma walk_to_center {G : SimpleGraph V} (e : Sym2 V) {x y : V} (p : G.Walk x y) :
    ∃ z, (z = y ∨ z ∈ e) ∧
      ∃ q : (G.deleteEdges {e}).Walk x z, q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, Or.inl rfl, .nil, by simp⟩
  | @cons x v y h p ih =>
    by_cases he : s(x,v) = e
    · exact ⟨x, Or.inr (he ▸ (by simp : x ∈ s(x,v))), .nil, by simp⟩
    · obtain ⟨z, hz, q, hq⟩ := ih
      refine ⟨z, hz, .cons (by simpa using And.intro h he) q, ?_⟩
      simpa only [Walk.length_cons] using Nat.add_le_add_right hq 1

/-- Deleting one edge increases a component diameter bound by at most a factor of six. -/
lemma componentDiamBound_deleteEdge {G : SimpleGraph V} {D : ℕ}
    (hD : ComponentDiamBound G D) (e : Sym2 V) :
    ComponentDiamBound (G.deleteEdges {e}) (6*D+3) := by
  classical
  induction e using Sym2.inductionOn with | _ a b =>
    intro x y hxy
    let H := G.deleteEdges {s(a,b)}
    let C : Finset V := {x,a,b}
    have hc : C.card ≤ 3 := by
      dsimp [C]
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le a ({b} : Finset V)
        simp only [Finset.card_singleton] at this
        omega)
    have hcover (v : V) (hv : H.Reachable x v) :
        ∃ c ∈ C, H.edist v c ≤ D := by
      have hvg : G.Reachable v x := hv.symm.mono (G.deleteEdges_le _)
      obtain ⟨p, hp⟩ := exists_short_walk (hD v x hvg)
      obtain ⟨z, hz, q, hq⟩ := walk_to_center s(a,b) p
      refine ⟨z, ?_, q.edist_le.trans ?_⟩
      · rcases hz with rfl | hz
        · simp [C]
        · simpa only [C, Finset.mem_insert, Finset.mem_singleton,
            Sym2.mem_iff] using Or.inr hz
      · exact_mod_cast hq.trans hp
    have hd := dist_le_of_cover C hxy hcover
    have hd' : H.dist x y ≤ 6*D+3 := hd.trans (by nlinarith)
    rw [← hxy.coe_dist_eq_edist]
    exact_mod_cast hd'

end Kernel
end E74
