import Submission.OrientedThetaSwitching

/-! # Fixed-root reconstruction and the prescribed theta from a flexible family -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.OrientedTheta
open SimpleGraph Finset RootedPacking StationaryTree TreeCut
variable {V : Type*} {G : SimpleGraph V}

/-- The original conservative physical budget. All parameters are fixed
before the host order or degree scale. -/
def workBudget (ℓ t : ℕ) : ℕ := 4*(ℓ+1)^2+t*ℓ

/-- Greedy reconstruction using the entire union of earlier petal interiors.
The roots are not selected afresh in subsequent petals. -/
theorem hasPaths_of_avoiding (n t : ℕ) (hn : 0 < n) (x y : V)
    (h : ∀ Z : Finset V, Z.card ≤ (n-1)*(t-1) → x ∉ Z → y ∉ Z →
      ∃ p : Path G n, p.first = x ∧ p.last = y ∧ Disjoint p.support Z) :
    HasPaths G n t x y := by
  induction t with
  | zero =>
    refine ⟨Fin.elim0,?_,?_⟩
    · intro i; exact i.elim0
    · intro i; exact i.elim0
  | succ t ih =>
    obtain ⟨p,hp,hd⟩ := ih (fun Z hZ hx hy =>
      h Z (hZ.trans (Nat.mul_le_mul_left _ (by omega))) hx hy)
    let Z := univ.biUnion (fun i : Fin t => (p i).interior)
    have hZ : Z.card ≤ (n-1)*t := by
      calc
        Z.card ≤ ∑ i : Fin t, (p i).interior.card := card_biUnion_le
        _ = (n-1)*t := by simp [Path.card_interior _ hn,Nat.mul_comm]
    have hx : x ∉ Z := by
      intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact ((Path.mem_interior (p i) x).mp hi).2.1 (hp i).1.symm
    have hy : y ∉ Z := by
      intro hy
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
      exact ((Path.mem_interior (p i) y).mp hi).2.2 (hp i).2.symm
    obtain ⟨q,hq0,hq1,hqZ⟩ := h Z (by simpa using hZ) hx hy
    have hdis (i : Fin t) : Disjoint q.interior (p i).interior := by
      apply Finset.disjoint_left.mpr
      intro v hv hvp
      apply Finset.disjoint_left.mp hqZ
        ((Path.mem_support q v).mpr ((Path.mem_interior q v).mp hv).1)
      exact mem_biUnion.mpr ⟨i,mem_univ _,hvp⟩
    refine ⟨Fin.cons q p,?_,?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact ⟨hq0,hq1⟩
      | succ i => exact hp i
    · rw [pairwise_fin_succ_iff]
      exact ⟨fun i => (hdis i).symm,hdis,hd⟩

/-- Every positive length difference accommodates the required first-colour
flip, one optional final flip, and a nonnegative number of two-edge switches. -/
theorem switch_length (j ℓ : ℕ) (hj : j+3 < ℓ) (a : Bool) :
    ∃ b : Bool, ∃ E : ℕ, ℓ = j+3+2*E+a.toNat+b.toNat := by
  let q := ℓ-(j+3)-a.toNat
  have ha : a.toNat ≤ 1 := by cases a <;> decide
  have hq : ℓ = j+3+q+a.toNat := by dsimp [q]; omega
  have hmod : q % 2 < 2 := Nat.mod_lt _ (by omega)
  have hdiv := Nat.mod_add_div q 2
  by_cases hz : q % 2 = 0
  · exact ⟨false,q/2,by change ℓ = j+3+2*(q/2)+a.toNat+0; omega⟩
  · exact ⟨true,q/2,by change ℓ = j+3+2*(q/2)+a.toNat+1; omega⟩

theorem exists_root_color (side : V → Bool) (hs : ProperColor G side)
    (c : Bool) {j : ℕ} (p : Path G (j+3)) :
    ∃ a : Bool, side (leftRoot p a) = c := by
  by_cases hc : side p.first = c
  · exact ⟨false,hc⟩
  · refine ⟨true,?_⟩
    have hn := hs (p.toHom.map_rel (show (pathGraph (j+4)).Adj 0 ⟨1,by omega⟩ by
      rw [pathGraph_adj]; exact Or.inl rfl))
    change side (p ⟨1,by omega⟩) = c
    change side p.first ≠ side (p ⟨1,by omega⟩) at hn
    cases hx : side p.first <;> cases hy : side (p ⟨1,by omega⟩) <;>
      cases c <;> simp_all

/-- Color-preserving Janzer endpoint switching, for EVERY target length
strictly greater than the short length, including odd lengths. -/
theorem Flexible.contains {j ℓ t : ℕ} {C : Finset (Path G (j+3))}
    (h : Flexible j (workBudget ℓ t) C) (hC : C.Nonempty)
    (hj : j+3 < ℓ) (side : V → Bool) (hs : ProperColor G side) (c : Bool) :
    Contains G side c ℓ t := by
  obtain ⟨p,hp⟩ := hC
  obtain ⟨a,ha⟩ := exists_root_color side hs c p
  obtain ⟨b,E,hlen⟩ := switch_length j ℓ hj a
  refine ⟨leftRoot p a,rightRoot p b,ha,hasPaths_of_avoiding ℓ t (by omega) _ _ ?_⟩
  intro Z hZ hx hy
  have hbudget : Z.card+2*(j+4)+2*E ≤ workBudget ℓ t := by
    have hz : Z.card ≤ t*ℓ := hZ.trans (by
      exact (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans_eq (Nat.mul_comm _ _))
    have he : 2*E ≤ ℓ := by omega
    unfold workBudget
    nlinarith
  have hc := h.connect p hp a b E Z hx hy hbudget
  rw [hlen]
  exact hc

/-- Both individually prescribed colours are covered, not merely one of them. -/
theorem no_flexible_of_free {j ℓ t : ℕ} {C : Finset (Path G (j+3))}
    (side : V → Bool) (hs : ProperColor G side) (c : Bool)
    (hj : j+3 < ℓ) (hfree : Free G side c ℓ t)
    (h : Flexible j (workBudget ℓ t) C) : C = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  exact fun hC => hfree (h.contains hC hj side hs c)

end Erdos571.OrientedTheta
