import Submission.Anchored
import Submission.AllRatPatterns
import Submission.CatFacts

/-!
# Reading a caterpillar bundle as an anchored power

`Cat.anchored_power_subgraph` sends the terminal roots to twig tips and the new anchor
roots to teeth. On the spine, block number and offset identify each main or subdivision
vertex. `Port.Bundle.contains_pattern_power` then uses the bundle kernel to identify
exactly the common roots across layers, without requiring an induced embedding.
-/

namespace Erdos571.Port
open SimpleGraph

/-- A bundle contains the canonical power of any pattern whose labels inject into the
piece, respecting its root predicate and sending the two ends of each edge to neighbors. -/
theorem Bundle.contains_pattern_power {X V A U E : Type*} {H : SimpleGraph X} {P : Part X}
    {G : SimpleGraph V} {s : X → Bool} {c : V → Bool} {t : ℕ}
    (b : Bundle H P G s c t) (ht : 0 < t) (J : Pattern A U E) (f : A ⊕ U ↪ P.verts)
    (hroot : ∀ v, (f v).val ∈ P.roots ↔ ∃ a, v = .inl a)
    (hedge : ∀ e, (Shape P H).Adj (f (J.endpt e false)) (f (J.endpt e true))) :
    J.power t ⊑ G := by
  let i₀ : Fin t := ⟨0, ht⟩
  let put (i : Fin t) (v : A ⊕ U) : V := (b.lay i).val (f v)
  have ker (i j : Fin t) (v w : A ⊕ U) :
      put i v = put j w ↔ v = w ∧ (i = j ∨ ∃ a, v = .inl a) := by
    change (b.lay i).val (f v) = (b.lay j).val (f w) ↔ _
    rw [b.ker, f.injective.eq_iff, hroot]
  let rep : A ⊕ (Fin t × U) → V :=
    Sum.elim (fun a ↦ put i₀ (.inl a)) (fun z ↦ put z.1 (.inr z.2))
  have rep_copy (i : Fin t) (v : A ⊕ U) : rep (Pattern.atCopy i v) = put i v := by
    cases v with
    | inl a => exact (ker i₀ i _ _).2 ⟨rfl, Or.inr ⟨a, rfl⟩⟩
    | inr u => rfl
  have inj : Function.Injective rep := by
    rintro (a | ⟨i,u⟩) (a' | ⟨j,u'⟩) <;> simp [rep, ker, and_comm]
  refine ⟨⟨⟨rep, ?_⟩, inj⟩⟩
  rintro _ _ ⟨_, i, e, j, rfl, rfl⟩
  rw [rep_copy, rep_copy]
  have edge : G.Adj (put i (J.endpt e false)) (put i (J.endpt e true)) :=
    (b.lay i).val.toHom.map_adj (hedge e)
  cases j
  · exact edge
  · exact edge.symm

end Erdos571.Port

namespace Erdos571.Cat
open SimpleGraph Port Pattern

variable {R E : Type*} {n m : ℕ}

private abbrev Base (R E : Type*) (n m : ℕ) :=
  (R ⊕ Fin (n+1)) ⊕ (Fin (n+1) ⊕ (E × Fin m))

/-- The offset distinguishes a main vertex from all the interior sites in its block. -/
private def site (m i : ℕ) (d : Fin (m+1)) : ℕ := i * (m+1) + d.val

private lemma site_eq_iff (i i' : ℕ) (d d' : Fin (m+1)) :
    site m i d = site m i' d' ↔ i = i' ∧ d = d' := by
  constructor
  · intro h
    have hd : d = d' := Fin.ext (by
      simpa only [site, Nat.mul_add_mod_of_lt d.isLt, Nat.mul_add_mod_of_lt d'.isLt] using
        congrArg (fun x ↦ x % (m+1)) h)
    subst d'
    exact ⟨(Nat.mul_right_cancel_iff (Nat.succ_pos m)).mp (Nat.add_right_cancel h), rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

private def baseNode (lab : Fin n ⊕ R ≃ E) (m : ℕ) : Base R E n m → Node R
  | .inl (.inl r) => .twig r m
  | .inl (.inr i) => .tooth i.val
  | .inr (.inl i) => .axis (site m i.val 0)
  | .inr (.inr (e,j)) => match lab.symm e with
    | .inl i => .axis (site m i.val j.succ)
    | .inr r => .twig r j.val

private lemma base_cases (lab : Fin n ⊕ R ≃ E) {P : Base R E n m → Prop}
    (terminal : ∀ r, P (.inl (.inl r))) (tooth : ∀ i, P (.inl (.inr i)))
    (main : ∀ i, P (.inr (.inl i)))
    (spine : ∀ i j, P (.inr (.inr (lab (.inl i), j))))
    (twig : ∀ r j, P (.inr (.inr (lab (.inr r), j)))) (v : Base R E n m) : P v := by
  rcases v with ((r | i) | (i | ⟨e,j⟩))
  · exact terminal r
  · exact tooth i
  · exact main i
  · obtain ⟨i | r, rfl⟩ := lab.surjective e
    · exact spine i j
    · exact twig r j

private lemma baseNode_injective (lab : Fin n ⊕ R ≃ E) (m : ℕ) :
    Function.Injective (baseNode lab m) := by
  intro v w
  induction v using base_cases lab <;> induction w using base_cases lab <;>
    simp [baseNode, site_eq_iff, Fin.ext_iff] <;> omega

variable (lab : Fin n ⊕ R ≃ E) (parent : R → Fin (n+1)) (m : ℕ)

private lemma baseNode_mem [Fintype R] (v : Base R E n m) :
    baseNode lab m v ∈ (reg (fun r ↦ (parent r).val) (m+1) 0 n).verts := by
  induction v using base_cases lab with
  | terminal r => simp [baseNode, reg, Nat.le_of_lt_succ (parent r).isLt]
  | tooth i => simp [baseNode, reg, Nat.le_of_lt_succ i.isLt]
  | main i =>
    simpa [baseNode, site, reg] using Nat.mul_le_mul_right (m+1) (Nat.le_of_lt_succ i.isLt)
  | spine i j =>
    have h := Nat.mul_le_mul_right (m+1) i.isLt
    rw [Nat.succ_mul] at h
    simp [baseNode, site, reg]; omega
  | twig r j => simp [baseNode, reg, Nat.le_of_lt_succ (parent r).isLt, j.isLt.trans_le m.le_succ]

private lemma baseNode_root [Fintype R] (v : Base R E n m) :
    baseNode lab m v ∈ (reg (fun r ↦ (parent r).val) (m+1) 0 n).roots ↔
      ∃ a, v = .inl a := by
  induction v using base_cases lab with
  | terminal r => simp [baseNode, reg, Nat.le_of_lt_succ (parent r).isLt]
  | tooth i => simp [baseNode, reg, Nat.le_of_lt_succ i.isLt]
  | main i => simp [baseNode, reg]
  | spine i j => simp [baseNode, reg]
  | twig r j => simp [baseNode, reg, j.isLt.ne]

/-- Position along a spine chain, including both main endpoints. -/
private lemma spine_chain (i : Fin n) (v : Fin (m+2)) :
    baseNode lab m ((caterpillar lab parent).chainVertex m (lab (.inl i)) v) =
      .axis (i.val * (m+1) + v.val) := by
  induction v using Fin.cases with
  | zero => simp [shadowVertex, baseNode, site]
  | succ v =>
    induction v using Fin.lastCases
    · simp [shadowVertex, baseNode, site, Nat.succ_mul]
    · simp [baseNode, site]

/-- All positive positions of a terminal chain lie on the twig; its last is the root. -/
private lemma twig_chain_succ (r : R) (i : Fin (m+1)) :
    baseNode lab m ((caterpillar lab parent).chainVertex m (lab (.inr r)) i.succ) =
      .twig r i.val := by
  induction i using Fin.lastCases
  · simp [shadowVertex, baseNode]
  · simp [baseNode]

private lemma baseNode_edge (z : Fin (n+1) ⊕ (E × Fin (m+1))) :
    (tree (fun r ↦ (parent r).val) (m+1)).Adj
      (baseNode lab m (((caterpillar lab parent).anchored m).endpt z false))
      (baseNode lab m (((caterpillar lab parent).anchored m).endpt z true)) := by
  rcases z with i | ⟨e,j⟩
  · exact (adj_of_arc (show arc (fun r ↦ (parent r).val) (m+1) (.axis (i.val*(m+1))) (.tooth i.val)
        from rfl)).symm
  · simp only [anchored, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨i | r, rfl⟩ := lab.surjective e
    · rw [spine_chain, spine_chain]
      exact adj_of_arc rfl
    · rw [twig_chain_succ]
      induction j using Fin.cases with
      | zero =>
        simp only [Fin.castSucc_zero, chainVertex_zero, caterpillar_endpt_leaf, Bool.false_eq_true,
          ↓reduceIte, shadowVertex, Sum.elim_inr, baseNode, site, Fin.val_zero, Nat.add_zero]
        exact adj_of_arc ⟨rfl,rfl⟩
      | succ j =>
        rw [Fin.castSucc_succ, twig_chain_succ]
        exact adj_of_arc ⟨rfl,rfl⟩

/-- An oriented bundle of the full caterpillar interval contains the actual anchored
power. The conclusion forgets the shores and requires no condition on `s` or `c`. -/
theorem anchored_power_subgraph [Fintype R] {V : Type*} {G : SimpleGraph V} {m t : ℕ}
    {s : Node R → Bool} {c : V → Bool} (ht : 0 < t)
    (b : Bundle (tree (fun r ↦ (parent r).val) (m+1))
      (reg (fun r ↦ (parent r).val) (m+1) 0 n) G s c t) :
    ((caterpillar lab parent).anchored m).power t ⊑ G := by
  let f : Base R E n m ↪ (reg (fun r ↦ (parent r).val) (m+1) 0 n).verts :=
    ⟨fun v ↦ ⟨baseNode lab m v, baseNode_mem lab parent m v⟩,
     fun _ _ h ↦ baseNode_injective lab m (congrArg Subtype.val h)⟩
  exact b.contains_pattern_power ht _ f (baseNode_root lab parent m) (baseNode_edge lab parent m)

end Erdos571.Cat
