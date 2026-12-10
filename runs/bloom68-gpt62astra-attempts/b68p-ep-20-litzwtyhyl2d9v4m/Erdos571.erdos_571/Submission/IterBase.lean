import Submission.Pattern

/-! Labelled powers of atoms and the one-edge starting atom. -/
namespace E571.Iter
open Function SimpleGraph Filter Asymptotics Finset

abbrev AV (A : Atom) := Fin A.r ⊕ Fin A.a

abbrev single (A : Atom) : Pattern where
  V := AV A
  E := Fin A.b
  src := A.src
  dst := A.dst
  side := A.side
  src_side := A.src_side
  dst_side := A.dst_side
  distinct := A.distinct

def project (A : Atom) {p : ℕ} : A.PV p → AV A := Sum.map id Prod.snd

@[simp] lemma project_lift (A : Atom) {p : ℕ} (i : Fin p) (v : AV A) :
    project A (A.liftV i v) = v := by cases v <;> rfl

private lemma arm_eq (A : Atom) {p : ℕ} {i j : Fin p} {v : AV A} (hv : v.isRight)
    (h : A.liftV i v = A.liftV j v) : i = j := by
  cases v <;> simp_all [Atom.liftV]

/-- The edges of a power are labelled by the private-copy index and the old edge.
Root independence is what makes these labels distinct, even for paths of length one. -/
abbrev power (A : Atom) (p : ℕ) : Pattern where
  V := A.PV p
  E := Fin p × Fin A.b
  src := fun (i,e) => A.liftV i (A.src e)
  dst := fun (i,e) => A.liftV i (A.dst e)
  side := fun v => A.side (project A v)
  src_side := by rintro ⟨i,e⟩; simp [A.src_side]
  dst_side := by rintro ⟨i,e⟩; simp [A.dst_side]
  distinct := by
    rintro ⟨i,e⟩ ⟨j,g⟩ h
    have hs : A.liftV i (A.src e) = A.liftV j (A.src g) := congrArg Prod.fst h
    have ht : A.liftV i (A.dst e) = A.liftV j (A.dst g) := congrArg Prod.snd h
    have he : e = g := A.distinct (Prod.ext (by simpa using congrArg (project A) hs)
      (by simpa using congrArg (project A) ht))
    subst g
    rcases A.independent e with h | h
    · exact Prod.ext (arm_eq A h hs) rfl
    · exact Prod.ext (arm_eq A h ht) rfl

lemma power_graph (A : Atom) (p : ℕ) : (power A p).graph = A.graph p := by
  ext x z
  simp [Pattern.graph, Atom.graph, power]

lemma side_proper (P : Pattern) ⦃x z⦄ (h : P.graph.Adj x z) : P.side x ≠ P.side z := by
  obtain ⟨_,⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩⟩ := (fromRel_adj ..).mp h <;> simp [P.src_side,P.dst_side]

lemma power_bipartite (A : Atom) (p : ℕ) : (A.graph p).IsBipartite := by
  rw [← power_graph]; let P := power A p
  exact ⟨Coloring.mk (fun v => finTwoEquiv.symm (P.side v))
    (fun h => finTwoEquiv.symm.injective.ne (side_proper P h))⟩

/-- Invariant at an excess exponent `y`. The uncolored estimate applies to all hosts;
the other estimate must give a copy whose sides agree with the specified host coloring. -/
structure Witness (A : Atom) (y : ℝ) : Prop where
  apos : 0 < A.a
  ab : A.a ≤ A.b
  rate : y = 1 - (A.a : ℝ) / A.b
  upper : ∀ p : ℕ, 0 < p → Upper (A.graph p) y
  colored : ∀ p : ℕ, 0 < p → CUpper (power A p) y

abbrev seed : Atom where
  r := 1
  a := 1
  b := 1
  src := fun _ => .inl 0
  dst := fun _ => .inr 0
  side := Sum.isRight
  src_side := by simp
  dst_side := by simp
  distinct := fun _ _ _ => Subsingleton.elim _ _
  independent := by simp

private lemma highDegree {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (h : (p+1)*Fintype.card V < G.edgeFinset.card) : ∃ v, p ≤ G.degree v := by
  by_contra! hdeg
  have hsum : ∑ v, G.degree v ≤ ∑ _ : V, (p+1) := sum_le_sum fun v _ => (hdeg v).le.trans (Nat.le_succ _)
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  simp only [sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card V)] at hsum
  omega

private lemma seedCopy {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : ℕ} (h : (p+1)*Fintype.card V < G.edgeFinset.card) : (power seed p).graph ⊑ G := by
  classical
  obtain ⟨v,hv⟩ := highDegree G h
  obtain ⟨g⟩ : Nonempty (Fin p ↪ G.neighborSet v) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using hv)
  let f : seed.PV p → V := Sum.elim (fun _ => v) (fun z => (g z.1).val)
  have adj (i : Fin p) : G.Adj v (g i).val := (g i).property
  refine ⟨⟨⟨f,?_⟩,?_⟩⟩
  · intro x z hh
    obtain ⟨_,⟨⟨i,e⟩,rfl,rfl⟩|⟨⟨i,e⟩,rfl,rfl⟩⟩ := (fromRel_adj ..).mp hh
    · exact adj i
    · exact (adj i).symm
  · rintro (a|⟨i,a⟩) (b|⟨j,b⟩) hh
    · congr 1; exact Subsingleton.elim (α := Fin 1) _ _
    · exact ((adj j).ne hh).elim
    · exact ((adj i).ne hh.symm).elim
    · exact congrArg Sum.inr (Prod.ext (g.injective (Subtype.ext hh)) (Subsingleton.elim (α := Fin 1) _ _))

private lemma seedUpper (p : ℕ) : Upper (seed.graph p) 0 := by
  apply isBigO_iff.mpr
  refine ⟨(p:ℝ)+1, Eventually.of_forall ?_⟩
  intro n
  have h : extremalNumber n (seed.graph p) ≤ (p+1)*n := by
    rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hf
    by_contra! hh
    exact hf (power_graph seed p ▸ seedCopy G hh)
  simpa [Real.norm_of_nonneg] using (show (extremalNumber n (seed.graph p) : ℝ) ≤ (p+1:ℝ)*n by exact_mod_cast h)

private lemma seedColored (p : ℕ) : CUpper (power seed p) 0 := by
  refine ⟨(p:ℝ)+1,by positivity,?_⟩
  intro V _ G _ col hc hd
  obtain ⟨f⟩ := seedCopy G (p := p) (by exact_mod_cast (by simpa using hd : (p+1:ℝ)*Fintype.card V < G.edgeFinset.card))
  refine ⟨f, col (f (.inl 0)), ?_⟩
  rintro (v|⟨i,v⟩)
  · have : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst v; simp [power, project, seed]
  · have : v = 0 := Subsingleton.elim (α := Fin 1) _ _
    subst v
    have ha : (power seed p).graph.Adj (.inl 0) (.inr (i,0)) := ⟨Sum.inl_ne_inr, Or.inl ⟨(i,0),rfl,rfl⟩⟩
    have hn := hc (f.toHom.map_rel' ha)
    change col (f (.inr (i,0))) = (true ^^ col (f (.inl 0)))
    cases hx : col (f (.inl 0)) <;> cases hz : col (f (.inr (i,0))) <;> simp_all

lemma seedWitness : Witness seed 0 :=
  ⟨by decide,by decide,by norm_num [seed],fun p _ => seedUpper p,fun p _ => seedColored p⟩

end E571.Iter
