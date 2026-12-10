import Submission.PermutationLLL

/-!
# Rainbow Hamilton cyclic orderings

A proper edge coloring of a complete graph, with each color used at most `L`
times and `4096 * L ≤ n`, has a rainbow Hamilton cyclic ordering (`n ≥ 16`).
The output is a permutation of `Fin n`; the cyclic edges use `finRotate n`.

Bad events prescribe four distinct positions and four distinct vertices, with
both pairs forming two equally colored edges. An ordered color class has at
most `2L` members. Counting one slot at a time bounds the dependency degree by
`64Ln³`. The permutation LLL then supplies an avoiding permutation. Properness
rules out collisions between adjacent cycle edges; every other collision would
be one of the avoided four-point events.

This is supporting infrastructure only, not a proof of Erdos184.
-/

set_option maxHeartbeats 800000

open scoped Classical
open Finset

namespace RainbowHamilton

private theorem card_le_mul_of_fibers {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (m : ℕ) (h : ∀ b, Nat.card {a // f a = b} ≤ m) :
    Fintype.card α ≤ Fintype.card β * m := by
  classical
  calc
    Fintype.card α = ∑ b, Fintype.card {a // f a = b} := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    _ ≤ ∑ _ : β, m := Finset.sum_le_sum fun b _ => by
      simpa only [Nat.card_eq_fintype_card] using h b
    _ = _ := by simp

/-- The coloring is injective on the edges incident with each vertex. -/
def Proper {V κ : Type*} (col : Sym2 V → κ) : Prop :=
  ∀ v a b, a ≠ v → b ≠ v → col s(v, a) = col s(v, b) → a = b

/-- Each unordered, non-loop color class has at most `L` edges. -/
def ColorBound {V κ : Type*} [Fintype V] [DecidableEq V]
    (col : Sym2 V → κ) (L : ℕ) : Prop :=
  ∀ c, ((⊤ : SimpleGraph V).edgeFinset.filter (fun e => col e = c)).card ≤ L

variable {n : ℕ} {κ : Type*}

private abbrev OrderedColor (col : Sym2 (Fin n) → κ) (c : κ) :=
  {p : Fin n × Fin n // p.1 ≠ p.2 ∧ col s(p.1, p.2) = c}

private theorem card_orderedColor (col : Sym2 (Fin n) → κ) (L : ℕ)
    (hL : ColorBound col L) (c : κ) :
    Fintype.card (OrderedColor col c) ≤ 2 * L := by
  classical
  let S := (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e => col e = c)
  let f : OrderedColor col c → S × Bool := fun p =>
    (⟨s(p.1.1, p.1.2), by simpa [S] using p.2⟩, decide (p.1.1 < p.1.2))
  have hf : Function.Injective f := by
    intro p q he
    have he' : s(p.1.1, p.1.2) = s(q.1.1, q.1.2) :=
      congrArg (fun z : S × Bool => (z.1 : Sym2 (Fin n))) he
    have hb : decide (p.1.1 < p.1.2) = decide (q.1.1 < q.1.2) :=
      congrArg Prod.snd he
    apply Subtype.ext
    rcases Sym2.eq_iff.mp he' with h | h
    · exact Prod.ext h.1 h.2
    · have hp := p.2.1
      have hlt : (p.1.1 < p.1.2) ↔ (q.1.1 < q.1.2) := by simpa using hb
      have : False := by
        rw [← h.1, ← h.2] at hlt
        exact hp (le_antisymm (le_of_not_gt (fun h => (lt_asymm h (hlt.mpr h))))
          (le_of_not_gt (fun h => (lt_asymm h (hlt.mp h)))))
      exact this.elim
  calc
    _ ≤ Fintype.card (S × Bool) := Fintype.card_le_of_injective f hf
    _ = S.card * 2 := by simp
    _ ≤ 2 * L := by simpa only [S, Nat.mul_comm] using Nat.mul_le_mul_right 2 (hL c)

/-- Four distinct positions consisting of two directed successor edges. -/
private abbrev Positions (r : Equiv.Perm (Fin n)) :=
  {p : Fin 4 ↪ Fin n // p 1 = r (p 0) ∧ p 3 = r (p 2)}

/-- Four distinct vertices with equally colored first and second edges. -/
private abbrev Vertices (col : Sym2 (Fin n) → κ) :=
  {q : Fin 4 ↪ Fin n // col s(q 0, q 1) = col s(q 2, q 3)}

private theorem positions_ext {r : Equiv.Perm (Fin n)} {p q : Positions r}
    (h0 : p.1 0 = q.1 0) (h2 : p.1 2 = q.1 2) : p = q := by
  apply Subtype.ext
  apply DFunLike.ext
  intro k
  fin_cases k
  · exact h0
  · change p.1 1 = q.1 1
    rw [p.2.1, q.2.1, h0]
  · exact h2
  · change p.1 3 = q.1 3
    rw [p.2.2, q.2.2, h2]

private theorem card_positions (r : Equiv.Perm (Fin n)) :
    Fintype.card (Positions r) ≤ n ^ 2 := by
  classical
  simpa [sq] using Fintype.card_le_of_injective
    (fun p : Positions r => (p.1 0, p.1 2))
    (fun p q h => positions_ext (congrArg Prod.fst h) (congrArg Prod.snd h))

private theorem card_positions_slot (r : Equiv.Perm (Fin n)) (k : Fin 4) (v : Fin n) :
    Fintype.card {p : Positions r // p.1 k = v} ≤ n := by
  classical
  let f : {p : Positions r // p.1 k = v} → Fin n :=
    fun p => if k < 2 then p.1.1 2 else p.1.1 0
  have hf : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    have hk : p.1.1 k = q.1.1 k := p.2.trans q.2.symm
    fin_cases k <;> norm_num [f] at h
    · exact positions_ext hk h
    · change p.1.1 1 = q.1.1 1 at hk
      rw [p.1.2.1, q.1.2.1] at hk
      exact positions_ext (r.injective hk) h
    · exact positions_ext h hk
    · change p.1.1 3 = q.1.1 3 at hk
      rw [p.1.2.2, q.1.2.2] at hk
      exact positions_ext h (r.injective hk)
  simpa using Fintype.card_le_of_injective f hf

private theorem inv_embedding {V : Type*} (p : Fin 4 ↪ V) (k : Fin 4) :
    Function.invFun p (p k) = k := Function.leftInverse_invFun p.injective k

/-- The canonical assignment between two four-point embeddings. -/
private noncomputable def assignment {V : Type*} (p q : Fin 4 ↪ V) :
    PermutationLLL.CanonicalEvent V where
  domain := Finset.univ.map p
  value v := q (Function.invFun p v)
  injective := by
    classical
    intro x hx y hy he
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hy
    simp only [inv_embedding] at he
    exact congrArg p (q.injective he)

private theorem assignment_card {V : Type*} (p q : Fin 4 ↪ V) :
    (assignment p q).domain.card = 4 := by simp [assignment]

private theorem mem_assignment_domain {V : Type*} (p q : Fin 4 ↪ V) (v : V) :
    v ∈ (assignment p q).domain ↔ ∃ k, p k = v := by
  classical
  simp [assignment]

private theorem mem_assignment_range {V : Type*} (p q : Fin 4 ↪ V) (v : V) :
    v ∈ (assignment p q).range ↔ ∃ k, q k = v := by
  classical
  simp [PermutationLLL.CanonicalEvent.range, assignment, inv_embedding]

private theorem mem_assignment_event {V : Type*} [Fintype V]
    (p q : Fin 4 ↪ V) (π : Equiv.Perm V) :
    π ∈ (assignment p q).event ↔ ∀ k, π (p k) = q k := by
  classical
  simp [PermutationLLL.CanonicalEvent.mem_event, assignment, inv_embedding]

private theorem card_vertices_pair (col : Sym2 (Fin n) → κ) (L : ℕ)
    (hL : ColorBound col L) (a b : Fin n) :
    Fintype.card {q : Vertices col // q.1 0 = a ∧ q.1 1 = b} ≤ 2 * L := by
  classical
  let f : {q : Vertices col // q.1 0 = a ∧ q.1 1 = b} →
      OrderedColor col (col s(a, b)) := fun q =>
    ⟨(q.1.1 2, q.1.1 3), q.1.1.injective.ne (by decide), by
      rw [← q.1.2, q.2.1, q.2.2]⟩
  have hf : Function.Injective f := by
    intro p q he
    have he' := congrArg Subtype.val he
    apply Subtype.ext
    apply Subtype.ext
    apply DFunLike.ext
    intro k
    fin_cases k
    · exact p.2.1.trans q.2.1.symm
    · exact p.2.2.trans q.2.2.symm
    · exact congrArg Prod.fst he'
    · exact congrArg Prod.snd he'
  exact (Fintype.card_le_of_injective f hf).trans (card_orderedColor col L hL _)

private theorem card_vertices (col : Sym2 (Fin n) → κ) (L : ℕ)
    (hL : ColorBound col L) : Fintype.card (Vertices col) ≤ n ^ 2 * (2 * L) := by
  classical
  have h := card_le_mul_of_fibers (fun q : Vertices col => (q.1 0, q.1 1))
    (2 * L) (fun p => ?_)
  · simpa [sq] using h
  · let f : {q : Vertices col // (q.1 0, q.1 1) = p} →
        {q : Vertices col // q.1 0 = p.1 ∧ q.1 1 = p.2} :=
      fun q => ⟨q.1, congrArg Prod.fst q.2, congrArg Prod.snd q.2⟩
    have hf : Function.Injective f := by
      intro a b he
      simpa only [f, Subtype.mk.injEq, Subtype.ext_iff] using he
    simpa only [Nat.card_eq_fintype_card] using
      (Nat.card_le_card_of_injective f hf).trans (by
        simpa only [Nat.card_eq_fintype_card] using card_vertices_pair col L hL _ _)

private theorem card_vertices_zero (col : Sym2 (Fin n) → κ) (L : ℕ)
    (hL : ColorBound col L) (v : Fin n) :
    Fintype.card {q : Vertices col // q.1 0 = v} ≤ n * (2 * L) := by
  classical
  have h := card_le_mul_of_fibers
    (fun q : {q : Vertices col // q.1 0 = v} => q.1.1 1) (2 * L) (fun b => ?_)
  · simpa using h
  · let f : {q : {q : Vertices col // q.1 0 = v} // q.1.1 1 = b} →
        {q : Vertices col // q.1 0 = v ∧ q.1 1 = b} :=
      fun q => ⟨q.1.1, q.1.2, q.2⟩
    have hf : Function.Injective f := by
      intro p q he
      simpa only [f, Subtype.mk.injEq, Subtype.ext_iff] using he
    simpa only [Nat.card_eq_fintype_card] using
      (Nat.card_le_card_of_injective f hf).trans (by
        simpa only [Nat.card_eq_fintype_card] using card_vertices_pair col L hL _ _)

private def slotOrder (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 3, 0, 1], ![3, 2, 0, 1]] k

private noncomputable def slotPerm (k : Fin 4) : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (slotOrder k) (by fin_cases k <;> decide)

private theorem slotPerm_zero (k : Fin 4) : slotPerm k 0 = k := by
  fin_cases k <;> rfl

private noncomputable def shiftVertices (col : Sym2 (Fin n) → κ) (k : Fin 4) (q : Vertices col) :
    Vertices col :=
  ⟨(slotPerm k).toEmbedding.trans q.1, by
    fin_cases k
    · exact q.2
    · change col s(q.1 1, q.1 0) = col s(q.1 2, q.1 3)
      rw [Sym2.eq_swap]
      exact q.2
    · exact q.2.symm
    · change col s(q.1 3, q.1 2) = col s(q.1 0, q.1 1)
      rw [Sym2.eq_swap]
      exact q.2.symm⟩

private theorem card_vertices_slot (col : Sym2 (Fin n) → κ) (L : ℕ)
    (hL : ColorBound col L) (k : Fin 4) (v : Fin n) :
    Fintype.card {q : Vertices col // q.1 k = v} ≤ n * (2 * L) := by
  classical
  let f : {q : Vertices col // q.1 k = v} → {q : Vertices col // q.1 0 = v} :=
    fun q => ⟨shiftVertices col k q.1, by
      change q.1.1 (slotPerm k 0) = v
      rw [slotPerm_zero]
      exact q.2⟩
  have hf : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    apply Subtype.ext
    apply DFunLike.ext
    intro x
    obtain ⟨y, hy⟩ := (slotPerm k).surjective x
    have h := congrArg (fun z : {q : Vertices col // q.1 0 = v} => z.1.1 y) he
    change p.1.1 (slotPerm k y) = q.1.1 (slotPerm k y) at h
    rwa [hy] at h
  exact (Fintype.card_le_of_injective f hf).trans (card_vertices_zero col L hL v)

private abbrev Index (r : Equiv.Perm (Fin n)) (col : Sym2 (Fin n) → κ) :=
  Positions r × Vertices col

private noncomputable def badEvent (r : Equiv.Perm (Fin n)) (col : Sym2 (Fin n) → κ)
    (e : Index r col) : PermutationLLL.CanonicalEvent (Fin n) :=
  assignment e.1.1 e.2.1

private theorem card_index_position (r : Equiv.Perm (Fin n)) (col : Sym2 (Fin n) → κ)
    (L : ℕ) (hL : ColorBound col L) (k : Fin 4) (v : Fin n) :
    (Finset.univ.filter (fun e : Index r col => e.1.1 k = v)).card ≤ 2 * L * n ^ 3 := by
  classical
  rw [← Finset.univ_product_univ,
    Finset.filter_product_left (fun p : Positions r => p.1 k = v), Finset.card_product]
  have hp : (Finset.univ.filter (fun p : Positions r => p.1 k = v)).card ≤ n := by
    simpa only [Fintype.card_subtype] using card_positions_slot r k v
  calc
    _ ≤ n * (n ^ 2 * (2 * L)) :=
      Nat.mul_le_mul hp (by simpa only [Finset.card_univ] using card_vertices col L hL)
    _ = _ := by ring

private theorem card_index_vertex (r : Equiv.Perm (Fin n)) (col : Sym2 (Fin n) → κ)
    (L : ℕ) (hL : ColorBound col L) (k : Fin 4) (v : Fin n) :
    (Finset.univ.filter (fun e : Index r col => e.2.1 k = v)).card ≤ 2 * L * n ^ 3 := by
  classical
  rw [← Finset.univ_product_univ,
    Finset.filter_product_right (fun q : Vertices col => q.1 k = v), Finset.card_product]
  have hq : (Finset.univ.filter (fun q : Vertices col => q.1 k = v)).card ≤ n * (2 * L) := by
    simpa only [Fintype.card_subtype] using card_vertices_slot col L hL k v
  calc
    _ ≤ n ^ 2 * (n * (2 * L)) :=
      Nat.mul_le_mul (by simpa only [Finset.card_univ] using card_positions r) hq
    _ = _ := by ring

/-- Each of the four domain and four range slots contributes four incidence
families. Each such family has size at most `2 * L * n^3`. -/
private theorem card_dependency (r : Equiv.Perm (Fin n)) (col : Sym2 (Fin n) → κ)
    (L : ℕ) (hL : ColorBound col L) (e : Index r col) :
    (PermutationLLL.dependency (badEvent r col) e).card ≤ 64 * L * n ^ 3 := by
  classical
  let T := (Fin 4 × Fin 4) ⊕ (Fin 4 × Fin 4)
  let S : T → Finset (Index r col) := fun t => match t with
    | Sum.inl kl => Finset.univ.filter (fun f => f.1.1 kl.2 = e.1.1 kl.1)
    | Sum.inr kl => Finset.univ.filter (fun f => f.2.1 kl.2 = e.2.1 kl.1)
  have hS : ∀ t, (S t).card ≤ 2 * L * n ^ 3 := by
    intro t
    rcases t with ⟨k, l⟩ | ⟨k, l⟩
    · exact card_index_position r col L hL l (e.1.1 k)
    · exact card_index_vertex r col L hL l (e.2.1 k)
  have hsub : PermutationLLL.dependency (badEvent r col) e ⊆ Finset.univ.biUnion S := by
    intro f hf
    have hh := (PermutationLLL.mem_dependency _ _ _).mp hf |>.2
    change ¬(Disjoint (assignment e.1.1 e.2.1).domain (assignment f.1.1 f.2.1).domain ∧
      Disjoint (assignment e.1.1 e.2.1).range (assignment f.1.1 f.2.1).range) at hh
    rcases not_and_or.mp hh with hd | hr
    · obtain ⟨v, he, hf⟩ := Finset.not_disjoint_iff.mp hd
      obtain ⟨k, hk⟩ := (mem_assignment_domain _ _ _).mp he
      obtain ⟨l, hl⟩ := (mem_assignment_domain _ _ _).mp hf
      apply Finset.mem_biUnion.mpr
      refine ⟨Sum.inl (k, l), Finset.mem_univ _, ?_⟩
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hl.trans hk.symm
    · obtain ⟨v, he, hf⟩ := Finset.not_disjoint_iff.mp hr
      obtain ⟨k, hk⟩ := (mem_assignment_range _ _ _).mp he
      obtain ⟨l, hl⟩ := (mem_assignment_range _ _ _).mp hf
      apply Finset.mem_biUnion.mpr
      refine ⟨Sum.inr (k, l), Finset.mem_univ _, ?_⟩
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hl.trans hk.symm
  calc
    _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hsub
    _ ≤ ∑ t, (S t).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : T, 2 * L * n ^ 3 := Finset.sum_le_sum fun t _ => hS t
    _ = _ := by simp [T]; ring

/-- A deliberately loose estimate suffices, and avoids division in the
natural-number counting argument. -/
private theorem numerical_bound (L : ℕ) (hn : 16 ≤ n) (hsmall : 4096 * L ≤ n) :
    4 * (64 * L * n ^ 3 + 1) ≤ n.descFactorial 4 := by
  have h1 : n ≤ 2 * (n - 1) := by omega
  have h2 : n ≤ 2 * (n - 2) := by omega
  have h3 : n ≤ 2 * (n - 3) := by omega
  have hlow : n ^ 4 ≤ 8 * n.descFactorial 4 := by
    calc
      n ^ 4 = n * n * n * n := by ring
      _ ≤ n * (2 * (n - 1)) * (2 * (n - 2)) * (2 * (n - 3)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left n h1) h2) h3
      _ = 8 * n.descFactorial 4 := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
        ring
  have hpow : 64 ≤ n ^ 4 := by
    have h := Nat.pow_le_pow_left hn 4
    norm_num at h
    omega
  have hm := Nat.mul_le_mul_right (n ^ 3) hsmall
  nlinarith

private theorem lll_bound (L : ℕ) (hn : 16 ≤ n) (hsmall : 4096 * L ≤ n) :
    4 * (1 / ((Fintype.card (Fin n)).descFactorial 4 : ℝ)) *
      (((64 * L * n ^ 3 : ℕ) : ℝ) + 1) ≤ 1 := by
  have hpos : (0 : ℝ) < (n.descFactorial 4 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (show 4 ≤ n by omega)
  simp only [Fintype.card_fin]
  calc
    _ = (4 * (((64 * L * n ^ 3 : ℕ) : ℝ) + 1)) / (n.descFactorial 4 : ℝ) := by ring
    _ ≤ 1 := (div_le_iff₀ hpos).mpr (by
      norm_num only [one_mul]
      exact_mod_cast numerical_bound L hn hsmall)

private theorem exists_avoiding (r : Equiv.Perm (Fin n)) (col : Sym2 (Fin n) → κ)
    (L : ℕ) (hn : 16 ≤ n) (hL : ColorBound col L) (hsmall : 4096 * L ≤ n) :
    ∃ π : Equiv.Perm (Fin n), ∀ e, π ∉ (badEvent r col e).event := by
  classical
  apply PermutationLLL.exists_avoiding_of_card_eq_of_four_mul
    (badEvent r col) 4 (64 * L * n ^ 3)
  · intro e
    exact assignment_card e.1.1 e.2.1
  · exact lll_bound L hn hsmall
  · exact card_dependency r col L hL

private theorem rotate_ne (hn : 16 ≤ n) (i : Fin n) : finRotate n i ≠ i := by
  let : NeZero n := ⟨by omega⟩
  have h1 : (1 : Fin n) ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < n by omega)] at hh
    omega
  intro h
  apply h1
  apply add_left_cancel (a := i)
  simpa only [finRotate_apply, add_zero] using h

private theorem rotate_twice_ne (hn : 16 ≤ n) (i : Fin n) :
    finRotate n (finRotate n i) ≠ i := by
  let : NeZero n := ⟨by omega⟩
  have h2 : (1 : Fin n) + 1 ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.add_def, Fin.val_mk, Fin.val_one', Fin.val_zero,
      Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt (show 2 < n by omega)] at hh
    norm_num at hh
  intro h
  apply h2
  apply add_left_cancel (a := i)
  simpa only [finRotate_apply, add_assoc, add_zero] using h

/-- Avoidance of the four-point bad events, together with properness, makes
all successor-edge colors distinct. -/
private theorem rainbow_of_avoiding (r : Equiv.Perm (Fin n)) (col : Sym2 (Fin n) → κ)
    (hproper : Proper col) (hfree : ∀ i, r i ≠ i) (htwo : ∀ i, r (r i) ≠ i)
    (π : Equiv.Perm (Fin n)) (hπ : ∀ e, π ∉ (badEvent r col e).event) :
    Function.Injective (fun i => col s(π i, π (r i))) := by
  classical
  have hcross : ∀ a b, col s(π a, π (r a)) = col s(π b, π (r b)) → r a ≠ b := by
    intro a b hc he
    subst b
    have hh : π a = π (r (r a)) := hproper (π (r a)) (π a) (π (r (r a)))
      (π.injective.ne (hfree a).symm) (π.injective.ne (hfree (r a))) (by
        rw [Sym2.eq_swap]
        exact hc)
    exact htwo a (π.injective hh).symm
  intro i j hc
  by_contra hij
  have hi := hfree i
  have hj := hfree j
  have hri := hcross i j hc
  have hrj := hcross j i hc.symm
  have hrij : r i ≠ r j := r.injective.ne hij
  let pfun : Fin 4 → Fin n := ![i, r i, j, r j]
  have hpfun : Function.Injective pfun := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      simp [pfun, hi, hi.symm, hj, hj.symm, hij, Ne.symm hij,
        hri, hri.symm, hrj, hrj.symm, hrij, hrij.symm] at hab ⊢
  let p : Positions r := ⟨⟨pfun, hpfun⟩, rfl, rfl⟩
  let q : Vertices col := ⟨p.1.trans π.toEmbedding, hc⟩
  apply hπ (p, q)
  apply (mem_assignment_event p.1 q.1 π).mpr
  intro k
  rfl

/-- A proper coloring of `K_n` with at most `L` unordered edges of each color
has a rainbow Hamilton cyclic ordering if `n ≥ 16` and `4096 * L ≤ n`.
No finiteness assumption on the color type is needed. -/
theorem exists_rainbow_cyclic_order (col : Sym2 (Fin n) → κ) (L : ℕ)
    (hn : 16 ≤ n) (hproper : Proper col) (hL : ColorBound col L)
    (hsmall : 4096 * L ≤ n) :
    ∃ π : Equiv.Perm (Fin n),
      Function.Injective (fun i : Fin n => col s(π i, π (finRotate n i))) := by
  obtain ⟨π, hπ⟩ := exists_avoiding (finRotate n) col L hn hL hsmall
  exact ⟨π, rainbow_of_avoiding (finRotate n) col hproper
    (rotate_ne hn) (rotate_twice_ne hn) π hπ⟩

/-- The direct `n / 4096` color-class formulation (division in `ℕ`). -/
theorem exists_rainbow_cyclic_order_of_card_le (col : Sym2 (Fin n) → κ)
    (hn : 16 ≤ n) (hproper : Proper col)
    (hbound : ∀ c, ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter
      (fun e => col e = c)).card ≤ n / 4096) :
    ∃ π : Equiv.Perm (Fin n),
      Function.Injective (fun i : Fin n => col s(π i, π (finRotate n i))) :=
  exists_rainbow_cyclic_order col (n / 4096) hn hproper hbound (Nat.mul_div_le n 4096)

/-- A chosen rainbow Hamilton cyclic ordering, represented as a permutation. -/
noncomputable def rainbowCyclicOrder (col : Sym2 (Fin n) → κ) (L : ℕ)
    (hn : 16 ≤ n) (hproper : Proper col) (hL : ColorBound col L)
    (hsmall : 4096 * L ≤ n) : Equiv.Perm (Fin n) :=
  Classical.choose (exists_rainbow_cyclic_order col L hn hproper hL hsmall)

/-- The `n` cyclic-edge colors of the chosen ordering are pairwise distinct. -/
theorem rainbowCyclicOrder_injective (col : Sym2 (Fin n) → κ) (L : ℕ)
    (hn : 16 ≤ n) (hproper : Proper col) (hL : ColorBound col L)
    (hsmall : 4096 * L ≤ n) :
    Function.Injective (fun i : Fin n =>
      col s(rainbowCyclicOrder col L hn hproper hL hsmall i,
        rainbowCyclicOrder col L hn hproper hL hsmall (finRotate n i))) :=
  Classical.choose_spec (exists_rainbow_cyclic_order col L hn hproper hL hsmall)

end RainbowHamilton
