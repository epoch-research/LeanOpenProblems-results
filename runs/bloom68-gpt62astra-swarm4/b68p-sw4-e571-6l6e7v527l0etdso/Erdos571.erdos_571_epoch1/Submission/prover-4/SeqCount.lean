import Submission.AnchorTypes

/-! # Counting walks and simple paths, represented by vertex sequences -/

namespace Erdos571.Anchor.SeqCount

open Finset
open scoped Classical

variable {V : Type*} {k : ℕ}

/-- All length-`k` walks in `G`; reverse walks are counted separately. -/
noncomputable def walks [Fintype V] (G : SimpleGraph V) (k : ℕ) : Finset (Seq V k) :=
  univ.filter (Seq.Steps G)

/-- Length-`k` paths with no repeated vertices. -/
noncomputable def paths [Fintype V] (G : SimpleGraph V) (k : ℕ) : Finset (Seq V k) :=
  univ.filter fun p => p.Steps G ∧ Function.Injective p

/-- Walks starting in a prescribed vertex set. -/
noncomputable def walksStartingIn [Fintype V] (G : SimpleGraph V) (k : ℕ) (X : Finset V) :
    Finset (Seq V k) := (walks G k).filter fun p => p.first ∈ X

/-- Walks starting at a specified vertex. -/
noncomputable def walksFrom [Fintype V] (G : SimpleGraph V) (k : ℕ) (x : V) :
    Finset (Seq V k) := (walks G k).filter fun p => p.first = x

/-- Full walks whose `j`-step segment beginning at position `a` belongs to `S`. -/
noncomputable def segWalks [Fintype V] (G : SimpleGraph V) (a j k : ℕ) (h : a+j ≤ k)
    (S : Finset (Seq V j)) : Finset (Seq V k) :=
  (walks G k).filter fun p => p.seg a j h ∈ S

@[simp] theorem mem_walks [Fintype V] {G : SimpleGraph V} {p : Seq V k} :
    p ∈ walks G k ↔ p.Steps G := by simp [walks]

@[simp] theorem mem_paths [Fintype V] {G : SimpleGraph V} {p : Seq V k} :
    p ∈ paths G k ↔ p.Steps G ∧ Function.Injective p := by simp [paths]

@[simp] theorem mem_walksStartingIn [Fintype V] {G : SimpleGraph V} {X : Finset V}
    {p : Seq V k} : p ∈ walksStartingIn G k X ↔ p.Steps G ∧ p.first ∈ X := by
  simp [walksStartingIn]

@[simp] theorem mem_walksFrom [Fintype V] {G : SimpleGraph V} {x : V} {p : Seq V k} :
    p ∈ walksFrom G k x ↔ p.Steps G ∧ p.first = x := by simp [walksFrom]

@[simp] theorem mem_segWalks [Fintype V] {G : SimpleGraph V} {a j : ℕ} {h : a+j ≤ k}
    {S : Finset (Seq V j)} {p : Seq V k} :
    p ∈ segWalks G a j k h S ↔ p.Steps G ∧ p.seg a j h ∈ S := by simp [segWalks]

private def snocEquiv (V : Type*) (k : ℕ) : (Σ _ : Seq V k, V) ≃ Seq V (k+1) where
  toFun t := Fin.snoc t.1 t.2
  invFun q := ⟨Fin.init q, q.last⟩
  left_inv := fun ⟨p, v⟩ => by simp [Seq.last]
  right_inv q := Fin.snoc_init_self q

private def consEquiv (V : Type*) (k : ℕ) : (Σ _ : Seq V k, V) ≃ Seq V (k+1) where
  toFun t := Fin.cons t.2 t.1
  invFun q := ⟨Fin.tail q, q.first⟩
  left_inv := fun ⟨p, v⟩ => by simp [Seq.first]
  right_inv q := Fin.cons_self_tail q

private theorem card_branches {P A Q : Type*} (e : (Σ _ : P, A) ≃ Q)
    (T : Finset P) (N : P → Finset A) (U : Finset Q)
    (h : ∀ p a, e ⟨p, a⟩ ∈ U ↔ p ∈ T ∧ a ∈ N p) :
    U.card = ∑ p ∈ T, (N p).card := by
  rw [← card_sigma]
  exact (card_equiv e (fun ⟨p, a⟩ => mem_sigma.trans (h p a).symm)).symm

/-- Checking adjacency after appending a vertex requires just one new edge. -/
theorem steps_snoc (G : SimpleGraph V) (p : Seq V k) (v : V) :
    Seq.Steps G (Fin.snoc p v : Seq V (k+1)) ↔ p.Steps G ∧ G.Adj p.last v := by
  unfold Seq.Steps
  rw [Fin.forall_fin_succ']
  simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Seq.last]

/-- Checking adjacency after prepending a vertex requires just one new edge. -/
theorem steps_cons (G : SimpleGraph V) (v : V) (p : Seq V k) :
    Seq.Steps G (Fin.cons v p : Seq V (k+1)) ↔ G.Adj v p.first ∧ p.Steps G := by
  unfold Seq.Steps
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_succ, Seq.first]

/-- The segment of full length recovers the original sequence. -/
theorem seg_full (p : Seq V k) : p.seg 0 k (by omega) = p := by
  funext i
  apply congrArg p
  apply Fin.ext
  simp

/-- Appending a vertex after the segment has no effect on it. -/
theorem seg_snoc (p : Seq V k) (v : V) (a j : ℕ) (h : a+j ≤ k) :
    Seq.seg (Fin.snoc p v : Seq V (k+1)) a j (by omega) = p.seg a j h := by
  funext i
  let t : Fin (k+1) := ⟨a+i.val, by have := i.isLt; omega⟩
  exact Fin.snoc_castSucc (α := fun _ => V) v p t

/-- Prepending a vertex moves the same segment one position to the right. -/
theorem seg_cons (v : V) (p : Seq V k) (a j : ℕ) (h : a+j ≤ k) :
    Seq.seg (Fin.cons v p : Seq V (k+1)) (a+1) j (by omega) = p.seg a j h := by
  funext i
  let t : Fin (k+1) := ⟨a+i.val, by have := i.isLt; omega⟩
  have hi : (⟨a+1+i.val, by have := i.isLt; omega⟩ : Fin (k+1+1)) = t.succ := by
    apply Fin.ext
    change a+1+i.val = a+i.val+1
    omega
  exact (congrArg (Fin.cons v p : Seq V (k+1)) hi).trans (Fin.cons_succ (α := fun _ => V) v p t)

/-- A walk of length zero is determined by its only vertex. -/
@[simp] theorem card_walksStartingIn_zero [Fintype V] (G : SimpleGraph V) (X : Finset V) :
    (walksStartingIn G 0 X).card = X.card := by
  let e : V ≃ Seq V 0 :=
    { toFun := fun x _ => x
      invFun := fun p => p.first
      left_inv := fun _ => rfl
      right_inv := fun p => funext fun i => congrArg p (by apply Fin.ext; simp) }
  symm
  apply card_equiv e
  intro x
  simp [e, Seq.Steps, Seq.first]

@[simp] theorem walksStartingIn_univ [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    walksStartingIn G k univ = walks G k := by ext p; simp

@[simp] theorem walksStartingIn_singleton [Fintype V] (G : SimpleGraph V) (k : ℕ) (x : V) :
    walksStartingIn G k {x} = walksFrom G k x := by ext p; simp

/-- Membership in the finite set of vertices is membership in the range of the tuple. -/
theorem mem_vertices_iff [DecidableEq V] {p : Seq V k} {v : V} : v ∈ p.Vertices ↔ v ∈ Set.range p := by
  simp [Seq.Vertices, Set.mem_range]

/-- A `k`-step path visits at most `k+1` vertices, even without injectivity. -/
theorem card_vertices_le [DecidableEq V] (p : Seq V k) : p.Vertices.card ≤ k+1 := by
  calc p.Vertices.card ≤ (univ : Finset (Fin (k+1))).card := card_image_le
       _ = k+1 := card_fin _

@[simp] theorem card_paths_zero [Fintype V] (G : SimpleGraph V) : (paths G 0).card = Fintype.card V := by
  have hinj (p : Seq V 0) : Function.Injective p := by
    intro i j _
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  have heq : paths G 0 = walks G 0 := by ext p; simp [hinj]
  rw [heq, ← walksStartingIn_univ G 0, card_walksStartingIn_zero, card_univ]

variable [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]

omit [Fintype V] in
private theorem card_right_extensions (T : Finset (Seq V k)) (U : Finset (Seq V (k+1)))
    (h : ∀ (p : Seq V k) (v : V), (Fin.snoc p v : Seq V (k+1)) ∈ U ↔ p ∈ T ∧ G.Adj p.last v) :
    U.card = ∑ p ∈ T, G.degree p.last := by
  apply card_branches (snocEquiv V k) T (fun p => G.neighborFinset p.last) U
  intro p v
  exact (h p v).trans (by rw [G.mem_neighborFinset])

omit [Fintype V] in
private theorem card_left_extensions (T : Finset (Seq V k)) (U : Finset (Seq V (k+1)))
    (h : ∀ (p : Seq V k) (v : V), (Fin.cons v p : Seq V (k+1)) ∈ U ↔ p ∈ T ∧ G.Adj v p.first) :
    U.card = ∑ p ∈ T, G.degree p.first := by
  apply card_branches (consEquiv V k) T (fun p => G.neighborFinset p.first) U
  intro p v
  change (Fin.cons v p : Seq V (k+1)) ∈ U ↔ _
  rw [h, G.mem_neighborFinset, G.adj_comm]

/-- Exact last-step decomposition for walks whose first vertex is in `X`. -/
theorem card_walksStartingIn_succ (k : ℕ) (X : Finset V) :
    (walksStartingIn G (k+1) X).card = ∑ p ∈ walksStartingIn G k X, G.degree p.last := by
  apply card_right_extensions
  intro p v
  simp only [mem_walksStartingIn, steps_snoc, Seq.first, Fin.snoc_apply_zero]
  tauto

/-- Uniform upper bound for walks with a specified set of starting vertices. -/
theorem card_walksStartingIn_le {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (k : ℕ) (X : Finset V) :
    (walksStartingIn G k X).card ≤ X.card * D^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [card_walksStartingIn_succ, pow_succ, ← mul_assoc]
    exact (sum_le_card_nsmul _ _ _ (fun p _ => hD p.last)).trans (Nat.mul_le_mul_right D ih)

/-- Uniform lower bound for walks with a specified set of starting vertices. -/
theorem le_card_walksStartingIn {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (k : ℕ) (X : Finset V) :
    X.card * d^k ≤ (walksStartingIn G k X).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [card_walksStartingIn_succ, pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right d ih).trans (card_nsmul_le_sum _ _ _ (fun p _ => hd p.last))

/-- Upper bound for all walks. -/
theorem card_walks_le {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (k : ℕ) :
    (walks G k).card ≤ Fintype.card V * D^k := by
  simpa using card_walksStartingIn_le G hD k univ

/-- Lower bound for all walks. -/
theorem le_card_walks {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (k : ℕ) :
    Fintype.card V * d^k ≤ (walks G k).card := by
  simpa using le_card_walksStartingIn G hd k univ

/-- Upper bound with a fixed starting vertex. -/
theorem card_walksFrom_le {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (k : ℕ) (x : V) :
    (walksFrom G k x).card ≤ D^k := by
  simpa using card_walksStartingIn_le G hD k {x}

/-- Lower bound with a fixed starting vertex. -/
theorem le_card_walksFrom {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (k : ℕ) (x : V) :
    d^k ≤ (walksFrom G k x).card := by
  simpa using le_card_walksStartingIn G hd k {x}

/-- Exact last-step decomposition for simple paths: the new neighbor cannot be an old vertex. -/
theorem card_paths_succ [DecidableEq V] (k : ℕ) : (paths G (k+1)).card =
    ∑ p ∈ paths G k, (G.neighborFinset p.last \ p.Vertices).card := by
  apply card_branches (snocEquiv V k)
  intro p v
  change (Fin.snoc p v : Seq V (k+1)) ∈ paths G (k+1) ↔ _
  simp only [mem_paths, steps_snoc, Fin.snoc_injective_iff, mem_sdiff, SimpleGraph.mem_neighborFinset,
    mem_vertices_iff]
  tauto

/-- Greedy lower bound: at every extension there are at least `d-k` unused neighbors. -/
theorem le_card_paths {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (k : ℕ) :
    Fintype.card V * (d-k)^k ≤ (paths G k).card := by
  suffices H : ∀ (r : ℕ), r ≤ d-k → Fintype.card V * r^k ≤ (paths G k).card from H _ le_rfl
  induction k with
  | zero => simp
  | succ k ih =>
    intro r hr
    rw [pow_succ, ← mul_assoc, card_paths_succ]
    refine (Nat.mul_le_mul_right r (ih r (by omega))).trans ?_
    apply card_nsmul_le_sum
    intro p _
    have hc := card_vertices_le p
    have hn := hd p.last
    have hs := le_card_sdiff p.Vertices (G.neighborFinset p.last)
    rw [G.card_neighborFinset_eq_degree] at hs
    omega

/-- For `d ≥ 2*k`, simple paths contribute at least `2⁻ᵏ` times the walk lower bound. -/
theorem card_mul_pow_le_two_pow_mul_paths {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (k : ℕ)
    (hk : 2*k ≤ d) : Fintype.card V * d^k ≤ 2^k * (paths G k).card := by
  calc Fintype.card V * d^k ≤ Fintype.card V * (2 * (d-k))^k :=
         Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
       _ = 2^k * (Fintype.card V * (d-k)^k) := by rw [mul_pow]; ac_rfl
       _ ≤ _ := Nat.mul_le_mul_left _ (le_card_paths G hd k)

private theorem half_pow_sub (d k : ℕ) (h : 2*k*k ≤ d) : d^k ≤ 2 * (d-k)^k := by
  cases k with
  | zero => simp
  | succ k =>
    have hk : k+1 ≤ d := by nlinarith
    have hh : (2:ℤ)*(k+1)*(k+1) ≤ d := by exact_mod_cast h
    have hki : (k:ℤ)+1 ≤ d := by exact_mod_cast hk
    have hb := pow_add_mul_le_add_pow (a := (d:ℤ)) (b := -((k:ℤ)+1))
      (by positivity) (by omega) (k+1)
    have hm := mul_le_mul_of_nonneg_right hh (show 0 ≤ (d:ℤ)^k by positivity)
    simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one, ← sub_eq_add_neg] at hb
    zify [hk]
    rw [pow_succ (d:ℤ)] at hb ⊢
    nlinarith only [hm, hb]

/-- Once `d ≥ 2*k²`, at least half of the lower bound `|V| dᵏ` is attained by simple paths. -/
theorem card_mul_pow_le_twice_paths {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (k : ℕ)
    (hk : 2*k*k ≤ d) : Fintype.card V * d^k ≤ 2 * (paths G k).card := by
  calc Fintype.card V * d^k ≤ Fintype.card V * (2 * (d-k)^k) :=
         Nat.mul_le_mul_left _ (half_pow_sub d k hk)
       _ = 2 * (Fintype.card V * (d-k)^k) := by ac_rfl
       _ ≤ _ := Nat.mul_le_mul_left _ (le_card_paths G hd k)

omit [G.LocallyFinite] in
private theorem card_segWalks_full_le (j : ℕ) (S : Finset (Seq V j)) :
    (segWalks G 0 j j (by omega) S).card ≤ S.card := by
  apply card_le_card
  intro p hp
  simpa only [seg_full] using (mem_segWalks.mp hp).2

/-- A prescribed set of words of length `j` can occur at a fixed position in at most
`|S| D^(k-j)` full `k`-step walks. This does not assume that the words in `S` are walks. -/
theorem card_segWalks_le {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (a j k : ℕ) (h : a+j ≤ k)
    (S : Finset (Seq V j)) : (segWalks G a j k h S).card ≤ S.card * D^(k-j) := by
  induction k generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    have hj : j = 0 := by omega
    subst a j
    simpa using card_segWalks_full_le G 0 S
  | succ k ih =>
    by_cases hj : j = k+1
    · subst j
      have ha : a = 0 := by omega
      subst a
      simpa using card_segWalks_full_le G _ S
    have hjk : j ≤ k := by omega
    rw [show k+1-j = k-j+1 by omega, pow_succ, ← mul_assoc]
    cases a with
    | zero =>
      have h' : 0+j ≤ k := by omega
      rw [card_right_extensions G (segWalks G 0 j k h' S) _ ?_]
      · exact (sum_le_card_nsmul _ _ _ (fun p _ => hD p.last)).trans
          (Nat.mul_le_mul_right D (ih 0 h'))
      · intro p v
        simp only [mem_segWalks, steps_snoc, seg_snoc p v 0 j h']
        tauto
    | succ a =>
      have h' : a+j ≤ k := by omega
      rw [card_left_extensions G (segWalks G a j k h' S) _ ?_]
      · exact (sum_le_card_nsmul _ _ _ (fun p _ => hD p.first)).trans
          (Nat.mul_le_mul_right D (ih a h'))
      · intro p v
        simp only [mem_segWalks, steps_cons, seg_cons v p a j h']
        tauto

end Erdos571.Anchor.SeqCount
