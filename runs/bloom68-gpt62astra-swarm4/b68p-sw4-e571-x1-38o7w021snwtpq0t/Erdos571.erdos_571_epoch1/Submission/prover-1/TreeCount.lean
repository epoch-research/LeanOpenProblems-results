import FormalConjecturesUtil

/-! A finite tree counting and high minimum degree reduction for rational Turán exponents. -/

open SimpleGraph Fintype Finset Filter Asymptotics Function

namespace Erdos571.TreeCount

universe u

/-- Repeatedly delete vertices of degree less than `d` while a positive edge surplus remains. -/
lemma density_core {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (he : d * card V < #G.edgeFinset) :
    ∃ m : ℕ, 0 < m ∧ m ≤ card V ∧ ∃ H : SimpleGraph (Fin m),
      H ⊑ G ∧ (open Classical in ∀ v, d ≤ H.degree v) := by
  classical
  generalize hn : card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    have nv : Nonempty V := by
      by_contra! h
      simp only [card_of_isEmpty, mul_zero, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (fun a _ ↦ isEmptyElim a))] at he
      omega
    let e := Fintype.equivFin V
    by_cases h : ∀ v, d ≤ G.degree v
    · refine ⟨_, card_pos, hn.le, G.map e.toEmbedding, ⟨(Iso.map e G).symm.toCopy⟩, ?_⟩
      intro v
      obtain ⟨w,rfl⟩ := e.surjective v
      convert! (h w).trans ((Iso.map e G).toCopy.degree_le w) using 1
      congr 1
      apply Subsingleton.elim
    · push Not at h
      obtain ⟨v,hv⟩ := h
      let W := ({v}ᶜ : Set V)
      let H := G.induce W
      have hW : card W = n-1 := by rw [Fintype.card_compl_set, Fintype.card_unique (α := ({v} : Set V)), hn]
      have hn' := Fintype.card_pos (α := V)
      have h1 : 0 < n := hn ▸ hn'
      have h2 : d * card W < #H.edgeFinset := by
        rw [hW, Nat.mul_sub, mul_one, ← hn]
        change _ < #(G.induce {v}ᶜ).edgeFinset
        rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet]
        have hdle : d ≤ d * card V := Nat.le_mul_of_pos_right _ hn'
        omega
      obtain ⟨m,hm,hc,J,hJ,hh⟩ := ih _ (by omega : n-1 < n) H h2 hW
      exact ⟨m,hm,hc.trans (Nat.sub_le _ _),J,hJ.trans ⟨Copy.induce G W⟩,hh⟩

/-- Parent of vertex `i+1`, among the vertices `0, …, i`. -/
abbrev Parents := (i : ℕ) → Fin (i+1)

def Good {V : Type*} (p : Parents) (G : SimpleGraph V) :
    (k : ℕ) → (Fin (k+1) ↪ V) → Prop
  | 0, _ => True
  | k+1, f => Good p G k (Fin.Embedding.init f) ∧
      G.Adj (f (p k).castSucc) (f (Fin.last (k+1)))

/-- Labelled copies of the first `k` edges of an ordered tree. -/
abbrev Placements {V : Type*} (p : Parents) (G : SimpleGraph V) (k : ℕ) :=
  {f : Fin (k+1) ↪ V // Good p G k f}

lemma good_parent_iff {V : Type*} (p : Parents) (G : SimpleGraph V) (k : ℕ)
    (f : Fin (k+1) ↪ V) :
    Good p G k f ↔ ∀ i : Fin k,
      G.Adj (f ⟨p i, by have := (p i).isLt; omega⟩) (f i.succ) := by
  induction k with
  | zero => simp [Good]
  | succ k ih =>
    rw [Good, ih, Fin.forall_fin_succ']
    rfl

lemma count_lower {V : Type*} [Fintype V] (p : Parents) (G : SimpleGraph V) [DecidableRel G.Adj]
    (k d : ℕ) (h : ∀ v, d+k ≤ G.degree v) :
    card V * d^k ≤ Nat.card (Placements p G k) := by
  classical
  induction k with
  | zero =>
    simp only [pow_zero, mul_one]
    let f : V → Placements p G 0 := fun a ↦ ⟨⟨fun _ ↦ a, fun i j _ ↦ by exact Subsingleton.elim (α := Fin 1) i j⟩, trivial⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective f (fun a b e ↦ congrArg (fun x : Placements p G 0 ↦ x.val 0) e)
  | succ k ih =>
    replace ih := ih fun v ↦ (show d+k ≤ d+(k+1) by omega).trans (h v)
    let N (f : Placements p G k) := G.neighborFinset (f.val (p k)) \ Finset.univ.map f.val
    have hc (f : Placements p G k) : d ≤ #(N f) := by
      have h₁ := h (f.val (p k))
      have h₂ := Finset.le_card_sdiff (Finset.univ.map f.val) (G.neighborFinset (f.val (p k)))
      simp only [Finset.card_map, card_univ, Fintype.card_fin, card_neighborFinset_eq_degree] at h₂
      dsimp only [N]
      omega
    have h₀ {f : Placements p G k} (v : N f) : (v:V) ∉ Set.range f.val := by
      intro ⟨i, hi⟩
      exact (mem_sdiff.mp v.prop).2 (mem_map.mpr ⟨i,mem_univ _,hi⟩)
    let extend : ((f : Placements p G k) × ↑(N f)) → Placements p G (k+1) := fun ⟨f,v⟩ ↦
      ⟨Fin.Embedding.snoc f.val (h₀ v), by
        simp only [Good, Fin.Embedding.init_snoc, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last]
        exact ⟨f.prop, (G.mem_neighborFinset _ _).mp (mem_sdiff.mp v.prop).1⟩⟩
    have hi : Injective extend := by
      rintro ⟨f,v⟩ ⟨g,w⟩ he
      have eq := congrArg (fun t : Placements p G (k+1) ↦ Fin.Embedding.init t.val) he
      simp only [extend, Fin.Embedding.init_snoc] at eq
      obtain rfl := Subtype.ext eq
      have eq' := congrArg (fun t : Placements p G (k+1) ↦ t.val (Fin.last (k+1))) he
      simp only [extend, Fin.Embedding.snoc_last] at eq'
      obtain rfl := Subtype.ext eq'
      rfl
    have hle := Fintype.card_le_of_injective extend hi
    simp only [Fintype.card_sigma, Fintype.card_coe] at hle
    simp only [Nat.card_eq_fintype_card] at ih ⊢
    calc
      _ = card V * d^k * d := by ring
      _ ≤ card (Placements p G k) * d := Nat.mul_le_mul_right _ ih
      _ = ∑ _ : Placements p G k, d := by simp
      _ ≤ _ := (Finset.sum_le_sum fun f _ ↦ hc f).trans hle

/-- `t` trees, all distinct as labelled embeddings, which agree on the specified root set.
No disjointness is asserted for the remaining vertices. -/
def SharedRoots {V : Type*} (p : Parents) (G : SimpleGraph V) {b r : ℕ}
    (root : Fin r → Fin (b+1)) (t : ℕ) : Prop :=
  ∃ x : Fin r → V, ∃ f : Fin t ↪ Placements p G b, ∀ i j, (f i).val (root j) = x j

lemma sharedRoots_of_card {V : Type*} [Fintype V] [Nonempty V] {p : Parents} {G : SimpleGraph V}
    {b r t : ℕ} (root : Fin r → Fin (b+1)) (h : card V ^ r * t ≤ Nat.card (Placements p G b)) :
    SharedRoots p G root t := by
  classical
  let f (a : Placements p G b) : Fin r → V := fun j ↦ a.val (root j)
  have h' : card (Fin r → V) * t ≤ card (Placements p G b) := by
    simpa [Nat.card_eq_fintype_card] using h
  obtain ⟨x,hx⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f h'
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := Fin t)
    (β := {a : Placements p G b | f a = x}) (by simpa [Fintype.card_subtype] using hx)
  use x, g.trans (Function.Embedding.subtype _)
  intro i j
  exact congrFun (g i).prop j

lemma SharedRoots.of_copy {V W : Type*} {p : Parents} {G : SimpleGraph V} {H : SimpleGraph W}
    {b r t : ℕ} {root : Fin r → Fin (b+1)} (h : SharedRoots p G root t) (c : Copy G H) :
    SharedRoots p H root t := by
  obtain ⟨x,f,hf⟩ := h
  let lift (a : Placements p G b) : Placements p H b := ⟨a.val.trans c.toEmbedding,
    (good_parent_iff _ _ _ _).mpr fun i ↦ c.toHom.map_adj ((good_parent_iff _ _ _ _).mp a.prop i)⟩
  have hl : Injective lift := by
    intro a b hab
    apply Subtype.ext
    ext i
    apply c.injective
    exact congrArg (fun a : Placements p H _ ↦ a.val i) hab
  refine ⟨fun j ↦ c (x j), f.trans ⟨lift,hl⟩, fun i j ↦ ?_⟩
  exact congrArg c (hf _ _)

/-- A purely polynomial high-edge condition that forces many copies agreeing on the roots. -/
lemma sharedRoots_of_power {V : Type*} [Fintype V] (p : Parents) (G : SimpleGraph V)
    [DecidableRel G.Adj] {b r t d : ℕ} (root : Fin (r+1) → Fin (b+1))
    (hd : card V ^ r * t ≤ d^b) (he : (d+b)*card V < #G.edgeFinset) :
    SharedRoots p G root t := by
  classical
  obtain ⟨m,hm,hmc,H,⟨c⟩,hH⟩ := density_core G he
  have : NeZero m := ⟨hm.ne'⟩
  apply SharedRoots.of_copy (c := c)
  apply sharedRoots_of_card
  calc
    card (Fin m) ^ (r+1) * t = m * (m^r*t) := by simp [pow_succ]; ring
    _ ≤ m*d^b := by gcongr; exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmc _)).trans hd
    _ ≤ Nat.card (Placements p H b) := by simpa using count_lower p H b d hH

/-- The known upper bound for forbidding the *family* of all sufficiently large rooted powers. -/
theorem sharedRoots_of_many_edges {V : Type*} [Fintype V] [Nonempty V]
    (p : Parents) (G : SimpleGraph V) [DecidableRel G.Adj] {b r t : ℕ} (hb : 0 < b)
    (root : Fin (r+1) → Fin (b+1))
    (he : (2*(t:ℝ)+b)*(card V : ℝ)^(1+(r:ℝ)/b) < #G.edgeFinset) :
    SharedRoots p G root t := by
  classical
  let N := Fintype.card V
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  have hn₀ : 0 < (N:ℝ) := by linarith
  let z : ℝ := (N:ℝ)^((r:ℝ)/b)
  have hz : 1 ≤ z := Real.one_le_rpow hn (by positivity)
  have hp : z^b = (N:ℝ)^r := by
    rw [← Real.rpow_natCast]
    dsimp only [z]
    rw [← Real.rpow_mul hn₀.le, div_mul_cancel₀ _ (by positivity : (b:ℝ) ≠ 0), Real.rpow_natCast]
  have hd : N^r ≤ ⌈z⌉₊ ^ b := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ z) (Nat.le_ceil z) b
    rw [hp] at this
    exact_mod_cast this
  apply sharedRoots_of_power p G root (d := t * ⌈z⌉₊)
  · rw [mul_pow]
    exact (Nat.mul_le_mul hd (Nat.le_pow hb)).trans_eq (Nat.mul_comm ..)
  · have h₁ : (⌈z⌉₊ : ℝ) ≤ 2*z := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ z)]
    have h₂ : ((t*⌈z⌉₊+b : ℕ):ℝ) ≤ (2*t+b)*z := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg t), mul_nonneg (Nat.cast_nonneg b) (sub_nonneg.mpr hz)]
    have he' : (2*(t:ℝ)+b) * z * N < (#G.edgeFinset:ℝ) := by
      change (2*(t:ℝ)+b) * (N:ℝ) ^ (1 + (r:ℝ)/b) < (#G.edgeFinset:ℝ) at he
      rw [Real.rpow_add hn₀, Real.rpow_one] at he
      dsimp only [z]
      linarith
    exact_mod_cast lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₂ hn₀.le) he'

end Erdos571.TreeCount
