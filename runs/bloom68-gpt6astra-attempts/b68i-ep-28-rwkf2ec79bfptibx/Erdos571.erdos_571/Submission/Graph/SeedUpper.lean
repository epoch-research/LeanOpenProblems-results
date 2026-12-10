import Submission.Graph.Constructions

/-!
# Linear upper bounds for every power of the seed

The endpoint-rooted length-two path has powers which are subdivided stars.
A greedy embedding uses minimum degree `2 * t`; deleting a vertex of smaller
degree then gives the uniform bound `ex(n, seed.power t) ≤ 2 * t * n`.
The zero power is handled as well (its only vertex is an isolated root).
-/

namespace Erdos571Proof

open SimpleGraph Finset

namespace RootedGraph

@[simp] theorem seed_adj_root_nonroot (r : Fin 1) (u : Fin 2) :
    seed.graph.Adj (.inl r) (.inr u) ↔ u = 0 := by
  change (((Sum.inl r : Fin 1 ⊕ Fin 2) = .inr 0 ∧ _ ≠ _) ∨
    ((Sum.inr u : Fin 1 ⊕ Fin 2) = .inr 0 ∧ _ ≠ _)) ↔ _
  simp

@[simp] theorem seed_adj_nonroot_nonroot (u v : Fin 2) :
    seed.graph.Adj (.inr u) (.inr v) ↔
      (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := by
  change (((Sum.inr u : Fin 1 ⊕ Fin 2) = .inr 0 ∧ _ ≠ _) ∨
    ((Sum.inr v : Fin 1 ⊕ Fin 2) = .inr 0 ∧ _ ≠ _)) ↔ _
  simp

/-- An injective placement of the root and the two vertices of each arm gives
an ordinary graph copy as soon as the two arm edges are present. -/
def seedPowerCopy {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (f : seed.PowerVertex t → V) (hf : Function.Injective f)
    (hr : ∀ i, G.Adj (f (.inl 0)) (f (.inr (i, 0))))
    (ha : ∀ i, G.Adj (f (.inr (i, 0))) (f (.inr (i, 1)))) :
    (seed.power t).Copy G where
  toHom :=
    { toFun := f
      map_rel' := by
        intro x y h
        rcases x with r | ⟨i, u⟩ <;> rcases y with s | ⟨j, v⟩
        · exact (seed.independent r s h.1).elim
        · have hv : v = 0 := (seed_adj_root_nonroot r v).mp h.1
          subst v
          fin_cases r
          exact hr j
        · have hu : u = 0 := (seed_adj_root_nonroot s u).mp h.1.symm
          subst u
          fin_cases s
          exact (hr i).symm
        · have hij : i = j := h.2
          subst j
          have huv := (seed_adj_nonroot_nonroot u v).mp h.1
          fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.adj_comm] }
  injective' := hf

private def seedExtend {V : Type*} {t : ℕ}
    (f : seed.PowerVertex t → V) (a b : V) : seed.PowerVertex (t + 1) → V
  | .inl r => f (.inl r)
  | .inr (i, u) => Fin.lastCases (if u = 0 then a else b)
      (fun j => f (.inr (j, u))) i

private theorem seedExtend_injective {V : Type*} {t : ℕ}
    (f : seed.PowerVertex t → V) (hf : Function.Injective f)
    {a b : V} (hab : a ≠ b) (ha : ∀ v, a ≠ f v) (hb : ∀ v, b ≠ f v) :
    Function.Injective (seedExtend f a b) := by
  intro x y h
  rcases x with r | ⟨i, u⟩ <;> rcases y with s | ⟨j, v⟩
  · exact congrArg Sum.inl (Sum.inl.inj (hf h))
  · cases j using Fin.lastCases with
    | last =>
      fin_cases v <;> simp [seedExtend] at h
      · exact (ha _ h.symm).elim
      · exact (hb _ h.symm).elim
    | cast j =>
      have he := hf (by simpa [seedExtend] using h)
      cases he
  · cases i using Fin.lastCases with
    | last =>
      fin_cases u <;> simp [seedExtend] at h
      · exact (ha _ h).elim
      · exact (hb _ h).elim
    | cast i =>
      have he := hf (by simpa [seedExtend] using h)
      cases he
  · cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        fin_cases u <;> fin_cases v <;> simp_all [seedExtend, Ne.symm hab]
      | cast j =>
        fin_cases u <;> simp [seedExtend] at h
        · exact (ha _ h).elim
        · exact (hb _ h).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        fin_cases v <;> simp [seedExtend] at h
        · exact (ha _ h.symm).elim
        · exact (hb _ h.symm).elim
      | cast j =>
        have he := hf (by simpa [seedExtend] using h)
        have hp := Sum.inr.inj he
        cases hp
        rfl

/-- The greedy tree embedding: the prescribed root may be any host vertex. -/
theorem seed_power_copy_of_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (z : V) (hd : ∀ v, 2 * t ≤ G.degree v) :
    ∃ f : (seed.power t).Copy G, f (.inl 0) = z := by
  classical
  induction t with
  | zero =>
    let f : seed.PowerVertex 0 → V := fun _ => z
    refine ⟨seedPowerCopy f ?_ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i), rfl⟩
    intro x y _
    rcases x with r | ⟨i, u⟩ <;> rcases y with s | ⟨j, v⟩
    · congr 1
      exact Subsingleton.elim _ _
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i
  | succ t ih =>
    obtain ⟨f, hfz⟩ := ih (fun v => (by omega : 2 * t ≤ 2 * (t + 1)).trans (hd v))
    let S : Finset V := univ.image f
    have hS : S.card = 1 + t * 2 := by
      change (univ.image (fun v => f v)).card = _
      rw [card_image_of_injective _ (show Function.Injective (fun v => f v) from
        fun _ _ h => f.injective h), card_univ, card_powerVertex]
    have hdeg (v : V) : S.card < (G.neighborFinset v).card := by
      rw [hS, G.card_neighborFinset_eq_degree]
      have := hd v
      omega
    obtain ⟨a, haz, haS⟩ := exists_mem_notMem_of_card_lt_card (hdeg z)
    obtain ⟨b, hba, hbS⟩ := exists_mem_notMem_of_card_lt_card (hdeg a)
    have hza : G.Adj z a := by simpa using haz
    have hab : G.Adj a b := by simpa using hba
    have ha (v) : a ≠ f v := by
      intro he
      apply haS
      exact mem_image.mpr ⟨v, mem_univ _, he.symm⟩
    have hb (v) : b ≠ f v := by
      intro he
      apply hbS
      exact mem_image.mpr ⟨v, mem_univ _, he.symm⟩
    refine ⟨seedPowerCopy (seedExtend f a b)
      (seedExtend_injective f f.injective hab.ne ha hb) ?_ ?_, hfz⟩
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [seedExtend, hfz] using hza
      | cast i =>
        simpa [seedExtend] using f.toHom.map_rel
          (show (seed.power t).Adj (.inl 0) (.inr (i, 0)) from ⟨(seed_adj_root_nonroot 0 0).mpr rfl, trivial⟩)
    · intro i
      cases i using Fin.lastCases with
      | last => simpa [seedExtend] using hab
      | cast i =>
        simpa [seedExtend] using f.toHom.map_rel
          (show (seed.power t).Adj (.inr (i, 0)) (.inr (i, 1)) from ⟨(seed_adj_nonroot_nonroot 0 1).mpr (Or.inl ⟨rfl, by decide⟩), rfl⟩)

/-- A nonempty host of minimum degree at least twice the number of arms contains
that subdivided star. -/
theorem seed_power_isContained_of_minDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (hd : 2 * t ≤ G.minDegree) :
    (seed.power t).IsContained G := by
  obtain ⟨z⟩ := ‹Nonempty V›
  obtain ⟨f, _⟩ := seed_power_copy_of_degree G t z
    (fun v => hd.trans (G.minDegree_le_degree v))
  exact ⟨f⟩

/-- Uniform linear extremal bound, including the edgeless zero power. -/
theorem extremalNumber_seed_power_le (t n : ℕ) :
    extremalNumber n (seed.power t) ≤ 2 * t * n := by
  classical
  induction n with
  | zero =>
    rw [← Fintype.card_fin 0, extremalNumber_le_iff]
    intro G _ _
    have hbot : G = ⊥ := by ext v; exact Fin.elim0 v
    simp [hbot]
  | succ n ih =>
    rw [← Fintype.card_fin (n + 1), extremalNumber_le_iff]
    intro G _ hG
    have hsmall : ∃ v, G.degree v < 2 * t := by
      by_contra h
      push Not at h
      exact hG ⟨(seed_power_copy_of_degree G t 0 h).choose⟩
    obtain ⟨v, hv⟩ := hsmall
    have hdelete := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hG v
    rw [card_edgeFinset_deleteIncidenceSet] at hdelete
    simp only [Fintype.card_fin, Nat.add_sub_cancel] at hdelete
    have hdeg := G.degree_le_card_edgeFinset v
    have := hdelete.trans ih
    simp only [Fintype.card_fin]
    nlinarith [Nat.sub_add_cancel hdeg]

/-- Every fixed power of the endpoint-rooted seed has linear extremal number. -/
theorem seed_power_upper (t : ℕ) : Upper (seed.power t) 1 := by
  apply Asymptotics.IsBigO.of_bound (2 * t : ℕ)
  apply Filter.Eventually.of_forall
  intro n
  simp only [Real.norm_natCast, Real.rpow_one]
  exact_mod_cast extremalNumber_seed_power_le t n

/-- No positive seed power has an isolated vertex. -/
theorem seed_power_no_isolated {t : ℕ} (ht : 0 < t) :
    ∀ v, ∃ w, (seed.power t).Adj v w := by
  intro v
  rcases v with r | ⟨i, u⟩
  · exact ⟨.inr (⟨0, ht⟩, 0), (seed_adj_root_nonroot r 0).mpr rfl, trivial⟩
  · fin_cases u
    · exact ⟨.inl 0, ((seed_adj_root_nonroot 0 0).mpr rfl).symm, trivial⟩
    · exact ⟨.inr (i, 0),
        (seed_adj_nonroot_nonroot 1 0).mpr (Or.inr ⟨rfl, by decide⟩), rfl⟩

/-- The zero power consists of its single root and no edges. -/
@[simp] theorem seed_power_zero : seed.power 0 = ⊥ := by
  ext x y
  constructor
  · intro h
    obtain ⟨i, _⟩ := seed.power_adj_exists_lift h
    exact Fin.elim0 i
  · exact False.elim

/-- In particular, the zero power has extremal number identically zero. -/
@[simp] theorem extremalNumber_seed_power_zero (n : ℕ) :
    extremalNumber n (seed.power 0) = 0 := by
  have h := extremalNumber_seed_power_le 0 n
  simpa using h

end RootedGraph
end Erdos571Proof
