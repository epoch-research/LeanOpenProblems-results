import FormalConjecturesUtil

/-! # Finite arithmetic progressions and the two-color target for Erdős 138 -/

namespace Torus138

/-- A starting point and a positive difference, with the last term at most `N`. -/
def AP (N k : ℕ) :=
  { p : Fin (N + 1) × Fin (N + 1) //
    1 ≤ p.1.val ∧ 0 < p.2.val ∧ p.1.val + (k - 1) * p.2.val ≤ N }

namespace AP

instance (N k : ℕ) : DecidableEq (AP N k) := by unfold AP; infer_instance

noncomputable instance (N k : ℕ) : Fintype (AP N k) := by
  unfold AP
  exact @Subtype.fintype _ _ (fun _ => inferInstance) _

variable {N k : ℕ}

/-- The initial term. -/
def a (p : AP N k) : ℕ := p.val.1.val

/-- The common difference. -/
def d (p : AP N k) : ℕ := p.val.2.val

/-- Terms are indexed from zero. -/
def term (p : AP N k) (i : Fin k) : ℕ := p.a + i.val * p.d

theorem one_le_a (p : AP N k) : 1 ≤ p.a := p.property.1

theorem d_pos (p : AP N k) : 0 < p.d := p.property.2.1

theorem last_le (p : AP N k) : p.a + (k - 1) * p.d ≤ N := p.property.2.2

theorem one_le_term (p : AP N k) (i : Fin k) : 1 ≤ p.term i :=
  p.one_le_a.trans (Nat.le_add_right _ _)

theorem term_le (p : AP N k) (i : Fin k) : p.term i ≤ N := by
  have hi : i.val ≤ k - 1 := by have := i.isLt; omega
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right p.d hi) p.a).trans p.last_le

theorem term_mem_Icc (p : AP N k) (i : Fin k) : p.term i ∈ Finset.Icc 1 N :=
  Finset.mem_Icc.mpr ⟨p.one_le_term i, p.term_le i⟩

theorem card_le (N k : ℕ) : Fintype.card (AP N k) ≤ (N + 1) ^ 2 := by
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
    Fintype.card_le_of_injective (fun p : AP N k => p.val) Subtype.val_injective

end AP

/-- The cardinality condition in the set-based AP predicate rules out difference zero. -/
private theorem step_pos {s : Set ℕ} {a d k : ℕ} (hk : 2 ≤ k)
    (h : s.IsAPOfLengthWith k a d) : 0 < d := by
  by_contra! hd
  have hd0 : d = 0 := by omega
  have hsub : s ⊆ {a} := by
    rw [h.eq]
    rintro _ ⟨i, -, rfl⟩
    simp [hd0]
  have hle : (k : ℕ∞) ≤ 1 := calc
    _ = s.encard := h.card.symm
    _ ≤ ({a} : Set ℕ).encard := Set.encard_le_encard hsub
    _ = 1 := Set.encard_singleton a
  have : k ≤ 1 := by exact_mod_cast hle
  omega

/-- Read the start, difference and every colored term from the same set witness. -/
private theorem encode_witness {N k : ℕ} (hk : 2 ≤ k) {C : Finset.Icc 1 N → Fin 2}
    (h : ContainsMonoAPofLength C k) :
    ∃ (p : AP N k) (c : Fin 2), ∀ i : Fin k, C ⟨p.term i, p.term_mem_Icc i⟩ = c := by
  obtain ⟨c, ap, ⟨a, d, hap⟩, hmono⟩ := h
  have image_mem (n : ℕ) (hn : n < k) : a + n * d ∈ Subtype.val '' ap := by
    rw [hap.eq]
    exact ⟨n, ENat.natCast_lt_natCast.mpr hn, by simp⟩
  have bounds (n : ℕ) (hn : n < k) : a + n * d ∈ Finset.Icc 1 N := by
    obtain ⟨x, _, hx⟩ := image_mem n hn
    exact hx ▸ x.property
  have ha : a ∈ Finset.Icc 1 N := by simpa using bounds 0 (by omega)
  have hnext : a + d ∈ Finset.Icc 1 N := by simpa using bounds 1 (by omega)
  have hlast := (Finset.mem_Icc.mp (bounds (k - 1) (by omega))).2
  let p : AP N k :=
    ⟨(⟨a, Nat.lt_succ_of_le (Finset.mem_Icc.mp ha).2⟩,
      ⟨d, by have := (Finset.mem_Icc.mp hnext).2; omega⟩),
      (Finset.mem_Icc.mp ha).1, step_pos hk hap, hlast⟩
  refine ⟨p, c, fun i => ?_⟩
  obtain ⟨x, hx, heq⟩ := image_mem i.val i.isLt
  have hpoint : (⟨p.term i, p.term_mem_Icc i⟩ : Finset.Icc 1 N) = x := Subtype.ext heq.symm
  exact (congrArg C hpoint).trans (hmono x hx)

/-- A Boolean coloring avoiding all the indexed APs restricts to an avoiding coloring
for `ContainsMonoAPofLength` on `[1,N]`. -/
theorem exists_coloring_of_no_monoAP {N k : ℕ} (hk : 2 ≤ k) (f : ℕ → Bool)
    (hf : ∀ p : AP N k, ¬ ∃ b : Bool, ∀ i : Fin k, f (p.term i) = b) :
    ∃ C : Finset.Icc 1 N → Fin 2, ¬ ContainsMonoAPofLength C k := by
  let C (x : Finset.Icc 1 N) : Fin 2 := finTwoEquiv.symm (f x.val)
  refine ⟨C, fun h => ?_⟩
  obtain ⟨p, c, hmono⟩ := encode_witness hk h
  apply hf p
  refine ⟨finTwoEquiv c, fun i => ?_⟩
  simpa only [C, Equiv.apply_symm_apply] using congrArg finTwoEquiv (hmono i)

end Torus138
