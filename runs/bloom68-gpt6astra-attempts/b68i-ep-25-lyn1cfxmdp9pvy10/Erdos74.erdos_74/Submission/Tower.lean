import Submission.Basic
import Submission.Labels

/-!
# From short odd-walk covers to three colors

A finite graph has a uniform length bound beyond which excluding odd closed
walks forces bipartiteness.  Descending through doubly exponential length
scales, we restore small edge covers and retain sufficiently accurate rational
labels.  Rounding these labels gives a proper three-coloring.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u} {G H : SimpleGraph V} {L M : ℕ}

/-- A shorter length cutoff is a weaker requirement. -/
theorem ShortOddFree.mono_length (h : ShortOddFree G M) (hLM : L ≤ M) :
    ShortOddFree G L := by
  intro v w hw
  exact h v w (hw.trans hLM)

/-- Deleting edges cannot introduce a short odd closed walk. -/
theorem ShortOddFree.antitone (h : ShortOddFree G L) (hHG : H ≤ G) :
    ShortOddFree H L := by
  intro v w hw
  have he := h v (w.mapLe hHG) (by simpa only [Walk.length_mapLe] using hw)
  simpa only [Walk.length_mapLe] using he

/-- Error at most one third can be rounded to a proper three-coloring. -/
theorem colorable_of_approxColor {ε : ℚ} (h : ApproxColor G ε) (hε : ε ≤ 1 / 3) :
    G.Colorable 3 := by
  obtain ⟨p, hp⟩ := h
  let a : V → ℤ := fun v ↦ ⌊(3 : ℚ) * p v / 2⌋
  let c : V → Fin 3 := fun v ↦ ⟨(a v % 3).toNat, by omega⟩
  refine ⟨Coloring.mk c ?_⟩
  intro u v huv heq
  obtain ⟨z, hz⟩ := hp u v huv
  have hz' := abs_le.mp (hz.trans hε)
  have hfu := Int.floor_le ((3 : ℚ) * p u / 2)
  have hgu := Int.lt_floor_add_one ((3 : ℚ) * p u / 2)
  have hfv := Int.floor_le ((3 : ℚ) * p v / 2)
  have hgv := Int.lt_floor_add_one ((3 : ℚ) * p v / 2)
  have hlo : (3 : ℚ) * z < (a v : ℚ) - (a u : ℚ) := by
    dsimp only [a]
    linarith [hz'.1]
  have hhi : (a v : ℚ) - (a u : ℚ) < 3 * z + 3 := by
    dsimp only [a]
    linarith [hz'.2]
  have hlo' : 3 * z < a v - a u := by exact_mod_cast hlo
  have hhi' : a v - a u < 3 * z + 3 := by exact_mod_cast hhi
  have hc : (a u % 3).toNat = (a v % 3).toNat := congrArg Fin.val heq
  omega

/-- On a fixed finite vertex type, one cutoff works for every graph. -/
theorem exists_uniform_shortOddFree_bound [Finite V] :
    ∃ B : ℕ, ∀ H : SimpleGraph V, ShortOddFree H B → H.IsBipartite := by
  classical
  let := Fintype.ofFinite (SimpleGraph V)
  have hbound (H : SimpleGraph V) : ∃ b : ℕ, H.IsBipartite ∨ ¬ ShortOddFree H b := by
    by_cases hH : H.IsBipartite
    · exact ⟨0, Or.inl hH⟩
    · have hnot : ¬ ∀ v (w : H.Walk v v), Even w.length :=
        fun h ↦ hH (two_colorable_iff_forall_loop_even.mpr h)
      push Not at hnot
      obtain ⟨v, w, hw⟩ := hnot
      exact ⟨w.length, Or.inr (fun hs ↦ hw (hs v w le_rfl))⟩
  choose b hb using hbound
  refine ⟨Finset.univ.sup b, fun H hH ↦ ?_⟩
  rcases hb H with h | h
  · exact h
  · exact (h (hH.mono_length (Finset.le_sup (Finset.mem_univ H)))).elim

/-- Restoring a finite set of edges gives the iterated affine error bound. -/
theorem approx_restore_finset (L : ℕ) (hL : 0 < L) (hshort : ShortOddFree G L)
    {ε : ℚ} (hε : 0 ≤ ε) (E : Finset (Sym2 V))
    (h : ApproxColor (G.deleteEdges (E : Set (Sym2 V))) ε) :
    ApproxColor G ((2 : ℚ) ^ E.card * ε + ((2 : ℚ) ^ E.card - 1) / (L : ℚ)) := by
  classical
  induction E using Finset.induction_on generalizing G with
  | empty => simpa only [Finset.coe_empty, deleteEdges_empty, Finset.card_empty,
      pow_zero, one_mul, sub_self, zero_div, add_zero] using h
  | @insert e E he ih =>
    have hdel : ApproxColor ((G.deleteEdges {e}).deleteEdges (E : Set (Sym2 V))) ε := by
      simpa only [deleteEdges_deleteEdges, Finset.coe_insert, Set.singleton_union] using h
    have hrest := ih (hshort.antitone (G.deleteEdges_le {e})) hdel
    have herr : 0 ≤ (2 : ℚ) ^ E.card * ε + ((2 : ℚ) ^ E.card - 1) / (L : ℚ) := by
      apply add_nonneg (mul_nonneg (by positivity) hε)
      exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (Nat.cast_nonneg L)
    have hfinal := approx_restore_one L hL hshort herr e hrest
    convert hfinal using 1
    rw [Finset.card_insert_of_notMem he, pow_succ]
    ring

/-- The choice of tower scales absorbs every cover of at most `2 * k` edges. -/
theorem tower_step_error (k r : ℕ) (hk : 0 < k) (hr : r ≤ 2 * k) :
    (2 : ℚ) ^ r * (1 / (2 : ℚ) ^ (6 * k)) +
        ((2 : ℚ) ^ r - 1) / (2 : ℚ) ^ (8 * k) ≤
      1 / (2 : ℚ) ^ (3 * k) := by
  have hpow : (2 : ℚ) ^ r ≤ (2 : ℚ) ^ (2 * k) :=
    pow_le_pow_right₀ (by norm_num) hr
  have hhalf (m : ℕ) (hm : 3 * k + 1 ≤ m) :
      1 / (2 : ℚ) ^ m ≤ (1 / 2 : ℚ) / (2 : ℚ) ^ (3 * k) := by
    calc
      1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ (3 * k + 1) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
      _ = (1 / 2 : ℚ) / (2 : ℚ) ^ (3 * k) := by rw [pow_succ]; ring
  have hfirst : (2 : ℚ) ^ r * (1 / (2 : ℚ) ^ (6 * k)) ≤
      (1 / 2 : ℚ) / (2 : ℚ) ^ (3 * k) := by
    calc
      _ ≤ (2 : ℚ) ^ (2 * k) / (2 : ℚ) ^ (6 * k) := by
        simpa only [mul_one_div] using
          mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ 1 / (2 : ℚ) ^ (6 * k))
      _ = 1 / (2 : ℚ) ^ (4 * k) := by
        rw [show 6 * k = 2 * k + 4 * k by omega, pow_add]
        field_simp
      _ ≤ (1 / 2 : ℚ) / (2 : ℚ) ^ (3 * k) := hhalf _ (by omega)
  have hsecond : ((2 : ℚ) ^ r - 1) / (2 : ℚ) ^ (8 * k) ≤
      (1 / 2 : ℚ) / (2 : ℚ) ^ (3 * k) := by
    calc
      _ ≤ (2 : ℚ) ^ (2 * k) / (2 : ℚ) ^ (8 * k) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / (2 : ℚ) ^ (6 * k) := by
        rw [show 8 * k = 2 * k + 6 * k by omega, pow_add]
        field_simp
      _ ≤ (1 / 2 : ℚ) / (2 : ℚ) ^ (3 * k) := hhalf _ (by omega)
  calc
    _ ≤ (1 / 2 : ℚ) / (2 : ℚ) ^ (3 * k) + (1 / 2 : ℚ) / (2 : ℚ) ^ (3 * k) :=
      add_le_add hfirst hsecond
    _ = 1 / (2 : ℚ) ^ (3 * k) := by ring

/-- Descending through the length scales produces an error of at most `1 / 8`. -/
theorem approxColor_of_short_covers [Finite V] (G : SimpleGraph V)
    (covers : ∀ k : ℕ, 0 < k → ∃ E : Finset (Sym2 V), E.card < k ∧
      ShortOddFree (G.deleteEdges (E : Set (Sym2 V))) (2 ^ (8 * k))) :
    ApproxColor G (1 / 8) := by
  classical
  obtain ⟨B, hB⟩ := exists_uniform_shortOddFree_bound (V := V)
  have hscale : B ≤ 2 ^ (8 * 2 ^ B) := by
    have h₁ : B < 2 ^ B := Nat.lt_two_pow_self
    have h₂ : 8 * 2 ^ B < 2 ^ (8 * 2 ^ B) := Nat.lt_two_pow_self
    omega
  let P : ℕ → Prop := fun i ↦ ∀ H : SimpleGraph V, H ≤ G →
    ShortOddFree H (2 ^ (8 * 2 ^ i)) → ApproxColor H (1 / (2 : ℚ) ^ (3 * 2 ^ i))
  have hbase : P B := by
    intro H _ hH
    exact (approxColor_of_isBipartite (hB H (hH.mono_length hscale))).mono (by positivity)
  have hstep (i : ℕ) (ih : P (i + 1)) : P i := by
    intro H hHG hH
    have hnext : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; omega
    obtain ⟨E, hcard, hcover⟩ := covers (2 ^ (i + 1)) (by positivity)
    have hdel : ShortOddFree (H.deleteEdges (E : Set (Sym2 V)))
        (2 ^ (8 * 2 ^ (i + 1))) := hcover.antitone (deleteEdges_mono hHG)
    have happrox := ih (H.deleteEdges (E : Set (Sym2 V)))
      ((H.deleteEdges_le _).trans hHG) hdel
    have hrest := approx_restore_finset (2 ^ (8 * 2 ^ i)) (by positivity) hH
      (by positivity : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ (3 * 2 ^ (i + 1))) E happrox
    apply hrest.mono
    have hnum := tower_step_error (2 ^ i) E.card (by positivity)
      (by rw [hnext] at hcard; omega)
    simpa only [Nat.cast_pow, Nat.cast_ofNat, hnext,
      show 3 * (2 * 2 ^ i) = 6 * 2 ^ i by omega] using hnum
  have hzero : P 0 := Nat.decreasingInduction (motive := fun i _ ↦ P i)
    (fun i _ ↦ hstep i) hbase (Nat.zero_le B)
  obtain ⟨E, hcard, hcover⟩ := covers 1 (by decide)
  have hE : E = ∅ := Finset.card_eq_zero.mp (by omega)
  have hshort : ShortOddFree G (2 ^ (8 * 2 ^ 0)) := by
    simpa only [hE, Finset.coe_empty, deleteEdges_empty, pow_zero, mul_one] using hcover
  convert hzero G le_rfl hshort using 1
  norm_num

/-- Finite graphs admitting all the stated short-odd-walk covers are three-colorable. -/
theorem colorable_of_short_covers [Finite V] (G : SimpleGraph V)
    (covers : ∀ k : ℕ, 0 < k → ∃ E : Finset (Sym2 V), E.card < k ∧
      ShortOddFree (G.deleteEdges (E : Set (Sym2 V))) (2 ^ (8 * k))) :
    G.Colorable 3 :=
  colorable_of_approxColor (approxColor_of_short_covers G covers) (by norm_num)

end Erdos74Proof
