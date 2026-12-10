import Submission.EG.Interface
import Submission.EG.Pocket

/-! # From local isolation to linear packing

The budget has two parts: a fixed allowance for each remaining vertex, and the
sum of the prefix weights of the remaining degrees. Pocket deletions are paid
for by vertices, while a heavy cycle is paid for by the decrease in weight.
-/

namespace EG.Global

private noncomputable def prefixWeight (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range d, wt (j + 1)

private theorem prefix_nonneg (d : ℕ) : 0 ≤ prefixWeight d :=
  Finset.sum_nonneg fun _ _ => wt_nonneg _

private theorem prefix_mono : Monotone prefixWeight := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => wt_nonneg _

private theorem prefix_drop {m n : ℕ} (h : m < n) : prefixWeight m + wt n ≤ prefixWeight n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [show prefixWeight (n + 1) = prefixWeight n + wt (n + 1) from Finset.sum_range_succ ..]
    exact add_le_add_left (prefix_mono (Nat.le_of_lt_succ h)) _

private noncomputable def potential (W : Finset ℕ) (E : Edges) : ℝ :=
  ∑ x ∈ W, prefixWeight (nbr W E x).card

private theorem potential_nonneg (W : Finset ℕ) (E : Edges) : 0 ≤ potential W E :=
  Finset.sum_nonneg fun _ _ => prefix_nonneg _

private theorem nbr_subset {U W : Finset ℕ} {F E : Edges} (hU : U ⊆ W) (hF : F ⊆ E) (x : ℕ) :
    nbr U F x ⊆ nbr W E x := by
  intro y hy
  obtain ⟨hyU, he⟩ := Finset.mem_filter.mp hy
  exact Finset.mem_filter.mpr ⟨hU hyU, hF he⟩

private theorem potential_mono {U W : Finset ℕ} {F E : Edges} (hU : U ⊆ W) (hF : F ⊆ E) :
    potential U F ≤ potential W E := calc
  _ ≤ ∑ x ∈ U, prefixWeight (nbr W E x).card := Finset.sum_le_sum fun x _ =>
    prefix_mono (Finset.card_le_card (nbr_subset hU hF x))
  _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hU fun _ _ _ => prefix_nonneg _

/-- The p-series bounds all degree prefixes by the same constant. -/
private theorem potential_linear :
    ∃ B : ℕ, ∀ W E, potential W E ≤ (B : ℝ) * W.card := by
  have hs : Summable wt := Real.summable_nat_rpow.mpr (by norm_num : -(1 + (1 : ℝ) / 20000) < -1)
  have hs' := (summable_nat_add_iff 1).mpr hs
  obtain ⟨B, hB⟩ := exists_nat_ge (∑' n : ℕ, wt (n + 1))
  refine ⟨B, fun W E => ?_⟩
  calc
    potential W E ≤ ∑ _x ∈ W, (B : ℝ) := Finset.sum_le_sum fun x _ =>
      (hs'.sum_le_tsum (Finset.range (nbr W E x).card) fun _ _ => wt_nonneg _).trans hB
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- In a word with a closing letter appended, every occurrence in the original
word has a successor and hence an incident edge. -/
private theorem next_edge {p : List ℕ} (z : ℕ) {x : ℕ} (hx : x ∈ p) :
    ∃ y ∈ p ++ [z], edge x y ∈ edgesOf (p ++ [z]) := by
  induction p with
  | nil => simp at hx
  | cons a p ih =>
    cases p with
    | nil =>
      have hxa : x = a := List.mem_singleton.mp hx
      exact ⟨z, by simp, by simp [hxa, edgesOf]⟩
    | cons b p =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, by simp, Finset.mem_insert_self ..⟩
      · obtain ⟨y, hy, he⟩ := ih hx
        exact ⟨y, List.mem_cons_of_mem _ hy, Finset.mem_insert_of_mem he⟩

/-- Deleting all the cycle edges loses at least the last prefix term at every
cycle vertex. No exact formula for the degree change is needed. -/
private theorem cycle_drop {W : Finset ℕ} {E : Edges} {a : ℕ} {l : List ℕ}
    (hF : edgesOf ((a :: l) ++ [a]) ⊆ E) (hS : (a :: l).toFinset ⊆ W)
    (heavy : 1 ≤ ∑ x ∈ (a :: l).toFinset, wt (nbr W E x).card) :
    1 ≤ potential W E - potential W (E \ edgesOf ((a :: l) ++ [a])) := by
  let F := edgesOf ((a :: l) ++ [a])
  let δ (x : ℕ) := prefixWeight (nbr W E x).card - prefixWeight (nbr W (E \ F) x).card
  have hsub (x : ℕ) : nbr W (E \ F) x ⊆ nbr W E x :=
    nbr_subset (Finset.Subset.refl W) Finset.sdiff_subset x
  have hpoint (x : ℕ) (hx : x ∈ (a :: l).toFinset) : wt (nbr W E x).card ≤ δ x := by
    obtain ⟨y, hy, he⟩ := next_edge a (List.mem_toFinset.mp hx)
    have hyW : y ∈ W := by
      apply hS
      apply List.mem_toFinset.mpr
      rcases List.mem_append.mp hy with hy | hy
      · exact hy
      · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp hy))
    have hlt : (nbr W (E \ F) x).card < (nbr W E x).card := by
      apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hsub x)).mpr ?_)
      exact ⟨y, Finset.mem_filter.mpr ⟨hyW, hF he⟩,
        fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).2).2 he⟩
    exact le_sub_iff_add_le'.mpr (prefix_drop hlt)
  calc
    (1 : ℝ) ≤ ∑ x ∈ (a :: l).toFinset, wt (nbr W E x).card := heavy
    _ ≤ ∑ x ∈ (a :: l).toFinset, δ x := Finset.sum_le_sum hpoint
    _ ≤ ∑ x ∈ W, δ x := Finset.sum_le_sum_of_subset_of_nonneg hS fun x _ _ =>
      sub_nonneg.mpr (prefix_mono (Finset.card_le_card (hsub x)))
    _ = _ := Finset.sum_sub_distrib ..

private noncomputable def budget (C : ℕ) (W : Finset ℕ) (E : Edges) : ℝ :=
  (C : ℝ) * W.card + potential W E

/-- A paid deletion: remove `F`, then pack the strictly smaller remainder on `U`. -/
private def Reduction (C : ℕ) (W : Finset ℕ) (E : Edges) : Prop :=
  ∃ (U : Finset ℕ) (F : Edges) (k : ℕ), F ⊆ E ∧ Packed F k ∧ On U (E \ F) ∧
    U.card + (E \ F).card < W.card + E.card ∧ (k : ℝ) + budget C U (E \ F) ≤ budget C W E

/-- If `F` covers all edges touching `D`, the remainder lives on `W \ D`.
The lost vertex allowance pays for the packing of `F`. -/
private theorem delete_vertices {C : ℕ} {W D : Finset ℕ} {E F : Edges}
    (hO : On W E) (hD : D ⊆ W) (hne : D.Nonempty) (hF : F ⊆ E) (hc : hits D E ⊆ F)
    (hp : Packed F (C * D.card)) : Reduction C W E := by
  refine ⟨W \ D, F, C * D.card, hF, hp, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨heE, heF⟩ := Finset.mem_sdiff.mp he
    obtain ⟨h₁, h₂, hlt⟩ := hO e heE
    have hn : ¬(e.1 ∈ D ∨ e.2 ∈ D) := fun h => heF (hc (Finset.mem_filter.mpr ⟨heE, h⟩))
    exact ⟨Finset.mem_sdiff.mpr ⟨h₁, fun h => hn (.inl h)⟩,
      Finset.mem_sdiff.mpr ⟨h₂, fun h => hn (.inr h)⟩, hlt⟩
  · have hsplit := Finset.card_sdiff_add_card_eq_card hD
    have hpos := Finset.card_pos.mpr hne
    have hle := Finset.card_le_card (Finset.sdiff_subset (s := E) (t := F))
    omega
  · have hsplit : ((W \ D).card : ℝ) + D.card = W.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hD
    have hmono : potential (W \ D) (E \ F) ≤ potential W E :=
      potential_mono Finset.sdiff_subset Finset.sdiff_subset
    rw [budget, budget, Nat.cast_mul, ← hsplit, mul_add]
    linarith only [hmono]

/-- Small pockets cost at most `N * N` single edges. In a thick pocket the
local packing can be used unchanged: trapping upgrades its induced-edge
coverage to coverage in the ambient graph. -/
private theorem pocket_reductions (N : ℕ) (hlocal : LocalIsolation) :
    ∃ C : ℕ, ∀ {W T X : Finset ℕ} {E : Edges}, On W E → T ⊆ W → X ⊆ T → X.Nonempty →
      T.card ≤ 8 * X.card → hits X E ⊆ inside T E →
      (T.card ≤ N ∨ Thick T X (inside T E)) → Reduction C W E := by
  obtain ⟨c, hc⟩ := hlocal
  let C := max c (N * N)
  refine ⟨C, ?_⟩
  intro W T X E hO hTW hXT hX hsize htrap hcase
  have hI : inside T E ⊆ E := Finset.filter_subset ..
  have hOI : On T (inside T E) := by
    intro e he
    obtain ⟨heE, h₁, h₂⟩ := Finset.mem_filter.mp he
    exact ⟨h₁, h₂, (hO e heE).2.2⟩
  rcases hcase with hs | hthick
  · apply delete_vertices hO (hXT.trans hTW) hX hI htrap
    apply (packed_singles hOI).mono
    calc
      (inside T E).card ≤ T.card * T.card := by
        rw [← Finset.card_product]
        exact Finset.card_le_card fun e he => Finset.mem_product.mpr (Finset.mem_filter.mp he).2
      _ ≤ N * N := Nat.mul_le_mul hs hs
      _ ≤ C := le_max_right ..
      _ ≤ C * X.card := Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr hX)
  · obtain ⟨D, F, hDX, hne, hFI, hcov, hp⟩ := hc hOI hXT hX hsize hthick
    apply delete_vertices hO (hDX.trans (hXT.trans hTW)) hne (hFI.trans hI) ?_
      (hp.mono (Nat.mul_le_mul_right _ (le_max_left ..)))
    intro e he
    obtain ⟨heE, heD⟩ := Finset.mem_filter.mp he
    have heX : e ∈ hits X E :=
      Finset.mem_filter.mpr ⟨heE, heD.imp (fun h => hDX h) (fun h => hDX h)⟩
    exact hcov (Finset.mem_filter.mpr ⟨htrap heX, heD⟩)

private theorem reductions (hlocal : LocalIsolation) :
    ∃ C : ℕ, ∀ {W : Finset ℕ} {E : Edges}, On W E → E.Nonempty → Reduction C W E := by
  obtain ⟨N, hpick⟩ := endpoint_pocket
  obtain ⟨C, hpocket⟩ := pocket_reductions N hlocal
  refine ⟨C, ?_⟩
  intro W E hO hne
  rcases hpick hO hne with ⟨a, l, hnd, hlen, hF, hS, heavy⟩ | ⟨T, X, hT, hX, hn, hs, ht, hc⟩
  · let F := edgesOf ((a :: l) ++ [a])
    have hdrop : 1 ≤ potential W E - potential W (E \ F) := cycle_drop hF hS heavy
    refine ⟨W, F, 1, hF, .piece (.inr ⟨a, l, hnd, hlen, rfl⟩),
      fun e he => hO e (Finset.mem_sdiff.mp he).1, ?_, ?_⟩
    · apply Nat.add_lt_add_left
      apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩)
      intro heq
      rw [heq, sub_self] at hdrop
      norm_num at hdrop
    · simp only [Nat.cast_one, budget]
      linarith only [hdrop]
  · exact hpocket hO hT hX hn hs ht hc

/-- Join each paid deletion to a packing of its remainder. The integral measure
ensures termination, independently of the real budget. -/
private theorem pack_with_budget {C : ℕ}
    (step : ∀ {W : Finset ℕ} {E : Edges}, On W E → E.Nonempty → Reduction C W E)
    {W : Finset ℕ} {E : Edges} (hO : On W E) : ∃ k : ℕ, Packed E k ∧ (k : ℝ) ≤ budget C W E := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · refine ⟨0, .empty, ?_⟩
    rw [Nat.cast_zero, budget]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg W.card)) (potential_nonneg W ∅)
  · obtain ⟨U, F, i, hF, hi, hrem, hlt, hpay⟩ := step hO hE
    obtain ⟨j, hj, hjb⟩ := pack_with_budget step hrem
    refine ⟨i + j, ?_, ?_⟩
    · simpa only [Finset.union_sdiff_of_subset hF] using hi.join hj Finset.disjoint_sdiff
    · rw [Nat.cast_add]
      exact (add_le_add_right hjb _).trans hpay
termination_by W.card + E.card
decreasing_by exact hlt

end EG.Global

namespace EG

/-- Local isolation, together with the heavy-cycle/endpoint-pocket dichotomy,
gives a linear bound for the number of pieces in every finite graph. -/
theorem global_of_local : LocalIsolation → LinearPacking := by
  intro hlocal
  obtain ⟨C, hstep⟩ := Global.reductions hlocal
  obtain ⟨B, hB⟩ := Global.potential_linear
  refine ⟨C + B, ?_⟩
  intro W E hO
  obtain ⟨k, hp, hk⟩ := Global.pack_with_budget hstep hO
  apply hp.mono
  have h : (k : ℝ) ≤ (((C + B) * W.card : ℕ) : ℝ) := calc
    (k : ℝ) ≤ (C : ℝ) * W.card + Global.potential W E := hk
    _ ≤ (C : ℝ) * W.card + (B : ℝ) * W.card := add_le_add_right (hB W E) _
    _ = _ := by rw [Nat.cast_mul, Nat.cast_add, add_mul]
  exact_mod_cast h

end EG
