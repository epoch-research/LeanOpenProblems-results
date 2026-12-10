import Submission.HTRecCleanupCore713
import Submission.HeavyPatchBase713

/-! # From sparse native roots to conservative strict-max cleanup

`Sparse` is an explicit input; this file does not assume it as an axiom or
prove the recurrence. The only codegree-tail estimate used to specialize it
is the ordered high-pair bound for the actual `HeavyTag713.BookFree`.

* `bad_sparse_book_of` is the directed root-test estimate for any page count.
* `trim_loss_sqrt_of_sparse` retains the precise finite strict-max error.
* `exists_trim_of_sparse` is the fixed-`Γ` high-level interface at `H s`.
-/
namespace HTRecCleanup713
open Finset Filter SimpleGraph HeavyTag713
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The patch-construction weight and the strict-max counting weight are identical. -/
theorem badW_eq_failedWeight (G Γ : SimpleGraph V) : HT713.badW G Γ = failedWeight G Γ := rfl

theorem hood_eq (G : SimpleGraph V) (x : V) : HTTrain713.hood G x = G.neighborFinset x := by
  ext y; simp [HTTrain713.hood]

theorem cd_eq_cn (G : SimpleGraph V) (x z : V) : HTTrain713.cd G x z = cn G x z := by
  simp only [HTTrain713.cd, hood_eq, cn]

/-- Only pairs above the *actual book cutoff* are needed by `Sparse`. -/
theorem tail_le_book (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M) :
    HTTrain713.tail G (2*M+5) ≤ 2*M*G.edgeFinset.card := by
  simpa only [HTTrain713.tail, HTTrain713.relset, cd_eq_cn] using high_pair_weight_le G M hf

/-- No hidden edge-count assumption: the handshaking bound following from
`Δ≤K√n` supplies the recurrence coefficient `M*K`. -/
theorem input_of_book {k K M C n : ℕ} {G Γ : SimpleGraph (Fin n)}
    (hH : (graph k).Free G) (hf : BookFree G M)
    (hD : ∀ x, (G.degree x : ℝ) ≤ (K:ℝ)*Real.sqrt n) (hΓ : ∀ x, Γ.degree x ≤ C) :
    HTRec713.Input k K (M*K) (2*M+5) C n G Γ := by
  refine ⟨hH, ?_, ?_, hΓ⟩
  · simpa only [hood_eq, card_neighborFinset_eq_degree] using hD
  · have he : 2*(G.edgeFinset.card : ℝ) ≤ (n:ℝ)*((K:ℝ)*Real.sqrt n) := by
      simpa only [Fintype.card_fin] using edges_le_of_degree_bound G _ hD
    calc
      (HTTrain713.tail G (2*M+5) : ℝ) ≤ 2*(M:ℝ)*G.edgeFinset.card := by
        exact_mod_cast tail_le_book G M hf
      _ = (M:ℝ)*(2*G.edgeFinset.card) := by ring
      _ ≤ (M:ℝ)*((n:ℝ)*((K:ℝ)*Real.sqrt n)) := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg M)
      _ = _ := by push_cast; ring

/-- Directed root-test sparsity in the original strict-max API, for any
bounded patch graph. No `failedWeight` hypothesis is required at this stage.
Rounding the real degree coefficient up is done before `n` or the graph. -/
theorem bad_sparse_book_of {k M C : ℕ} {K ζ : ℝ}
    (hsparse : HTRec713.Sparse k ⌈K⌉₊ (M*⌈K⌉₊) (2*M+5) C ζ) :
    ∀ᶠ n : ℕ in atTop, ∀ G Γ : SimpleGraph (Fin n), (graph k).Free G → BookFree G M →
      (∀ x, (G.degree x : ℝ) ≤ K*Real.sqrt n) → (∀ x, Γ.degree x ≤ C) →
      ((HT713.removedArcs (RootTest k G Γ)).card : ℝ) ≤ ζ*n*Real.sqrt n := by
  filter_upwards [hsparse] with n hn
  intro G Γ hH hf hD hΓ
  rw [← bad_arcs_eq]
  exact hn G Γ (input_of_book hH hf (fun x => (hD x).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Real.sqrt_nonneg _))) hΓ)

/-- Keep the actual, normalized `HT713.removed_card_le_sqrt` bound if the
failed wedge mass is not to be rounded up, or not assumed small at all. -/
theorem trim_loss_sqrt_of_sparse {s M C : ℕ} {K ζ : ℝ}
    (hsparse : HTRec713.Sparse (Pages s) ⌈K⌉₊ (M*⌈K⌉₊) (2*M+5) C ζ) :
    ∀ᶠ n : ℕ in atTop, ∀ G Γ : SimpleGraph (Fin n), (H s).Free G → BookFree G M →
      (∀ x, (G.degree x : ℝ) ≤ K*Real.sqrt n) → (∀ x, Γ.degree x ≤ C) →
      ((G.edgeFinset \ (trim s G Γ).edgeFinset).card : ℝ) ≤ ζ*n*Real.sqrt n +
        Real.sqrt (8+(2*(G.edgeFinset.card : ℝ)+failedWeight G Γ)/(n:ℝ)^2) * (n:ℝ)^(3/2:ℝ) := by
  filter_upwards [bad_sparse_book_of hsparse] with n hn
  intro G Γ hH hf hD hΓ
  have hl := trim_loss_le_sqrt s G Γ
  rw [Fintype.card_fin, badW_eq_failedWeight] at hl
  convert! hl.trans (add_le_add_left (hn G Γ hH hf hD hΓ) _) using 7

/-- Concrete `H s` specialization. All tests are run on `G` with the given
`Γ`; capacities on the resulting `J` use precisely that same `Γ`. -/
theorem exists_trim_book_of {s M C : ℕ} {K ζ : ℝ}
    (hsparse : HTRec713.Sparse (Pages s) ⌈K⌉₊ (M*⌈K⌉₊) (2*M+5) C ζ) :
    ∀ᶠ n : ℕ in atTop, ∀ G Γ : SimpleGraph (Fin n), (H s).Free G → BookFree G M →
      (∀ x, (G.degree x : ℝ) ≤ K*Real.sqrt n) → (∀ x, Γ.degree x ≤ C) →
      (failedWeight G Γ : ℝ) ≤ (n:ℝ)^2 → ∃ J ≤ G,
        (∀ ⦃x y⦄, J.Adj x y → HT713.p J Γ x y + HT713.p J Γ y x ≤ 2*s) ∧
        ((G.edgeFinset \ J.edgeFinset).card : ℝ) ≤ (4+ζ)*n*Real.sqrt n := by
  filter_upwards [bad_sparse_book_of hsparse] with n hn
  intro G Γ hH hf hD hΓ hW
  refine ⟨trim s G Γ, trim_le s G Γ, fun _ _ => trim_cap s G Γ, ?_⟩
  have hW' : (HT713.badW G Γ : ℝ) ≤ (Fintype.card (Fin n) : ℝ)^2 := by
    simpa only [Fintype.card_fin, badW_eq_failedWeight] using hW
  have hl := trim_loss_le_four s G Γ hW'
  rw [Fintype.card_fin] at hl
  calc
    _ ≤ _ := by convert! hl using 7
    _ ≤ ζ*n*Real.sqrt n + 4*n*Real.sqrt n := add_le_add_left (hn G Γ hH hf hD hΓ) _
    _ = _ := by ring

/-- One call for the eventual recurrence theorem; `hsparse` is a parameter,
not an axiom of this development. Neither `s>0` nor `K≥0` is required. -/
theorem exists_trim_of_sparse
    (hsparse : ∀ (k K M L C : ℕ) (ζ : ℝ), 0 < ζ → HTRec713.Sparse k K M L C ζ)
    (s M : ℕ) (K : ℝ) (C : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ n : ℕ in atTop, ∀ G Γ : SimpleGraph (Fin n), (H s).Free G → BookFree G M →
      (∀ x, (G.degree x : ℝ) ≤ K*Real.sqrt n) → (∀ x, Γ.degree x ≤ C) →
      (failedWeight G Γ : ℝ) ≤ (n:ℝ)^2 → ∃ J ≤ G,
        (∀ ⦃x y⦄, J.Adj x y → HT713.p J Γ x y + HT713.p J Γ y x ≤ 2*s) ∧
        ((G.edgeFinset \ J.edgeFinset).card : ℝ) ≤ (4+ζ)*n*Real.sqrt n :=
  exists_trim_book_of (hsparse (Pages s) ⌈K⌉₊ (M*⌈K⌉₊) (2*M+5) C ζ hζ)

/-- Additive edge-count form for chaining with earlier and later trims. -/
theorem edge_count_le_of_loss [DecidableEq V] {G J : SimpleGraph V} (hJG : J ≤ G) {t : ℝ}
    (hl : ((G.edgeFinset \ J.edgeFinset).card : ℝ) ≤ t) :
    (G.edgeFinset.card : ℝ) ≤ J.edgeFinset.card + t := by
  have hsub := edgeFinset_mono hJG
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)] at hl
  linarith

end HTRecCleanup713
