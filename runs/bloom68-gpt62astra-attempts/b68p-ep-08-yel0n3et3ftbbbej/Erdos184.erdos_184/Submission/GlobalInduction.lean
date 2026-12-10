import Submission.Rotation
import Submission.GlobalPotential
import Submission.GlobalRetire

/-!
# Pósa degree-potential induction

Keep an integer packing cost but compare it with a real budget. Removing a
heavy cycle spends potential; retiring vertices spends the linear-in-order
part of the budget. The induction applies to all edge subsets of a fixed
ambient edge set, so the local oracle may use hereditary information about it.
-/

namespace EG.Global
open Finset
universe u
variable {V : Type*} [DecidableEq V]

private noncomputable def budget (B : ℕ) (W : Finset V) (E : ES V) : ℝ :=
  (B : ℝ)*W.card + potential W E

/-- A paid-for deletion: pack `P`, then recurse on the strictly smaller residual
instance. The two packing costs can be added with no rounding of the potential. -/
private def Step (B : ℕ) (W : Finset V) (E : ES V) : Prop :=
  ∃ (W' : Finset V) (P : ES V) (c : ℕ), P ⊆ E ∧ On W' (E \ P) ∧ Pack P c ∧
    W'.card + (E \ P).card < W.card + E.card ∧
    (c : ℝ) + budget B W' (E \ P) ≤ budget B W E

variable {B C N c : ℕ} {W T : Finset V} {E E₀ P A : ES V}

/-- Pay at most `B` pieces for each vertex retired, while the residual potential
only decreases. This includes the case of deleting an isolated vertex for free. -/
private theorem retire_step (h : On W E) (hT : T ⊆ W) (hpos : 0 < T.card) (hP : P ⊆ E)
    (hp : Pack P c) (hc : c ≤ B*T.card)
    (hiso : ∀ x ∈ T, ∀ w, s(x,w) ∈ E → s(x,w) ∈ P) : Step B W E := by
  have hcard := card_sdiff_add_card_eq_card hT
  refine ⟨W \ T, P, c, hP, on_after_retirement h hiso, hp, ?_, ?_⟩
  · have hle : (E \ P).card ≤ E.card := card_le_card sdiff_subset
    omega
  · have hnat : c + B*(W \ T).card ≤ B*W.card := calc
      _ ≤ B*T.card + B*(W \ T).card := Nat.add_le_add_right hc _
      _ = _ := by rw [← Nat.mul_add, Nat.add_comm T.card, hcard]
    have hreal : (c : ℝ) + (B : ℝ)*(W \ T).card ≤ (B : ℝ)*W.card := by exact_mod_cast hnat
    unfold budget
    rw [← add_assoc]
    exact add_le_add hreal (potential_mono sdiff_subset sdiff_subset)

/-- Pay one piece for a cycle using its covered vertices' potential. -/
private theorem cycle_step (h : On W E) (hA : A ⊆ E) (hcy : Cyc A)
    (hheavy : 1 ≤ ∑ x ∈ A.biUnion Sym2.toFinset, weight (nb W E x).card) : Step B W E := by
  have hAW : A.biUnion Sym2.toFinset ⊆ W := by
    intro x hx
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
    exact (h e (hA he)).2 hxe
  have hpaid : 1 + potential W (E \ A) ≤ potential W E :=
    (add_le_add hheavy le_rfl).trans (potential_drop h hA hAW Subset.rfl)
  have hpos : 0 < A.card := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · norm_num at hheavy
    · exact card_pos.mpr hne
  refine ⟨W, A, 1, hA, h.subset sdiff_subset, pack_one (Or.inl hcy), ?_, ?_⟩
  · have := card_sdiff_add_card_eq_card hA
    omega
  · simp only [budget, Nat.cast_one]
    linarith only [hpaid]

/-- Low-degree stars handle all orders below the fixed cutoffs. Otherwise a
rotation endpoint has degree greater than `B`, so its captured neighborhood is
large enough for both the weight estimate and the local oracle. -/
private theorem find_step [Fintype V] (h2 : 2 ≤ B) (hN : N ≤ B) (hC : 10*C ≤ B)
    (hscale : ∀ s ≥ B, ∀ d : ℕ, 0 < d → (d : ℝ) ≤ (s : ℝ)^(9999/10000 : ℝ) →
      12 ≤ (s : ℝ) * weight d)
    (hr : RetiresAbove C N E₀) (hE : E ⊆ E₀) (h : On W E) (hne : W.Nonempty) : Step B W E := by
  classical
  by_cases hsmall : ∃ x ∈ W, (nb W E x).card ≤ B
  · obtain ⟨x,hx,hsmall⟩ := hsmall
    obtain ⟨P,hP,hp,hiso⟩ := pack_star h x
    apply retire_step (T := {x}) h (singleton_subset_iff.mpr hx) (by simp) hP hp (by simpa using hsmall)
    intro y hy
    obtain rfl := mem_singleton.mp hy
    exact hiso
  have hdeg (x : V) (hx : x ∈ W) : B < (nb W E x).card :=
    lt_of_not_ge (fun hle => hsmall ⟨x,hx,hle⟩)
  by_cases hheavy : ∃ A ⊆ E, Cyc A ∧ 1 ≤ ∑ x ∈ A.biUnion Sym2.toFinset, weight (nb W E x).card
  · obtain ⟨A,hA,hcy,hw⟩ := hheavy
    exact cycle_step h hA hcy hw
  obtain ⟨S,hSW,hSn,U,hUW,hSU,hnb,hfrac,A,hA,hcy,hcover⟩ :=
    rotation W E h hne (fun x hx => by have := hdeg x hx; omega)
  have hlight : ∑ x ∈ S, weight (nb W E x).card < 1 := lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg (hSU.trans hcover) (fun _ _ _ => weight_nonneg _))
    (lt_of_not_ge (fun hw => hheavy ⟨A,hA,hcy,hw⟩))
  obtain ⟨x,hx⟩ := hSn
  have hbig : B < U.card := (hdeg x (hSW hx)).trans_le (card_le_card (hnb x hx))
  obtain ⟨X,hXS,hXfrac,hXd⟩ := high_degree_set U.card S (fun v => (nb W E v).card) hfrac
    (fun v hv => (Nat.zero_le B).trans_lt (hdeg v (hSW hv))) hlight (hscale _ hbig.le)
  obtain ⟨P,hP,hp,T,hTX,hTfrac,hiso⟩ := retire_inside hr hE h (hN.trans hbig.le) (hXS.trans hSU)
    (fun v hv => hnb v (hXS hv)) hXfrac hXd
  have hpay : C*U.card ≤ B*T.card := calc
    _ ≤ C*(10*T.card) := Nat.mul_le_mul_left C hTfrac
    _ = (10*C)*T.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hC
  exact retire_step h (hTX.trans (hXS.trans hSW)) (by omega) hP hp hpay hiso

/-- Induct on `|W| + |E|`, keeping the cost integral and the budget real. -/
private theorem pack_of_steps (B : ℕ) (E₀ : ES V)
    (take_step : ∀ (W : Finset V) (E : ES V), On W E → E ⊆ E₀ → W.Nonempty → Step B W E)
    (W : Finset V) (E : ES V) (h : On W E) (hE : E ⊆ E₀) :
    ∃ k : ℕ, Pack E k ∧ (k : ℝ) ≤ budget B W E := by
  classical
  induction hsize : W.card + E.card using Nat.strong_induction_on generalizing W E with | h n ih =>
  rcases E.eq_empty_or_nonempty with rfl | hne
  · refine ⟨0, pack_empty, ?_⟩
    simp only [Nat.cast_zero, budget]
    exact add_nonneg (mul_nonneg B.cast_nonneg W.card.cast_nonneg) (potential_nonneg W ∅)
  obtain ⟨e,he⟩ := hne
  have hneW : W.Nonempty := ⟨e.out.1, (h e he).2 (Sym2.mem_toFinset.mpr e.out_fst_mem)⟩
  obtain ⟨W',P,c,hP,hOn',hp,hlt,hbudget⟩ := take_step W E h hE hneW
  obtain ⟨k,hk,hcost⟩ := ih _ (hlt.trans_eq hsize) W' (E \ P) hOn' (sdiff_subset.trans hE) rfl
  refine ⟨c+k, ?_, ?_⟩
  · simpa only [union_sdiff_of_subset hP] using hp.union hk disjoint_sdiff
  · rw [Nat.cast_add]
    exact (add_le_add le_rfl hcost).trans hbudget

/-- Uniform global packing for all subgraphs of an ambient edge set on which the
dense retirement rule is available above an absolute cutoff. -/
theorem hereditary_pack (C N : ℕ) : ∃ K : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (E₀ : ES V), RetiresAbove C N E₀ → ∀ (W : Finset V) (E : ES V), On W E → E ⊆ E₀ →
    Pack E (K*W.card) := by
  obtain ⟨L,hscale⟩ := exists_scale
  let B := 2 + N + L + 10*C
  have hL : L ≤ B := by dsimp [B]; omega
  refine ⟨B+allowance, ?_⟩
  intro V _ _ E₀ hr W E hOn hE
  obtain ⟨k,hpack,hcost⟩ := pack_of_steps B E₀ (fun _ _ h hsub hne =>
    find_step (by dsimp [B]; omega) (by dsimp [B]; omega) (by dsimp [B]; omega)
      (fun s hs => hscale s (hL.trans hs)) hr hsub h hne) W E hOn hE
  apply hpack.mono
  have hk : (k : ℝ) ≤ (((B + allowance)*W.card : ℕ) : ℝ) := calc
    _ ≤ budget B W E := hcost
    _ ≤ (B : ℝ)*W.card + (allowance : ℝ)*W.card := add_le_add le_rfl (potential_bound W E)
    _ = _ := by push_cast; ring
  exact_mod_cast hk

end EG.Global
