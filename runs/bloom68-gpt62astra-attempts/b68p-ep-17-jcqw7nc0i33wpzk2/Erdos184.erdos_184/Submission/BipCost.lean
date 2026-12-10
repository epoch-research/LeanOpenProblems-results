import Submission.BipCostGraph

/-!
# Vertex-cover and size bounds for Nat-labelled graphs

A family of `k` bits which separates every edge gives at most `k` bipartite
payments: take the edges separated by the first bit and recurse only on the
rest. On a vertex cover the internal edges can use codes for *cover vertices*
only; the crossing edges need just one bipartite payment on the ambient set.
-/

namespace EG184

variable {S T : Finset ℕ} {F H : Finset Edge}

/-- Each layer takes edges not yet taken by another layer. Labels need only
separate adjacent vertices, not all pairs of vertices. -/
theorem cost_of_bit_colors (hf : Valid S F) (k : ℕ) (c : Fin k → ℕ → Bool)
    (hsep : ∀ x y, ed x y ∈ F → ∃ i, c i x ≠ c i y) : Cost F.val (2 * S.card * k) := by
  classical
  induction k generalizing F with
  | zero =>
    have hempty : F = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
      induction e using Sym2.ind with
      | _ x y => obtain ⟨i, _⟩ := hsep x y he; exact i.elim0
    simpa [hempty] using cost_nil
  | succ k ih =>
    let R := F.filter fun e => (e.map (c 0)).IsDiag
    have hr {x y} : ed x y ∈ R ↔ ed x y ∈ F ∧ c 0 x = c 0 y := by
      simp [R, ed]
    have hsub : R ⊆ F := Finset.filter_subset ..
    have h₁ : Cost (F \ R).val (2 * S.card) := by
      apply cost_of_two_color (fun e he => hf e (Finset.mem_sdiff.mp he).1) (c 0)
      intro x y hxy heq
      obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hxy
      exact hn (hr.mpr ⟨hm, heq⟩)
    have h₂ : Cost R.val (2 * S.card * k) := by
      apply ih (fun e he => hf e (hsub he)) (fun i => c i.succ)
      intro x y hxy
      obtain ⟨hm, heq⟩ := hr.mp hxy
      obtain ⟨i, hi⟩ := hsep x y hm
      cases i using Fin.cases with
      | zero => exact (hi heq).elim
      | succ i => exact ⟨i, hi⟩
    simpa only [Finset.sdiff_union_of_subset hsub, Nat.mul_succ, Nat.add_comm (2 * S.card)] using
      h₁.disjUnion h₂ Finset.disjoint_sdiff.symm

/-- Arbitrary graphs on at most `2^k` vertices cost at most `2*k` pieces per
vertex. The embedding into all bit strings is chosen on the finite vertex type,
so the numerical values of the Nat labels do not enter the bound. -/
theorem cost_of_card_le_two_pow (hf : Valid S F) {k : ℕ} (hs : S.card ≤ 2^k) :
    Cost F.val (2 * S.card * k) := by
  classical
  obtain ⟨code⟩ : Nonempty (S ↪ (Fin k → Bool)) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hs)
  let c (i : Fin k) (x : ℕ) : Bool := if hx : x ∈ S then code ⟨x, hx⟩ i else false
  refine cost_of_bit_colors hf k c fun x y he => ?_
  have hx := (hf _ he).2 x (Sym2.mem_mk_left ..)
  have hy := (hf _ he).2 y (Sym2.mem_mk_right ..)
  by_contra! hn
  have heq : code ⟨x, hx⟩ = code ⟨y, hy⟩ := funext fun i => by simpa [c, hx, hy] using hn i
  exact (hf _ he).1 (Sym2.mk_isDiag_iff.mpr (congrArg Subtype.val (code.injective heq)))

/-- A bound on the internal graph alone. Includes empty and singleton vertex sets. -/
theorem cost_log (hf : Valid S F) : Cost F.val (2 * S.card * (1 + S.card.log2)) :=
  cost_of_card_le_two_pow hf (by simpa only [Nat.add_comm 1] using (Nat.lt_log2_self (n := S.card)).le)

/-- Strong form: the logarithm is taken on the cover rather than on the whole
ambient graph. `T` may also contain unused labels. -/
theorem cost_cover_log_cover (hf : Valid S F) (hcover : ∀ e ∈ F, ∃ x ∈ T, x ∈ e) :
    Cost F.val (2 * S.card + 2 * T.card * (1 + T.card.log2)) := by
  classical
  let I := inside F T
  have hsub : I ⊆ F := Finset.filter_subset ..
  have hI : Valid T I := fun e he => ⟨(hf e (hsub he)).1, (Finset.mem_filter.mp he).2⟩
  have hcross : Cost (F \ I).val (2 * S.card) := by
    apply cost_of_two_color (fun e he => hf e (Finset.mem_sdiff.mp he).1) (fun x => decide (x ∈ T))
    intro x y h
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨a, ha, hae⟩ := hcover _ he
    have hout : ¬ (x ∈ T ∧ y ∈ T) := by
      rintro ⟨hx, hy⟩
      exact hn (Finset.mem_filter.mpr ⟨he, fun z hz => (Sym2.mem_iff.mp hz).elim (· ▸ hx) (· ▸ hy)⟩)
    rcases Sym2.mem_iff.mp hae with rfl | rfl <;> simp_all
  simpa only [Finset.sdiff_union_of_subset hsub] using
    hcross.disjUnion (cost_log hI) Finset.disjoint_sdiff.symm

/-- Ambient-size form of the vertex-cover estimate, with explicit constant `2`
in front of both terms. -/
theorem cost_vertex_cover (hf : Valid S F) (hT : T ⊆ S) (hcover : ∀ e ∈ F, ∃ x ∈ T, x ∈ e) :
    Cost F.val (2 * S.card + 2 * T.card * (1 + S.card.log2)) := by
  apply (cost_cover_log_cover hf hcover).mono
  have hlog : T.card.log2 ≤ S.card.log2 := by
    simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) (Finset.card_le_card hT)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left hlog 1)) _

/-- Only the edges being paid for need to meet `T`; there is no monotonicity
assumption on the cost of deleting edges. -/
theorem cost_subset_vertex_cover (hf : Valid S F) (hH : H ⊆ F) (hT : T ⊆ S)
    (hcover : ∀ e ∈ H, ∃ x ∈ T, x ∈ e) :
    Cost H.val (2 * S.card + 2 * T.card * (1 + S.card.log2)) :=
  cost_vertex_cover (fun e he => hf e (hH he)) hT hcover

/-- Crude edge bound, from the surjection of ordered endpoint pairs. -/
theorem card_edges_le_sq (hf : Valid S F) : F.card ≤ S.card ^ 2 := by
  let pairs := (S ×ˢ S).image fun p => ed p.1 p.2
  have hsub : F ⊆ pairs := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_product.mpr
        ⟨(hf _ he).2 x (Sym2.mem_mk_left ..), (hf _ he).2 y (Sym2.mem_mk_right ..)⟩, rfl⟩
  calc F.card ≤ pairs.card := Finset.card_le_card hsub
       _ ≤ (S ×ˢ S).card := Finset.card_image_le
       _ = _ := by simp [pow_two]

end EG184
