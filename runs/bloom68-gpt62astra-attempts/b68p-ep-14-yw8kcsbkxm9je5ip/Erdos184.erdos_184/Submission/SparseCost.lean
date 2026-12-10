import Submission.Core
import Submission.Rotation

/-!
# Linear cycle-and-edge budget for hereditary power-sparse graphs

We use the minimum-degree core version of the sparse cycle argument. If a
residual graph has more than `j * n` edges, a core of minimum degree `> j`
survives. Pósa's certificate puts a set `R` and all its neighbors on a cycle,
in a set `W` of size at most `3 * R.card`. Counting incidences in `W` gives
`j ≤ 6 * γ * |W|^(1-η)`. Thus at high density a single cycle removes many
edges. Charging in blocks of `n` consecutive edge counts bounds the total
budget by a convergent power series times `n`.
-/

namespace EG184.SparseCost

/-- The edges with both endpoints in `B`. -/
def inducedEdges (B : Finset ℕ) (E : Edges) : Edges := E ∩ B.sym2

/-- Every vertex subset spans at most the indicated power-law number of edges. -/
def PowerSparse (η γ : ℝ) (A : Finset ℕ) (E : Edges) : Prop :=
  ∀ B ⊆ A, ((inducedEdges B E).card : ℝ) ≤ γ * (B.card : ℝ) ^ (2 - η)

/-- Power sparsity passes to arbitrary (not necessarily induced) subgraphs. -/
theorem PowerSparse.mono {η γ : ℝ} {A B : Finset ℕ} {E F : Edges}
    (h : PowerSparse η γ A E) (hB : B ⊆ A) (hF : F ⊆ E) : PowerSparse η γ B F := by
  intro U hU
  have hs : inducedEdges U F ⊆ inducedEdges U E := Finset.inter_subset_inter_right hF
  exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (h U (hU.trans hB))

/-- Prune vertices of degree at most `j`. Strict excess over `|A| * j`
remains strict after each such deletion, so the surviving core has an edge. -/
private theorem core_of_excess {A : Finset ℕ} {E : Edges} {j : ℕ}
    (hs : Supported A E) (hex : A.card * j < E.card) :
    ∃ B ⊆ A, ∃ F ⊆ E, Supported B F ∧ F.Nonempty ∧ ∀ v ∈ B, j < degree F v := by
  classical
  induction A using Finset.strongInductionOn generalizing E with
  | _ A ih =>
    by_cases hd : ∀ v ∈ A, j < degree E v
    · exact ⟨A, Finset.Subset.rfl, E, Finset.Subset.rfl, hs, Finset.card_pos.mp (by omega), hd⟩
    push Not at hd
    obtain ⟨v, hv, hd⟩ := hd
    let F := E.filter fun e ↦ v ∉ e
    have hFE : F ⊆ E := Finset.filter_subset _ _
    have hsup : Supported (A.erase v) F := by
      intro e he x hx
      have hn := (Finset.mem_filter.mp he).2
      exact Finset.mem_erase.mpr ⟨fun h ↦ hn (h ▸ hx), hs _ (hFE he) _ hx⟩
    have hcard : degree E v + F.card = E.card := Finset.card_filter_add_card_filter_not _
    rw [← Finset.card_erase_add_one hv, Nat.add_mul, Nat.one_mul] at hex
    obtain ⟨B, hB, H, hH, hrest⟩ := ih _ (Finset.erase_ssubset hv) hsup (by omega)
    exact ⟨B, hB.trans (Finset.erase_subset ..), H, hH.trans hFE, hrest⟩

private lemma degree_le_neighbors {B : Finset ℕ} {F : Edges} (hs : Supported B F) (v : ℕ) :
    degree F v ≤ (Rotation.neighbors B F v).card := by
  refine (Finset.card_le_card (t := (Rotation.neighbors B F v).image (fun x ↦ s(v,x))) ?_).trans
    Finset.card_image_le
  intro e he
  obtain ⟨heF, hve⟩ := Finset.mem_filter.mp he
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hs _ heF _ (Sym2.mem_mk_right ..), heF⟩, rfl⟩

private lemma card_endpoints_le (e : Edge) : e.toFinset.card ≤ 2 := by
  rw [Sym2.card_toFinset]; split <;> decide

/-- Each edge contributes at most two to the incidence count. -/
private lemma sum_degree_le (R : Finset ℕ) (I : Edges) : ∑ v ∈ R, degree I v ≤ 2 * I.card := by
  simp only [Lovasz.degree, Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _e ∈ I, 2 := Finset.sum_le_sum fun e _ ↦ by
      rw [← Finset.card_filter]
      exact (Finset.card_le_card (fun x hx ↦ Sym2.mem_toFinset.mpr (Finset.mem_filter.mp hx).2)).trans
        (card_endpoints_le e)
    _ = _ := by simp [Nat.mul_comm]

/-- All incidences at `r ∈ R` in the core occur inside the induced edge set
of the original graph on the closed neighborhood. -/
private lemma degree_le_induced {B R : Finset ℕ} {F E : Edges} (hs : Supported B F)
    (hFE : F ⊆ E) {r : ℕ} (hr : r ∈ R) :
    degree F r ≤ degree (inducedEdges (R ∪ Rotation.neighborhood B F R) E) r := by
  apply Finset.card_le_card
  intro e he
  obtain ⟨heF, hre⟩ := Finset.mem_filter.mp he
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hre
  refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hFE heF, Finset.mk_mem_sym2_iff.mpr
    ⟨Finset.mem_union_left _ hr, Finset.mem_union_right _ ?_⟩⟩, Sym2.mem_mk_left ..⟩
  exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨hs _ heF _ (Sym2.mem_mk_right ..), heF⟩⟩

/-- After appending a letter, every old letter occurs on an edge. The coarse
bound by twice the number of distinct edges avoids any multiplicity argument. -/
private lemma vertices_on_edges (t : Word) (a : ℕ) :
    t.toFinset ⊆ (edgeSet (t ++ [a])).biUnion Sym2.toFinset := by
  induction t with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp [edgeSet, Lovasz.edges]
    | cons y t =>
      change (x :: y :: t).toFinset ⊆ (s(x,y) :: wordEdges ((y :: t) ++ [a])).toFinset.biUnion _
      rw [List.toFinset_cons, List.toFinset_cons (a := s(x,y)), Finset.biUnion_insert]
      exact Finset.insert_subset (Finset.mem_union_left _ (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)))
        (ih.trans Finset.subset_union_right)

private lemma card_vertices_le (t : Word) (a : ℕ) : t.toFinset.card ≤ 2 * (edgeSet (t ++ [a])).card := by
  let P := edgeSet (t ++ [a])
  calc
    _ ≤ (P.biUnion Sym2.toFinset).card := Finset.card_le_card (vertices_on_edges t a)
    _ ≤ ∑ e ∈ P, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ P, 2 := Finset.sum_le_sum fun e _ ↦ card_endpoints_le e
    _ = _ := by simp [P, Nat.mul_comm]

/-- Sparse long-cycle estimate. Here `j` is any positive integer strictly
below the edge-to-vertex ratio. The lower bound is on the number of *distinct*
edges that can be removed at cost one. -/
theorem exists_large_cycle {η γ : ℝ} (hη : η < 1) (hγ : 0 ≤ γ) {A : Finset ℕ} {E : Edges}
    (hs : Supported A E) (hl : Loopless E) (hsp : PowerSparse η γ A E)
    {j : ℕ} (hj : 1 ≤ j) (hex : A.card * j < E.card) :
    ∃ w : Word, Closed w ∧ edgeSet w ⊆ E ∧
      (j : ℝ) ^ (1 - η)⁻¹ ≤ 2 * (6 * γ) ^ (1 - η)⁻¹ * (edgeSet w).card := by
  obtain ⟨B, hB, F, hF, hsup, hne, hd⟩ := core_of_excess hs hex
  have hs' {a b : ℕ} (he : Rotation.Adj F a b) : a ∈ B ∧ b ∈ B :=
    ⟨hsup _ he _ (Sym2.mem_mk_left ..), hsup _ he _ (Sym2.mem_mk_right ..)⟩
  rcases Rotation.rotation_certificate B F hs' (Loopless.mono hl hF) hne with
    ⟨v, hv, hone⟩ | ⟨t, R, ht, hR, hWt, hWR⟩
  · have h := (hd v hv).trans_le (degree_le_neighbors hsup v)
    omega
  let W := R ∪ Rotation.neighborhood B F R
  have hRW : R ⊆ W := Finset.subset_union_left
  have hWB : W ⊆ B := hWt.trans ht.vertices
  let I := inducedEdges W E
  have hcount : R.card * j ≤ 2 * I.card := calc
    R.card * j = ∑ _v ∈ R, j := by simp
    _ ≤ ∑ v ∈ R, degree I v := Finset.sum_le_sum fun v hv ↦
      (hd v (hWB (hRW hv))).le.trans (degree_le_induced hsup hF hv)
    _ ≤ 2 * I.card := sum_degree_le R I
  have hinc : W.card * j ≤ 6 * I.card := calc
    _ ≤ (3 * R.card) * j := Nat.mul_le_mul_right _ hWR
    _ = 3 * (R.card * j) := Nat.mul_assoc ..
    _ ≤ 3 * (2 * I.card) := Nat.mul_le_mul_left _ hcount
    _ = _ := by ring
  have hinc' : (W.card : ℝ) * j ≤ 6 * I.card := by exact_mod_cast hinc
  have hsp' := hinc'.trans (mul_le_mul_of_nonneg_left (hsp W (hWB.trans hB)) (by norm_num : (0:ℝ) ≤ 6))
  have hwpos : (0 : ℝ) < W.card := Nat.cast_pos.mpr (Finset.card_pos.mpr (hR.mono hRW))
  rw [show 2 - η = (1 - η) + 1 by ring, Real.rpow_add_one hwpos.ne'] at hsp'
  have hbound : (j : ℝ) ≤ 6 * γ * (W.card : ℝ) ^ (1 - η) := by
    apply (mul_le_mul_iff_right₀ hwpos).mp
    linarith only [hsp']
  have hpos : 0 < 1 - η := sub_pos.mpr hη
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg j) hbound (inv_nonneg.mpr hpos.le)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv hwpos.le hpos.ne'] at hpow
  let w := t ++ [t.headD 0]
  have hw : Closed w := by
    cases t with
    | nil => have := ht.length_ge; simp at this
    | cons a u => exact ⟨a, u, rfl, ht.length_ge, ht.nodup⟩
  refine ⟨w, hw, fun e he ↦ hF (ht.closed_edges e (List.mem_toFinset.mp he)), hpow.trans ?_⟩
  have hcard : W.card ≤ 2 * (edgeSet w).card := (Finset.card_le_card hWt).trans (card_vertices_le ..)
  have hcard' : (W.card : ℝ) ≤ 2 * (edgeSet w).card := by exact_mod_cast hcard
  calc
    _ ≤ (6 * γ) ^ (1 - η)⁻¹ * (2 * (edgeSet w).card) := mul_le_mul_of_nonneg_left hcard' (by positivity)
    _ = _ := by ring

/- Charging by the residual edge count. -/

/-- Each block of `n` consecutive edge counts has a common rate `ρ j`. -/
private noncomputable def credit (ρ : ℕ → ℝ) (n e : ℕ) : ℝ :=
  ∑ i ∈ Finset.range e, ρ (i / n)

private lemma credit_small (ρ : ℕ → ℝ) {n e : ℕ} (h : e ≤ n) :
    credit ρ n e = (e : ℝ) * ρ 0 := by
  calc
    _ = ∑ _i ∈ Finset.range e, ρ 0 := Finset.sum_congr rfl fun i hi ↦ by
      rw [Nat.div_eq_of_lt ((Finset.mem_range.mp hi).trans_le h)]
    _ = _ := by simp

/-- On deleting `l` edges, each of the last `l` terms of the credit releases
at least the rate at the *old* density, even if the deletion crosses blocks. -/
private lemma credit_peel {ρ : ℕ → ℝ} (hρ : Antitone ρ) (n k l : ℕ) :
    credit ρ n k + (l : ℝ) * ρ ((k + l - 1) / n) ≤ credit ρ n (k + l) := by
  unfold credit
  rw [Finset.sum_range_add]
  refine add_le_add le_rfl ?_
  calc
    _ = ∑ _i ∈ Finset.range l, ρ ((k + l - 1) / n) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi ↦ hρ (Nat.div_le_div_right (by
      have := Finset.mem_range.mp hi; omega))

private lemma credit_blocks (ρ : ℕ → ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    credit ρ n (n * k) = (n : ℝ) * ∑ j ∈ Finset.range k, ρ j := by
  induction k with
  | zero => simp [credit]
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, mul_add]
    have hblock : ∑ i ∈ Finset.range n, ρ ((n * k + i) / n) = (n : ℝ) * ρ k := calc
      _ = ∑ _i ∈ Finset.range n, ρ k := Finset.sum_congr rfl fun i hi ↦ by
        rw [Nat.mul_add_div hn, Nat.div_eq_of_lt (Finset.mem_range.mp hi), Nat.add_zero]
      _ = _ := by simp
    exact (Finset.sum_range_add (fun i ↦ ρ (i / n)) (n * k) n).trans (congrArg₂ (· + ·) ih hblock)

private lemma credit_le_tsum {ρ : ℕ → ℝ} (hpos : ∀ j, 0 ≤ ρ j) (hsum : Summable ρ)
    {n : ℕ} (hn : 0 < n) (e : ℕ) : credit ρ n e ≤ (n : ℝ) * ∑' j, ρ j := calc
  _ ≤ credit ρ n (n * e) := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_mul_of_pos_left e hn)) (fun i _ _ ↦ hpos (i / n))
  _ = _ := credit_blocks ρ hn e
  _ ≤ _ := mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun j _ ↦ hpos j)) (Nat.cast_nonneg _)

/-- The budget induction only needs a piece costing one whose deletion releases
one unit at the current rate. Below `n` edges, the initial rate pays for singles. -/
private theorem cost_le_credit {ρ : ℕ → ℝ} (hρ : Antitone ρ) (hzero : 1 ≤ ρ 0)
    {n : ℕ} (hn : 0 < n) (E : Edges)
    (rule : ∀ F ⊆ E, ∀ j : ℕ, 1 ≤ j → n * j < F.card →
      ∃ P ⊆ F, cost P ≤ 1 ∧ 1 ≤ (P.card : ℝ) * ρ j) :
    (cost E : ℝ) ≤ credit ρ n E.card := by
  suffices h : ∀ F ⊆ E, (cost F : ℝ) ≤ credit ρ n F.card from h E Finset.Subset.rfl
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro hFE
    by_cases hsmall : F.card ≤ n
    · rw [credit_small ρ hsmall]
      calc
        _ ≤ (F.card : ℝ) := Nat.cast_le.mpr (cost_le_card F)
        _ = (F.card : ℝ) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hzero (Nat.cast_nonneg _)
    let j := (F.card - 1) / n
    have hj : 1 ≤ j := (Nat.one_le_div_iff hn).mpr (by omega)
    have hex : n * j < F.card := calc
      _ = j * n := Nat.mul_comm ..
      _ ≤ F.card - 1 := Nat.div_mul_le_self ..
      _ < _ := by omega
    obtain ⟨P, hP, hc, hcharge⟩ := rule F hFE j hj hex
    have hPne : P.Nonempty := by
      by_contra hnP
      norm_num [Finset.not_nonempty_iff_eq_empty.mp hnP] at hcharge
    have hI := ih _ (Finset.sdiff_ssubset hP hPne) (Finset.sdiff_subset.trans hFE)
    have hdrop := credit_peel hρ n (F \ P).card P.card
    rw [Finset.card_sdiff_add_card_eq_card hP] at hdrop
    have hsplit : cost F ≤ 1 + cost (F \ P) := (cost_split hP).trans (Nat.add_le_add_right hc _)
    have hsplit' : (cost F : ℝ) ≤ 1 + (cost (F \ P) : ℝ) := by exact_mod_cast hsplit
    change 1 ≤ (P.card : ℝ) * ρ ((F.card - 1) / n) at hcharge
    linarith only [hI, hdrop, hcharge, hsplit']

/-- **Uniform sparse cost bound.** For fixed `0 < η < 1` and any real `γ`,
one integer constant works for all supported loopless graphs satisfying the
hereditary bound `e(B) ≤ γ * |B|^(2-η)`. -/
theorem cost_le_of_powerSparse (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1) (γ : ℝ) :
    ∃ K : ℕ, ∀ (A : Finset ℕ) (E : Edges), Supported A E → Loopless E →
      PowerSparse η γ A E → cost E ≤ K * A.card := by
  let q := (1 - η)⁻¹
  have hq : 1 < q := (one_lt_inv₀ (sub_pos.mpr hη₁)).mpr (by linarith)
  let g := max 0 γ
  let C := max 1 (2 * (6 * g) ^ q)
  have hC : 1 ≤ C := le_max_left ..
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  let ρ := fun j : ℕ ↦ C * ((max 1 j : ℕ) : ℝ) ^ (-q)
  have hρ₀ : 1 ≤ ρ 0 := by simpa [ρ] using hC
  have hρpos (j : ℕ) : 0 ≤ ρ j := mul_nonneg hC₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hρ : Antitone ρ := by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ hC₀
    exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 i)))
      (Nat.cast_le.mpr (max_le_max_left 1 hij)) (by linarith)
  have hsum : Summable ρ := by
    have hp : Summable fun j : ℕ ↦ (j : ℝ) ^ (-q) := Real.summable_nat_rpow.mpr (neg_lt_neg hq)
    apply (summable_congr_atTop (f₁ := fun j : ℕ ↦ C * (j : ℝ) ^ (-q)) ?_).mp (hp.mul_left C)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with j hj
    change C * (j : ℝ) ^ (-q) = C * ((max 1 j : ℕ) : ℝ) ^ (-q)
    rw [max_eq_right hj]
  obtain ⟨K, hK⟩ := exists_nat_ge (∑' j, ρ j)
  refine ⟨K, fun A E hs hl hsp ↦ ?_⟩
  by_cases hA : A.Nonempty
  · have hn := Finset.card_pos.mpr hA
    have hsp' : PowerSparse η g A E := fun B hB ↦
      (hsp B hB).trans (mul_le_mul_of_nonneg_right (le_max_right 0 γ) (by positivity))
    have hcredit : (cost E : ℝ) ≤ credit ρ A.card E.card := by
      apply cost_le_credit hρ hρ₀ hn E
      intro F hF j hj hex
      obtain ⟨w, hw, hsub, hlen⟩ := exists_large_cycle hη₁ (le_max_left 0 γ)
        (Supported.mono hs Finset.Subset.rfl hF) (Loopless.mono hl hF)
        (hsp'.mono Finset.Subset.rfl hF) hj hex
      refine ⟨edgeSet w, hsub, cost_cycle hw, ?_⟩
      change 1 ≤ ((edgeSet w).card : ℝ) * (C * ((max 1 j : ℕ) : ℝ) ^ (-q))
      rw [max_eq_right hj, Real.rpow_neg (Nat.cast_nonneg _), ← mul_assoc, ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) q), one_mul]
      calc
        (j : ℝ) ^ q ≤ 2 * (6 * g) ^ q * (edgeSet w).card := hlen
        _ ≤ C * (edgeSet w).card := mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)
        _ = _ := mul_comm ..
    have hbound : (cost E : ℝ) ≤ (K : ℝ) * A.card := calc
      _ ≤ (A.card : ℝ) * ∑' j, ρ j := hcredit.trans (credit_le_tsum hρpos hsum hn E.card)
      _ ≤ (A.card : ℝ) * K := mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg _)
      _ = _ := mul_comm ..
    exact_mod_cast hbound
  · have hsub : E ⊆ A.sym2 := fun e he ↦ Finset.mem_sym2_iff.mpr (hs e he)
    have he : E = ∅ := by simpa [Finset.not_nonempty_iff_eq_empty.mp hA] using hsub
    simp [he]

/-- **Subgraph form.** The constant is chosen before the host. For any
supported subgraph `F` of that host the cost is linear in its *own* allowed
vertex set `B`, not merely in the host order. -/
theorem subgraph_cost_le_of_powerSparse (η : ℝ) (hη₀ : 0 < η) (hη₁ : η < 1) (γ : ℝ) :
    ∃ K : ℕ, ∀ (A : Finset ℕ) (E : Edges), Loopless E → PowerSparse η γ A E →
      ∀ B ⊆ A, ∀ F ⊆ E, Supported B F → cost F ≤ K * B.card := by
  obtain ⟨K, hK⟩ := cost_le_of_powerSparse η hη₀ hη₁ γ
  exact ⟨K, fun A E hl hsp B hB F hF hs ↦ hK B F hs (Loopless.mono hl hF) (hsp.mono hB hF)⟩

end EG184.SparseCost
