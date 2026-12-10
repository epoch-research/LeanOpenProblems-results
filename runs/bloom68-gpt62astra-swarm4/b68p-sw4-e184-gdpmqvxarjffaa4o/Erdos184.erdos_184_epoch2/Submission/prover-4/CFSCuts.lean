import Submission.CFSTypes

/-! # Reduction by sparse cuts

At a sparse cut the two induced graphs can be reduced separately. The drop in
`m * Nat.log2 m` pays for the crossing edges, with no increase in the sum of
the vertex budgets for the reductions.
-/

namespace EG.CFS
namespace CutsProof

variable {V : Type*} [DecidableEq V]

private def potential (m : ℕ) := m * m.log2

private theorem log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  simpa only [Nat.log2_eq_log_two] using (Nat.log_mono_right (b := 2) h)

private theorem potential_split_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    potential a + potential b + a ≤ potential (a + b) := by
  have hs : a.log2 + 1 ≤ (a + b).log2 := calc
    a.log2 + 1 = (2 * a).log2 := (Nat.log2_two_mul ha.ne').symm
    _ ≤ (a + b).log2 := log2_mono (by omega)
  have hl : b.log2 ≤ (a + b).log2 := log2_mono (by omega)
  calc
    potential a + potential b + a = a * (a.log2 + 1) + b * b.log2 := by unfold potential; ring
    _ ≤ a * (a + b).log2 + b * (a + b).log2 :=
      Nat.add_le_add (Nat.mul_le_mul_left a hs) (Nat.mul_le_mul_left b hl)
    _ = potential (a + b) := (Nat.add_mul ..).symm

/-- The smaller side drops at least one log level, even for a highly uneven split. -/
private theorem potential_split {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    potential a + potential b + min a b ≤ potential (a + b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact potential_split_of_le ha h
  · rw [min_eq_right h, add_comm (potential a) (potential b), add_comm a b]
    exact potential_split_of_le hb h

private theorem linear_le_pow {k : ℕ} (hk : 11 ≤ k) : (k + 1) * 100 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have h100 : 100 ≤ (k + 1) * 100 := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right 100 (Nat.succ_le_succ (Nat.zero_le k))
    calc
      (k + 1 + 1) * 100 = (k + 1) * 100 + 100 := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih (h100.trans ih)
      _ = 2 ^ (k + 1) := (Nat.two_pow_succ k).symm

/-- For large `r`, even the largest admissible vertex set has at most `r` log levels. -/
private theorem log2_at_scale {r m : ℕ} (hr : 2048 ≤ r) (hm : m ≤ r ^ 100) : m.log2 ≤ r := by
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2048) hr)
  have hk : 11 ≤ r.log2 := (Nat.le_log2 hr0).mpr hr
  calc
    m.log2 ≤ (2 ^ ((r.log2 + 1) * 100)).log2 := log2_mono <| calc
      m ≤ r ^ 100 := hm
      _ ≤ (2 ^ (r.log2 + 1)) ^ 100 := Nat.pow_le_pow_left Nat.lt_log2_self.le _
      _ = _ := (Nat.pow_mul ..).symm
    _ = (r.log2 + 1) * 100 := Nat.log2_two_pow
    _ ≤ r := (linear_le_pow hk).trans (Nat.log2_self_le hr0)

private theorem endpoints {E : Finset (Sym2 V)} {X : Finset V} (hX : verts E ⊆ X)
    {x y : V} (he : s(x,y) ∈ E) : x ∈ X ∧ y ∈ X :=
  ⟨hX (Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩),
   hX (Finset.mem_biUnion.mpr ⟨_, he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..)⟩)⟩

private theorem empty_of_small {E : Finset (Sym2 V)} {X : Finset V} (hs : simple E)
    (hX : verts E ⊆ X) (hn : X.card ≤ 1) : E = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  apply Sym2.ind
  intro x y he
  obtain ⟨hx, hy⟩ := endpoints hX he
  have hxy := Finset.card_le_one.mp hn x hx y hy
  subst y
  exact hs x he

private theorem ind_verts (E : Finset (Sym2 V)) (Y : Finset V) : verts (ind E Y) ⊆ Y := by
  intro z hz
  obtain ⟨e, he, hz⟩ := Finset.mem_biUnion.mp hz
  exact (Finset.mem_filter.mp he).2 hz

private theorem ind_simple {E : Finset (Sym2 V)} (hs : simple E) (Y : Finset V) :
    simple (ind E Y) := fun x hx ↦ hs x (Finset.mem_filter.mp hx).1

private theorem disjoint_sides (E : Finset (Sym2 V)) (A X : Finset V) :
    Disjoint (ind E A) (ind E (X \ A)) := by
  apply Finset.disjoint_left.mpr
  intro e hA hB
  have hz := Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)
  exact (Finset.mem_sdiff.mp ((Finset.mem_filter.mp hB).2 hz)).2 ((Finset.mem_filter.mp hA).2 hz)

private theorem classify_edge {E : Finset (Sym2 V)} {X : Finset V} (hX : verts E ⊆ X)
    (A : Finset V) {e : Sym2 V} (he : e ∈ E) :
    e ∈ ind E A ∨ e ∈ ind E (X \ A) ∨ e ∈ cut E A (X \ A) := by
  induction e with
  | _ x y =>
    obtain ⟨hx, hy⟩ := endpoints hX he
    have inside {Y : Finset V} (h₁ : x ∈ Y) (h₂ : y ∈ Y) : s(x,y) ∈ ind E Y := by
      refine Finset.mem_filter.mpr ⟨he, ?_⟩
      simpa only [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
        using And.intro h₁ h₂
    by_cases hxa : x ∈ A <;> by_cases hya : y ∈ A
    · exact Or.inl (inside hxa hya)
    · exact Or.inr <| Or.inr <| Finset.mem_filter.mpr
        ⟨he, x, hxa, y, Finset.mem_sdiff.mpr ⟨hy, hya⟩, rfl⟩
    · exact Or.inr <| Or.inr <| Finset.mem_filter.mpr
        ⟨he, y, hya, x, Finset.mem_sdiff.mpr ⟨hx, hxa⟩, Sym2.eq_swap⟩
    · exact Or.inr <| Or.inl <| inside (Finset.mem_sdiff.mpr ⟨hx, hxa⟩) (Finset.mem_sdiff.mpr ⟨hy, hya⟩)

private theorem enlarge {E : Finset (Sym2 V)} {c m c' m' : ℕ} (h : Reduces E c m)
    (hc : c ≤ c') (hm : m ≤ m') : Reduces E c' m' := by
  obtain ⟨G, hG, hcost, hrem⟩ := h
  exact ⟨G, hG, hcost.trans hc, hrem.trans hm⟩

/-- Union the two reductions and leave the crossing edges unreduced. -/
private theorem combine {E : Finset (Sym2 V)} {X A : Finset V} (hX : verts E ⊆ X)
    {c₁ c₂ m₁ m₂ : ℕ} (h₁ : Reduces (ind E A) c₁ m₁) (h₂ : Reduces (ind E (X \ A)) c₂ m₂) :
    Reduces E (c₁ + c₂) (m₁ + m₂ + (cut E A (X \ A)).card) := by
  obtain ⟨G, hG, hcG, hmG⟩ := h₁
  obtain ⟨H, hH, hcH, hmH⟩ := h₂
  refine ⟨G ∪ H, Finset.union_subset (hG.trans (Finset.filter_subset ..))
    (hH.trans (Finset.filter_subset ..)), ?_, ?_⟩
  · exact (cost_union_le ((disjoint_sides E A X).mono hG hH)).trans (Nat.add_le_add hcG hcH)
  · let D := ind E A \ G
    let F := ind E (X \ A) \ H
    let C := cut E A (X \ A)
    have hrem : E \ (G ∪ H) ⊆ (D ∪ F) ∪ C := by
      intro e he
      simp only [D, F, Finset.mem_sdiff, Finset.mem_union, not_or] at he ⊢
      rcases classify_edge hX A he.1 with ha | hb | hc
      · exact Or.inl (Or.inl ⟨ha, he.2.1⟩)
      · exact Or.inl (Or.inr ⟨hb, he.2.2⟩)
      · exact Or.inr hc
    calc
      (E \ (G ∪ H)).card ≤ ((D ∪ F) ∪ C).card := Finset.card_le_card hrem
      _ ≤ (D ∪ F).card + C.card := Finset.card_union_le ..
      _ ≤ m₁ + m₂ + C.card :=
        Nat.add_le_add_right ((Finset.card_union_le D F).trans (Nat.add_le_add hmG hmH)) _

/-- The ordinary leaf budget plus the amount available for cuts below this node. -/
private def allowance (K r m : ℕ) := K * m * r ^ 99 + r ^ 98 * potential m

private theorem allowance_split (K r : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : c ≤ r ^ 98 * min a b) :
    allowance K r a + allowance K r b + c ≤ allowance K r (a + b) := calc
  _ ≤ allowance K r a + allowance K r b + r ^ 98 * min a b := Nat.add_le_add_left hc _
  _ = K * (a + b) * r ^ 99 + r ^ 98 * (potential a + potential b + min a b) := by
    simp only [allowance, Nat.add_mul, Nat.mul_add]; ac_rfl
  _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (potential_split ha hb)) _

private theorem reduce_with_potential {r K : ℕ} (h : RobustReduction V r K) (X : Finset V) :
    ∀ E : Finset (Sym2 V), simple E → verts E ⊆ X → X.card ≤ r ^ 100 →
      Reduces E (K * X.card) (allowance K r X.card) := by
  classical
  induction X using Finset.strongInduction with | H X ih =>
  intro E hs hX hn
  by_cases hsmall : X.card ≤ 1
  · have hE := empty_of_small hs hX hsmall
    subst E
    exact ⟨∅, Finset.Subset.rfl, (cost_le_card _).trans (by simp), by simp⟩
  by_cases hrob : Robust E X (r ^ 98)
  · exact enlarge (h E X hs hX (Nat.lt_of_not_ge hsmall) hn hrob) le_rfl (Nat.le_add_right ..)
  simp only [Robust, not_forall, not_le] at hrob
  obtain ⟨A, hA, hcut⟩ := hrob
  let B := X \ A
  change (cut E A B).card < r ^ 98 * min A.card B.card at hcut
  have hsum : A.card + B.card = X.card :=
    (Nat.add_comm ..).trans (Finset.card_sdiff_add_card_eq_card hA)
  have hmin : 0 < min A.card B.card := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) hcut)
  obtain ⟨ha, hb⟩ := lt_min_iff.mp hmin
  have side (Y : Finset V) (hYX : Y ⊆ X) (hy : Y.card < X.card) :
      Reduces (ind E Y) (K * Y.card) (allowance K r Y.card) :=
    ih Y (Finset.ssubset_iff_subset_ne.mpr ⟨hYX, ne_of_apply_ne Finset.card hy.ne⟩) (ind E Y)
      (ind_simple hs Y) (ind_verts E Y) (hy.le.trans hn)
  have h₁ := side A hA ((Nat.lt_add_of_pos_right hb).trans_eq hsum)
  have h₂ := side B Finset.sdiff_subset ((Nat.lt_add_of_pos_left ha).trans_eq hsum)
  refine enlarge (combine hX h₁ h₂) ?_ ?_
  · rw [← Nat.mul_add, hsum]
  · exact (allowance_split K r ha hb hcut.le).trans_eq (congrArg (allowance K r) hsum)

end CutsProof

open CutsProof in
/-- Uniform reduction on robust graphs suffices for uniform reduction on all graphs. -/
theorem vertexInput_of_robust {V : Type*} [DecidableEq V] (K r₀ : ℕ)
    (h : ∀ r ≥ r₀, RobustReduction V r K) : ∃ K' r₁ : ℕ, VertexInput V K' r₁ := by
  refine ⟨K + 1, max r₀ 2048, ?_⟩
  intro r hr E X hs hX hn
  have hr₀ := (le_max_left r₀ 2048).trans hr
  have hlog := log2_at_scale ((le_max_right r₀ 2048).trans hr) hn
  refine enlarge (reduce_with_potential (h r hr₀) X E hs hX hn)
    (Nat.mul_le_mul_right _ (Nat.le_succ K)) ?_
  calc
    allowance K r X.card = K * X.card * r ^ 99 + X.card * (r ^ 98 * X.card.log2) := by
      unfold allowance potential; ac_rfl
    _ ≤ K * X.card * r ^ 99 + X.card * (r ^ 98 * r) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlog)) _
    _ = (K + 1) * X.card * r ^ 99 := by rw [← pow_succ r 98, Nat.add_mul, Nat.one_mul, Nat.add_mul]

end EG.CFS
