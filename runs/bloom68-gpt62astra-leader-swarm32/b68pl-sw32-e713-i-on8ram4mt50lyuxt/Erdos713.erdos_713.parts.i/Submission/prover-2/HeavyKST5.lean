import FormalConjecturesUtil
/-! Local Kővári–Sós–Turán quantitative heavy-codegree and conflict balls. -/
open Finset Fintype SimpleGraph
open scoped Classical
namespace Erdos713.HeavyKST
variable {V : Type*} [Fintype V]

noncomputable def codeg (G : SimpleGraph V) (x y : V) : ℕ :=
  (G.neighborFinset x ∩ G.neighborFinset y).card
lemma codeg_comm (G : SimpleGraph V) (x y : V) : codeg G x y = codeg G y x := by
  simp only [codeg, inter_comm]
lemma codeg_eq_inter_card (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (x y : V) :
    codeg G x y = (G.neighborFinset x ∩ G.neighborFinset y).card := by
  unfold codeg
  congr 1
  ext; simp
lemma codeg_eq_natCard (G : SimpleGraph V) (x y : V) :
    codeg G x y = Nat.card (G.commonNeighbors x y) := by
  unfold codeg
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
  congr 1; ext; simp [mem_commonNeighbors]
lemma codeg_eq_card_filter (G : SimpleGraph V) (x y : V) : codeg G x y =
    (univ.filter (fun z ↦ G.Adj x z ∧ G.Adj y z)).card := by
  unfold codeg; congr 1; ext; simp

lemma sum_choose_inter_le {s t : ℕ} (G : SimpleGraph V)
    (hf : (completeBipartiteGraph (Fin s) (Fin t)).Free G) (U : Finset V) :
    ∑ v, ((U ∩ G.neighborFinset v).card).choose s ≤ U.card.choose s * (t-1) := by
  classical
  let S := U.powersetCard s
  let r : V → Finset V → Prop := fun v m ↦ m ⊆ G.neighborFinset v
  have ha (v : V) : S.bipartiteAbove r v = (U ∩ G.neighborFinset v).powersetCard s := by
    ext B
    simp only [Finset.mem_bipartiteAbove, mem_powersetCard,S,r, subset_inter_iff]; tauto
  have hb (B : Finset V) (hB : B ∈ S) : (Finset.univ.bipartiteBelow r B).card ≤ t-1 := by
    by_cases h : t ≤ (Finset.univ.bipartiteBelow r B).card
    · obtain ⟨C, hC, hCt⟩ := exists_subset_card_eq h
      apply (hf (completeBipartiteGraph_isContained_iff.mpr ⟨B,C,?_,?_,?_⟩)).elim
      · simpa [S, mem_powersetCard] using (mem_powersetCard.mp hB).2
      · simpa using hCt
      · intro v hv w hw
        have hs : r w B := (mem_bipartiteBelow r).mp (hC hw) |>.2
        exact ((G.mem_neighborFinset w v).mp (hs hv)).symm
    · omega
  calc
    _ = ∑ v, (S.bipartiteAbove r v).card := by simp [ha]
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ ∑ _ ∈ S, (t-1) := sum_le_sum hb
    _ = _ := by simp [S]

lemma sum_codeg_choose_le {s t : ℕ} (G : SimpleGraph V)
    (hf : (completeBipartiteGraph (Fin s) (Fin t)).Free G) (x : V) :
    ∑ y, (codeg G x y).choose s ≤ (G.degree x).choose s * (t-1) := by
  simpa only [codeg, card_neighborFinset_eq_degree] using sum_choose_inter_le G hf (G.neighborFinset x)
noncomputable def partners (G : SimpleGraph V) (m : ℕ) (x : V) : Finset V :=
  univ.filter fun y ↦ m ≤ codeg G x y
@[simp] lemma mem_partners (G : SimpleGraph V) (m : ℕ) (x y : V) :
    y ∈ partners G m x ↔ m ≤ codeg G x y := by simp [partners]
lemma mem_partners_symm {G : SimpleGraph V} {m : ℕ} {x y : V} :
    y ∈ partners G m x ↔ x ∈ partners G m y := by rw [mem_partners, mem_partners, codeg_comm]

lemma card_partners_le {s t m k : ℕ} (G : SimpleGraph V)
    (hf : (completeBipartiteGraph (Fin s) (Fin t)).Free G) (x : V)
    (hsm : s ≤ m) (hd : G.degree x ≤ k * (m + 1 - s)) :
    (partners G m x).card ≤ k ^ s * (t-1) := by
  classical
  have h1 : (partners G m x).card * m.choose s ≤ (G.degree x).choose s * (t-1) := calc
    _ = ∑ _ ∈ partners G m x, m.choose s := by simp
    _ ≤ ∑ y ∈ partners G m x, (codeg G x y).choose s := by
      exact sum_le_sum fun y hy ↦ Nat.choose_le_choose s ((mem_partners _ _ _ _).mp hy)
    _ ≤ ∑ y, (codeg G x y).choose s :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.zero_le _
    _ ≤ _ := sum_codeg_choose_le G hf x
  have h2 : (G.degree x).choose s ≤ k^s * m.choose s := by
    apply Nat.le_of_mul_le_mul_right (c := s.factorial) _ (Nat.factorial_pos _)
    calc
      _ = (G.degree x).descFactorial s := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ (G.degree x)^s := Nat.descFactorial_le_pow ..
      _ ≤ (k * (m+1-s))^s := Nat.pow_le_pow_left hd _
      _ = k^s * (m+1-s)^s := mul_pow ..
      _ ≤ k^s * m.descFactorial s := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  apply Nat.le_of_mul_le_mul_right (c := m.choose s) _ (Nat.choose_pos hsm)
  calc
    _ ≤ _ := h1
    _ ≤ (k^s * m.choose s) * (t-1) := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

lemma card_partners_real {s t : ℕ} (G : SimpleGraph V)
    (hf : (completeBipartiteGraph (Fin s) (Fin t)).Free G) (x : V)
    {θ d L : ℝ} (hθ : 0 < θ) (_hL : 0 ≤ L) (hd : (G.degree x : ℝ) ≤ L*d)
    (hs : 2*(s:ℝ) ≤ θ*d) :
    (univ.filter fun y ↦ θ*d ≤ (codeg G x y : ℝ)).card ≤ ⌈2*L/θ⌉₊ ^ s * (t-1) := by
  classical
  let m := ⌈θ*d⌉₊
  let k := ⌈2*L/θ⌉₊
  have hm : θ*d ≤ (m:ℝ) := Nat.le_ceil _
  have hk : 2*L/θ ≤ (k:ℝ) := Nat.le_ceil _
  have hsm : s ≤ m := by exact_mod_cast (show (s:ℝ) ≤ m by linarith [Nat.cast_nonneg (α:=ℝ) s])
  have hd' : (G.degree x) ≤ k*(m+1-s) := by
    apply (@Nat.cast_le ℝ _ _ _ _ _ _ _).mp
    rw [Nat.cast_mul, Nat.cast_sub (by omega : s ≤ m+1), Nat.cast_add_one]
    calc
      _ ≤ L*d := hd
      _ = (2*L/θ) * (θ*d/2) := by field_simp
      _ ≤ (k:ℝ) * (θ*d/2) := mul_le_mul_of_nonneg_right hk (by linarith [Nat.cast_nonneg (α:=ℝ) s])
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have he : univ.filter (fun y ↦ θ*d ≤ (codeg G x y : ℝ)) = partners G m x := by
    ext y; simp [m, Nat.ceil_le]
  rw [he]
  exact card_partners_le G hf x hsm hd'

lemma target_contained_biclique {W : Type*} [Fintype W] (H : SimpleGraph W) (hb : H.IsBipartite) :
    H ⊑ completeBipartiteGraph (Fin (Fintype.card W)) (Fin (Fintype.card W)) := by
  classical
  obtain ⟨S, T, h⟩ := hb.exists_isBipartiteWith
  let e := Fintype.equivFin W
  let f (x : W) : Fin (Fintype.card W) ⊕ Fin (Fintype.card W) :=
    if x ∈ S then .inl (e x) else .inr (e x)
  refine ⟨⟨⟨f, fun {v w} hvw ↦ ?_⟩, ?_⟩⟩
  · rcases h.mem_of_adj hvw with ⟨hs, ht⟩|⟨ht,hs⟩
    · have hn : w ∉ S := h.disjoint.subset_compl_left ht
      simp [f,hs,hn]
    · have hn : v ∉ S := h.disjoint.subset_compl_left ht
      simp [f,hs,hn]
  · suffices Function.LeftInverse (Sum.elim e.symm e.symm) f from this.injective
    intro x; by_cases hx : x ∈ S <;> simp [f,hx]

omit [Fintype V] in
lemma free_biclique_of_free {W : Type*} [Fintype W] {H : SimpleGraph W} {G : SimpleGraph V}
    (hb : H.IsBipartite) (hf : H.Free G) :
    (completeBipartiteGraph (Fin (Fintype.card W)) (Fin (Fintype.card W))).Free G :=
  fun h ↦ hf ((target_contained_biclique H hb).trans h)

noncomputable def ball₁ (G : SimpleGraph V) (m : ℕ) (x : V) : Finset V := insert x (partners G m x)
noncomputable def ball₂ (G : SimpleGraph V) (m : ℕ) (x : V) : Finset V :=
  (ball₁ G m x).biUnion (ball₁ G m)
lemma mem_ball₁_symm {G : SimpleGraph V} {m : ℕ} {x y : V} : y ∈ ball₁ G m x ↔ x ∈ ball₁ G m y := by
  classical
  simp only [ball₁,mem_insert]; rw [eq_comm,mem_partners_symm]
@[simp] lemma mem_ball₂ {G : SimpleGraph V} {m : ℕ} {x y : V} :
    y ∈ ball₂ G m x ↔ ¬Disjoint (ball₁ G m x) (ball₁ G m y) := by
  classical
  simp only [ball₂, mem_biUnion, Finset.not_disjoint_iff]
  exact exists_congr fun _ ↦ and_congr_right' mem_ball₁_symm
lemma card_ball₂_le {G : SimpleGraph V} {m J : ℕ}
    (hJ : ∀ x, (partners G m x).card ≤ J) (x : V) : (ball₂ G m x).card ≤ (J+1)^2 := by
  classical
  have h₁ (x : V) : (ball₁ G m x).card ≤ J+1 := (card_insert_le _ _).trans (Nat.add_le_add_right (hJ x) _)
  calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ ball₁ G m x, (J+1) := sum_le_sum fun y _ ↦ h₁ y
    _ = (ball₁ G m x).card * (J+1) := by simp
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ (h₁ _)
lemma card_blocked_le {G : SimpleGraph V} {m J : ℕ}
    (hJ : ∀ x, (partners G m x).card ≤ J) (C : Finset V) :
    (C.biUnion (ball₂ G m)).card ≤ C.card * (J+1)^2 := by
  classical
  calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ C, (J+1)^2 := sum_le_sum fun y _ ↦ card_ball₂_le hJ _
    _ = _ := by simp
end Erdos713.HeavyKST
