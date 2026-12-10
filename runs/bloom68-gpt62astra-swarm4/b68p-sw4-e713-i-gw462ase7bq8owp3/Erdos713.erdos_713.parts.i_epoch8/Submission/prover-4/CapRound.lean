import Submission.CapStats

/-! # Exact uniform cloud rounding

For centers with a saturated pair of concentric symmetric-difference balls,
the small balls are either equal or disjoint. Enumerating them gives uniform
clouds; keeping only full cells then gives a quotient whose entire blowup is
present. Edge losses are counted in oriented edges (twice the edge count).
-/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Cap713.Round

open Cap713.Stats

variable {n m t : ℕ}

/-- One coordinate of the Hamming distance between two adjacency rows. -/
private def diffAt (G : Graph n) (x y z : Fin n) : ℕ :=
  if G.Adj x z ↔ G.Adj y z then 0 else 1

private lemma sum_diffAt (G : Graph n) (x y : Fin n) :
    (∑ z, diffAt G x y z) = symmCount G x y := by
  have h (z : Fin n) : diffAt G x y z =
      (if z ∈ G.neighborFinset x \ G.neighborFinset y then 1 else 0) +
      (if z ∈ G.neighborFinset y \ G.neighborFinset x then 1 else 0) := by
    by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;>
      simp [diffAt, mem_sdiff, mem_neighborFinset, hx, hy]
  simp_rw [h]
  simp only [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul,
    Nat.cast_id, mul_one, symmCount]

lemma symmCount_comm (G : Graph n) (x y : Fin n) : symmCount G x y = symmCount G y x :=
  Nat.add_comm _ _

lemma symmCount_triangle (G : Graph n) (x y z : Fin n) :
    symmCount G x z ≤ symmCount G x y + symmCount G y z := by
  simp only [← sum_diffAt, ← sum_add_distrib]
  refine sum_le_sum fun w _ ↦ ?_
  by_cases hx : G.Adj x w <;> by_cases hy : G.Adj y w <;> by_cases hz : G.Adj z w <;>
    simp [diffAt, hx, hy, hz]

/-- Closed ball for the *unnormalized* symmetric-difference distance of rows. -/
def ball (G : Graph n) (r : ℝ) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun y ↦ (symmCount G x y : ℝ) ≤ r

@[simp] lemma mem_ball (G : Graph n) (r : ℝ) (x y : Fin n) :
    y ∈ ball G r x ↔ (symmCount G x y : ℝ) ≤ r := by simp [ball]

lemma self_mem_ball (G : Graph n) {r : ℝ} (hr : 0 ≤ r) (x : Fin n) : x ∈ ball G r x := by
  simpa [symmCount] using hr

private lemma two_steps (G : Graph n) {r : ℝ} {x y z : Fin n}
    (hxy : y ∈ ball G r x) (hyz : z ∈ ball G r y) : z ∈ ball G (2*r) x := by
  have h : (symmCount G x z : ℝ) ≤ (symmCount G x y : ℝ) + symmCount G y z := by
    exact_mod_cast symmCount_triangle G x y z
  rw [mem_ball] at *
  linarith

/-- The distinct balls of good centers form a packing. `c i` designates a
center in the `i`th cloud, and the image of the packing covers all of `S`. -/
theorem exists_cloud_packing (G : Graph n) (S : Finset (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (hsmall : ∀ x ∈ S, t ≤ (ball G r x).card)
    (hlarge : ∀ x ∈ S, (ball G (2*r) x).card ≤ t) :
    ∃ (m : ℕ) (f : Fin m × Fin t ↪ Fin n) (c : Fin m → Fin t),
      (∀ x ∈ S, ∃ p, f p = x) ∧
      ∀ i a, (symmCount G (f (i,a)) (f (i,c i)) : ℝ) ≤ r := by
  have hsub (x : Fin n) : ball G r x ⊆ ball G (2*r) x := by
    intro y hy
    rw [mem_ball] at *
    linarith
  have heq (x) (hx : x ∈ S) : ball G r x = ball G (2*r) x :=
    eq_of_subset_of_card_le (hsub x) ((hlarge x hx).trans (hsmall x hx))
  have hcard (x) (hx : x ∈ S) : (ball G r x).card = t :=
    le_antisymm ((card_le_card (hsub x)).trans (hlarge x hx)) (hsmall x hx)
  have hsame {x y z} (hx : x ∈ S) (hy : y ∈ S) (hzx : z ∈ ball G r x)
      (hzy : z ∈ ball G r y) : ball G r x = ball G r y := by
    have hzy' : y ∈ ball G r z := by
      simpa only [mem_ball, symmCount_comm G z y] using hzy
    have hyx : y ∈ ball G r x := (heq x hx) ▸ two_steps G hzx hzy'
    refine (eq_of_subset_of_card_le (s := ball G r y) (t := ball G r x) ?_ ?_).symm
    · intro w hw
      rw [heq x hx]
      exact two_steps G hyx hw
    · rw [hcard x hx, hcard y hy]
  let B := S.image (ball G r)
  let E : Fin B.card ≃ ↥B := (Fintype.equivFinOfCardEq (by simp)).symm
  let T (i : Fin B.card) : Finset (Fin n) := E i
  have hT (i : Fin B.card) : ∃ x ∈ S, ball G r x = T i := mem_image.mp (E i).property
  choose x hx hTx using hT
  let e (i : Fin B.card) : Fin t ≃ ↥(T i) :=
    ((T i).orderIsoOfFin (by rw [← hTx i, hcard _ (hx i)])).toEquiv
  let F (p : Fin B.card × Fin t) : Fin n := (e p.1 p.2).val
  have hF (i) (a) : F (i,a) ∈ ball G r (x i) := hTx i ▸ (e i a).property
  have hinj : Function.Injective F := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have h' : T i = T j := by
      rw [← hTx i, ← hTx j]
      exact hsame (hx i) (hx j) (hF i a) (h ▸ hF j b)
    have hij : i = j := E.injective (Subtype.ext h')
    subst j
    have hab : a = b := (e i).injective (Subtype.ext h)
    exact hab ▸ rfl
  have hcenter (i) : x i ∈ T i := hTx i ▸ self_mem_ball G hr (x i)
  let c (i : Fin B.card) := (e i).symm ⟨x i, hcenter i⟩
  have hc (i) : F (i,c i) = x i := congrArg Subtype.val ((e i).apply_symm_apply _)
  refine ⟨B.card, ⟨F, hinj⟩, c, ?_, ?_⟩
  · intro y hy
    have hyB : ball G r y ∈ B := mem_image_of_mem _ hy
    let i := E.symm ⟨ball G r y, hyB⟩
    have hi : T i = ball G r y := congrArg Subtype.val (E.apply_symm_apply _)
    have hyT : y ∈ T i := hi ▸ self_mem_ball G hr y
    refine ⟨(i, (e i).symm ⟨y, hyT⟩), ?_⟩
    exact congrArg Subtype.val ((e i).apply_symm_apply _)
  · intro i a
    change (symmCount G (F (i,a)) (F (i,c i)) : ℝ) ≤ r
    rw [hc, symmCount_comm]
    exact (mem_ball ..).mp (hF i a)

/-- Indicator of an oriented edge. -/
def edgeBit (G : Graph n) (x y : Fin n) : ℕ := if G.Adj x y then 1 else 0

private lemma sum_edgeBit (G : Graph n) (x : Fin n) : (∑ y, edgeBit G x y) = G.degree x := by
  calc
    _ = ∑ y, if y ∈ G.neighborFinset x then (1 : ℕ) else 0 := by simp [edgeBit]
    _ = G.degree x := by rw [sum_ite_mem, univ_inter]; simp

/-- Oriented edges whose two endpoints both belong to the injection's image. -/
def coveredArcs {α : Type*} [Fintype α] (G : Graph n) (f : α ↪ Fin n) : ℕ :=
  ∑ p, ∑ q, edgeBit G (f p) (f q)

/-- In deleting the vertices outside the image one loses at most twice the
sum of degrees outside any good set covered by the image. -/
theorem uncovered_loss {α : Type*} [Fintype α] (G : Graph n) (S : Finset (Fin n))
    (f : α ↪ Fin n) (hcover : ∀ x ∈ S, ∃ p, f p = x) :
    2 * G.edgeFinset.card ≤ coveredArcs G f + 2 * ∑ x ∈ Sᶜ, G.degree x := by
  let C := univ.map f
  have hSC : S ⊆ C := by
    intro x hx
    obtain ⟨p, hp⟩ := hcover x hx
    exact mem_map.mpr ⟨p, mem_univ _, hp⟩
  have hout : ∑ x ∈ Cᶜ, G.degree x ≤ ∑ x ∈ Sᶜ, G.degree x :=
    sum_le_sum_of_subset (compl_subset_compl.mpr hSC)
  have hdeg (x) : G.degree x = (∑ y ∈ C, edgeBit G x y) + ∑ y ∈ Cᶜ, edgeBit G x y := by
    rw [sum_add_sum_compl, sum_edgeBit]
  have hcross : (∑ x ∈ C, ∑ y ∈ Cᶜ, edgeBit G x y) ≤ ∑ y ∈ Cᶜ, G.degree y := by
    rw [sum_comm]
    refine sum_le_sum fun y _ ↦ ?_
    simp_rw [edgeBit, G.adj_comm _ y]
    exact (sum_le_sum_of_subset (f := edgeBit G y) (subset_univ C)).trans_eq (sum_edgeBit G y)
  have hinside : (∑ x ∈ C, ∑ y ∈ C, edgeBit G x y) = coveredArcs G f := by
    simp [C, coveredArcs, sum_map]
  calc
    2 * G.edgeFinset.card = (∑ x ∈ C, G.degree x) + ∑ x ∈ Cᶜ, G.degree x := by
      rw [sum_add_sum_compl, G.sum_degrees_eq_twice_card_edges]
    _ = coveredArcs G f + (∑ x ∈ C, ∑ y ∈ Cᶜ, edgeBit G x y) + ∑ x ∈ Cᶜ, G.degree x := by
      rw [sum_congr rfl (fun x (_ : x ∈ C) ↦ hdeg x), sum_add_distrib, hinside]
    _ ≤ _ := by omega

/-- The quotient retains exactly the full cells. No diagonal cell is full,
since the clouds are nonempty and the original graph is loopless. -/
def fullQuotient (ht : 0 < t) (G : Graph n) (f : Fin m × Fin t ↪ Fin n) : Graph m where
  Adj i j := ∀ a b : Fin t, G.Adj (f (i,a)) (f (j,b))
  symm := ⟨fun _ _ h a b ↦ (h b a).symm⟩
  loopless := ⟨fun _ h ↦ G.irrefl (h ⟨0,ht⟩ ⟨0,ht⟩)⟩

@[simp] lemma fullQuotient_adj (ht : 0 < t) (G : Graph n) (f : Fin m × Fin t ↪ Fin n)
    (i j : Fin m) : (fullQuotient ht G f).Adj i j ↔ ∀ a b, G.Adj (f (i,a)) (f (j,b)) := Iff.rfl

/-- Sum of the discrepancies from the anchored row, restricted to this cell. -/
private def rowErrors (G : Graph n) (f : Fin m × Fin t ↪ Fin n) (c : Fin m → Fin t)
    (i j : Fin m) : ℕ := ∑ a, ∑ b, diffAt G (f (i,a)) (f (i,c i)) (f (j,b))

private lemma row_fixed {G : Graph n} {f : Fin m × Fin t ↪ Fin n} {c : Fin m → Fin t}
    {i j : Fin m} (h : rowErrors G f c i j = 0) (a b : Fin t) :
    G.Adj (f (i,a)) (f (j,b)) ↔ G.Adj (f (i,c i)) (f (j,b)) := by
  simp only [rowErrors, sum_eq_zero_iff, mem_univ, forall_true_left] at h
  have hz := h a b
  by_contra he
  simp [diffAt, he] at hz

/-- A nonfull cell containing any edge has a discrepancy on the row or the
column leg of the comparison with its anchor entry. Such a cell costs at
most `t²` oriented edges, including when it is a diagonal cell. -/
private lemma cell_bound (ht : 0 < t) (G : Graph n) (f : Fin m × Fin t ↪ Fin n)
    (c : Fin m → Fin t) (i j : Fin m) :
    (∑ a : Fin t, ∑ b : Fin t, edgeBit G (f (i,a)) (f (j,b))) ≤
      t^2 * (edgeBit (fullQuotient ht G f) i j + rowErrors G f c i j + rowErrors G f c j i) := by
  let Y := fullQuotient ht G f
  let k := edgeBit Y i j + rowErrors G f c i j + rowErrors G f c j i
  have hpoint (a b : Fin t) : edgeBit G (f (i,a)) (f (j,b)) ≤ k := by
    by_cases hab : G.Adj (f (i,a)) (f (j,b))
    · rw [edgeBit, if_pos hab]
      by_contra! hk
      change edgeBit Y i j + rowErrors G f c i j + rowErrors G f c j i < 1 at hk
      have h₁ : rowErrors G f c i j = 0 := by omega
      have h₂ : rowErrors G f c j i = 0 := by omega
      have hconst (u v : Fin t) : G.Adj (f (i,u)) (f (j,v)) ↔ G.Adj (f (i,c i)) (f (j,c j)) :=
        (row_fixed h₁ u v).trans ((G.adj_comm ..).trans ((row_fixed h₂ v (c i)).trans (G.adj_comm ..)))
      have hfull : Y.Adj i j := fun u v ↦ (hconst u v).mpr ((hconst a b).mp hab)
      have : edgeBit Y i j = 1 := if_pos hfull
      omega
    · simp [edgeBit, hab]
  calc
    _ ≤ ∑ _a : Fin t, ∑ _b : Fin t, k := sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ hpoint a b
    _ = t^2 * k := by simp [pow_two, mul_assoc]

private lemma sum_rowErrors_le (G : Graph n) (f : Fin m × Fin t ↪ Fin n) (c : Fin m → Fin t) :
    (∑ i, ∑ j, rowErrors G f c i j) ≤ ∑ i, ∑ a, symmCount G (f (i,a)) (f (i,c i)) := by
  refine sum_le_sum fun i _ ↦ ?_
  unfold rowErrors
  rw [sum_comm]
  refine sum_le_sum fun a _ ↦ ?_
  let w := diffAt G (f (i,a)) (f (i,c i))
  calc
    _ = ∑ p : Fin m × Fin t, w (f p) := (Fintype.sum_prod_type _).symm
    _ = ∑ z ∈ univ.map f, w z := (sum_map _ _ _).symm
    _ ≤ ∑ z, w z := sum_le_sum_of_subset (subset_univ _)
    _ = _ := sum_diffAt ..

/-- Deterministic ordered-edge bound at any packing with designated anchors.
The uncovered edges are *not* included on the left side of this bound. -/
theorem coveredArcs_le_full (ht : 0 < t) (G : Graph n) (f : Fin m × Fin t ↪ Fin n)
    (c : Fin m → Fin t) :
    coveredArcs G f ≤ 2 * t^2 * (fullQuotient ht G f).edgeFinset.card +
      2 * t^2 * ∑ i, ∑ a, symmCount G (f (i,a)) (f (i,c i)) := by
  let Y := fullQuotient ht G f
  let d := rowErrors G f c
  let R := ∑ i, ∑ a, symmCount G (f (i,a)) (f (i,c i))
  have hd : (∑ i, ∑ j, d i j) ≤ R := sum_rowErrors_le G f c
  have hd' : (∑ i, ∑ j, d j i) ≤ R := sum_comm.trans_le hd
  calc
    _ = ∑ i, ∑ j, ∑ a, ∑ b, edgeBit G (f (i,a)) (f (j,b)) := by
      simp only [coveredArcs, Fintype.sum_prod_type]
      exact sum_congr rfl (fun _ _ ↦ sum_comm)
    _ ≤ ∑ i, ∑ j, t^2 * (edgeBit Y i j + d i j + d j i) :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ cell_bound ht G f c i j
    _ = t^2 * (2 * Y.edgeFinset.card + (∑ i, ∑ j, d i j) + ∑ i, ∑ j, d j i) := by
      simp only [← mul_sum, sum_add_distrib, sum_edgeBit, sum_degrees_eq_twice_card_edges]
    _ ≤ t^2 * (2 * Y.edgeFinset.card + R + R) := by gcongr
    _ = _ := by dsimp only [Y, R]; ring

/-- Exact cloud rounding from the two saturated ball bounds. The blowup of `Y`
is literally a subgraph under `f`. The cell error is `2 t² ρ n D` in oriented
edges, with `D = diam t n`, in addition to the uncovered-vertex error. There
is no assumption on the size of `S` or on the order of the graph. -/
theorem exact_cloud_rounding (ht : 0 < t) (G : Graph n) (S : Finset (Fin n))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hsmall : ∀ x ∈ S, t ≤ (ball G (ρ * diam t n) x).card)
    (hlarge : ∀ x ∈ S, (ball G (2 * ρ * diam t n) x).card ≤ t) :
    ∃ (m : ℕ) (Y : Graph m) (f : Fin m × Fin t ↪ Fin n),
      (∀ i j, Y.Adj i j ↔ ∀ a b, G.Adj (f (i,a)) (f (j,b))) ∧
      (∀ x ∈ S, ∃ p, f p = x) ∧ m * t ≤ n ∧ S.card ≤ m * t ∧
      (∀ i a b, (symmCount G (f (i,a)) (f (i,b)) : ℝ) ≤ 2 * ρ * diam t n) ∧
      2 * (G.edgeFinset.card : ℝ) ≤ 2 * (t : ℝ)^2 * Y.edgeFinset.card +
        2 * (t : ℝ)^2 * ρ * n * diam t n + 2 * ∑ x ∈ Sᶜ, (G.degree x : ℝ) := by
  have hr : 0 ≤ ρ * diam t n := mul_nonneg hρ (Real.sqrt_nonneg _)
  obtain ⟨m, f, c, hcover, hc⟩ := exists_cloud_packing G S hr hsmall
    (by simpa only [mul_assoc] using hlarge)
  let Y := fullQuotient ht G f
  have hmn : m * t ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
  have hS : S ⊆ univ.map f := by
    intro x hx
    obtain ⟨p, hp⟩ := hcover x hx
    exact mem_map.mpr ⟨p, mem_univ _, hp⟩
  refine ⟨m, Y, f, fun _ _ ↦ Iff.rfl, hcover, hmn, ?_, ?_, ?_⟩
  · simpa using card_le_card hS
  · intro i a b
    have h : (symmCount G (f (i,a)) (f (i,b)) : ℝ) ≤
        (symmCount G (f (i,a)) (f (i,c i)) : ℝ) + symmCount G (f (i,c i)) (f (i,b)) := by
      exact_mod_cast symmCount_triangle G _ (f (i,c i)) _
    rw [symmCount_comm G (f (i,c i)) (f (i,b))] at h
    linarith [hc i a, hc i b]
  · have hm : (m : ℝ) * t ≤ n := by exact_mod_cast hmn
    have hR : (∑ i, ∑ a, (symmCount G (f (i,a)) (f (i,c i)) : ℝ)) ≤
        (n : ℝ) * (ρ * diam t n) := calc
      _ ≤ ∑ _i : Fin m, ∑ _a : Fin t, ρ * diam t n :=
        sum_le_sum fun i _ ↦ sum_le_sum fun a _ ↦ hc i a
      _ = ((m : ℝ) * t) * (ρ * diam t n) := by simp [nsmul_eq_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hm hr
    have hnat := (uncovered_loss G S f hcover).trans
      (Nat.add_le_add_right (coveredArcs_le_full ht G f c) _)
    calc
      _ ≤ 2 * (t : ℝ)^2 * Y.edgeFinset.card +
          2 * (t : ℝ)^2 * (∑ i, ∑ a, (symmCount G (f (i,a)) (f (i,c i)) : ℝ)) +
          2 * ∑ x ∈ Sᶜ, (G.degree x : ℝ) := by exact_mod_cast hnat
      _ ≤ 2 * (t : ℝ)^2 * Y.edgeFinset.card + 2 * (t : ℝ)^2 * (n * (ρ * diam t n)) +
          2 * ∑ x ∈ Sᶜ, (G.degree x : ℝ) := by gcongr
      _ = _ := by ring

end Cap713.Round
