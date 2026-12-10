import Submission.E713.PackCore

/-! # A uniform little-o estimate for the second codegree moment

The diagonal is included: `Fan.w G a a` is the degree. A fixed-size subset
of one neighborhood cannot have a whole side of a biclique as witnesses.
Counting those subsets bounds the number of high-overlap partners per row.
-/
namespace E713.Pack.Transport
open SimpleGraph Finset Gadget Fan
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- In an H-free graph a set of `card HV` vertices has at most that many
common neighbors. The two sides live in the same vertex type. -/
private theorem common_cap (hf : H.Free G) (S : Finset V) (hs : Fintype.card HV ≤ S.card) :
    (univ.filter fun b => S ⊆ N G b).card ≤ Fintype.card HV := by
  classical
  by_contra! h
  obtain ⟨f,hf'⟩ := Function.Embedding.exists_of_card_le_finset hs
  obtain ⟨g,hg⟩ := Function.Embedding.exists_of_card_le_finset h.le
  have edge (x y : HV) : G.Adj (g x) (f y) :=
    (G.mem_neighborFinset ..).mp ((mem_filter.mp (hg ⟨x,rfl⟩)).2 (hf' ⟨y,rfl⟩))
  let lab (x : HV) := if color x = 0 then f x else g x
  apply hf
  exact ⟨⟨⟨lab,by
    intro x y e
    have hn : color x ≠ color y := e.elim Step.color_ne (fun s => s.color_ne.symm)
    dsimp only [lab]; split_ifs with hx hy hy
    · exact (hn (hx.trans hy.symm)).elim
    · exact (edge y x).symm
    · exact edge x y
    · have := (color x).isLt; have := (color y).isLt
      exact (hn (by omega)).elim⟩,by
    intro x y he
    change lab x = lab y at he
    dsimp only [lab] at he; split_ifs at he with hx hy hy
    · exact f.injective he
    · exact ((edge y x).ne he.symm).elim
    · exact ((edge x y).ne he).elim
    · exact g.injective he⟩⟩

private theorem choose_sum {j : ℕ}
    (cap : ∀ S : Finset V, j ≤ S.card → (univ.filter fun b => S ⊆ N G b).card ≤ j) (a : V) :
    (∑ b, (w G a b).choose j) ≤ (G.degree a).choose j * j := by
  classical
  let S := (N G a).powersetCard j
  have eqn (b : V) : S.filter (· ⊆ N G b) = (common G a b).powersetCard j := by
    ext t; simp [S,common, subset_inter_iff]; tauto
  calc
    _ = ∑ b, (S.filter fun t => t ⊆ N G b).card := sum_congr rfl fun b _ => by rw [eqn,card_powersetCard]
    _ = ∑ t ∈ S, (univ.filter fun b => t ⊆ N G b).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _ ∈ S, j := sum_le_sum fun t ht => cap t (mem_powersetCard.mp ht).2.ge
    _ = _ := by simp [S]

/-- Every row has boundedly many partners with `R ≤ M*w`, uniformly once
`R` is large enough. Kept in integer arithmetic to avoid rounding a cutoff. -/
private theorem heavy_count {R K M j : ℕ} (win : Window G R K) (hM : 0 < M)
    (hR : 0 < R) (hr : 2*M*j ≤ R)
    (cap : ∀ S : Finset V, j ≤ S.card → (univ.filter fun b => S ⊆ N G b).card ≤ j) (a : V) :
    (univ.filter fun b => R ≤ M*w G a b).card ≤ (2*M)^j * j.factorial * K^j * j := by
  classical
  let S := univ.filter fun b => R ≤ M*w G a b
  have low (b : V) (hb : b ∈ S) : R^j ≤ (2*M)^j * j.factorial * (w G a b).choose j := by
    let v := w G a b
    have hv : R ≤ M*v := (mem_filter.mp hb).2
    have hj : 2*j ≤ v := Nat.le_of_mul_le_mul_left (by nlinarith only [hr,hv]) hM
    have hsub : v ≤ 2*(v+1-j) := by omega
    calc
      _ ≤ (2*M*(v+1-j))^j := Nat.pow_le_pow_left (by nlinarith only [hv,Nat.mul_le_mul_left M hsub]) _
      _ ≤ (2*M)^j * (v.descFactorial j) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial ..)
      _ = _ := by rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]
  have upper := (sum_le_sum_of_subset (subset_univ S) (f := fun b => (w G a b).choose j)).trans (choose_sum cap a)
  have cn := (Nat.choose_le_pow (G.degree a) j).trans (Nat.pow_le_pow_left (win.max_deg a) j)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hR j)
  calc
    S.card * R^j ≤ (2*M)^j*j.factorial * ∑ b ∈ S, (w G a b).choose j := by
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] using sum_le_sum low
    _ ≤ (2*M)^j*j.factorial * ((K*R)^j * j) := Nat.mul_le_mul_left _ (upper.trans (Nat.mul_le_mul_right _ cn))
    _ = _ := by simp only [mul_pow]; ring

private theorem first_row {R K : ℕ} (win : Window G R K) (a : V) :
    (∑ b, w G a b) ≤ (K*R)^2 := by
  classical
  have eqn (b : V) : common G a b = (N G a).filter (G.Adj b) := by ext z; simp
  calc
    _ = ∑ b, ((N G a).filter (G.Adj b)).card := sum_congr rfl fun b _ => congrArg card (eqn b)
    _ = ∑ z ∈ N G a, (univ.filter fun b => G.Adj b z).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ ≤ ∑ _ ∈ N G a, K*R := by
      apply sum_le_sum; intro z _
      have he : (univ.filter fun b => G.Adj b z) = N G z := by ext b; simp [adj_comm]
      rw [he]; exact win.max_deg z
    _ ≤ _ := by simpa [sq] using Nat.mul_le_mul_right (K*R) (win.max_deg a)

noncomputable def moment (G : SimpleGraph V) := ∑ a, ∑ b, (w G a b)^2

/-- Uniform finite epsilon formulation of `∑ w² = o(R⁵)`. -/
theorem moment_small (K D : ℕ) : ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ (V : Type) [Fintype V]
    (G : SimpleGraph V), Window G R K → H.Free G → D * moment G ≤ R^5 := by
  let M := 2*D*(K+1)^2+1
  let j := Fintype.card HV
  let C := (2*M)^j * j.factorial * K^j * j
  refine ⟨1 + 2*M*j + M*C, ?_⟩
  intro R hR V _ G win hf
  classical
  have hM : 0 < M := Nat.succ_pos _
  have hR' : 0 < R := by omega
  have hc : M*C ≤ R := by omega
  have row (a : V) : M * (∑ b, (w G a b)^2) ≤ 2*R*(K*R)^2 := by
    let S := univ.filter fun b => R ≤ M*w G a b
    have cs : S.card ≤ C := heavy_count win hM hR' (by omega : 2*M*j ≤ R) (common_cap hf) a
    have pt (b : V) : M*(w G a b)^2 ≤ R*w G a b + if R ≤ M*w G a b then M*(K*R)^2 else 0 := by
      split_ifs with h
      · have hw : w G a b ≤ K*R := (card_le_card (inter_subset_left (s₂ := N G b))).trans (win.max_deg a)
        exact (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hw 2)).trans (Nat.le_add_left ..)
      · simp only [add_zero]; nlinarith only [Nat.mul_le_mul_right (w G a b) (le_of_not_ge h)]
    have e := sum_le_sum (s := univ) (fun b _ => pt b)
    simp only [sum_add_distrib,← sum_filter, sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at e
    change M * _ ≤ R * _ + S.card*(M*(K*R)^2) at e
    have ch : M*S.card ≤ R := (Nat.mul_le_mul_left M cs).trans hc
    nlinarith only [e,Nat.mul_le_mul_right ((K*R)^2) ch,Nat.mul_le_mul_left R (first_row win a)]
  have tot : M*moment G ≤ 2*K^2*R^5 := calc
    _ ≤ Fintype.card V * (2*R*(K*R)^2) := by
      simpa only [moment,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ,mul_left_comm,mul_comm,mul_assoc] using sum_le_sum (s := univ) (fun a _ => row a)
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_right (2*R*(K*R)^2) win.card_le]
  have hm : D*(2*K^2) ≤ M := by dsimp [M]; nlinarith [Nat.zero_le (D*K)]
  apply Nat.le_of_mul_le_mul_left _ hM
  nlinarith only [Nat.mul_le_mul_left D tot,Nat.mul_le_mul_right (R^5) hm]

end E713.Pack.Transport
