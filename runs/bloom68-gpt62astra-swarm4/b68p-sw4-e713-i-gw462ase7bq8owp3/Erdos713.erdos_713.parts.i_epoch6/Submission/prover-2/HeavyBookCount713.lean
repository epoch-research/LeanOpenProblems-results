import Submission.HeavyBase713
import Submission.HeavySkeleton713
import Submission.HeavyCount713

/-! Finite BookFree codegree estimates. The basic estimate is rowwise, before any
averaging over vertices, and so controls both the total high-weight and the
maximum degree of the later auxiliary graph. -/
namespace HeavyTag713
open SimpleGraph Finset Core
open scoped Classical
variable {V : Type*} [Fintype V]

abbrev bookCut (M : ℕ) := 2*M + 5

@[simp] theorem cn_self_eq_degree (G : SimpleGraph V) (x : V) : cn G x x = G.degree x := by
  simp [cn]

theorem cn_symm (G : SimpleGraph V) (x z : V) : cn G x z = cn G z x := by
  simp only [cn, inter_comm]

theorem cn_eq_wedges (G : SimpleGraph V) (x z : V) :
    cn G x z = ∑ y, bit (G.Adj x y) * bit (G.Adj y z) := by
  classical
  rw [cn, ← sum_bit_mem]
  apply sum_congr rfl; intro y _
  simp only [mem_inter, mem_neighborFinset,bit_and,G.adj_comm (u := z) (v := y)]

/-- Ordered wedge double-count, with an arbitrary restriction on the second endpoint. -/
theorem cn_row_count (G : SimpleGraph V) (x : V) (P : V → Prop) :
    (∑ z, if P z then cn G x z else 0) =
      ∑ y, bit (G.Adj x y) * (univ.filter fun z => P z ∧ G.Adj y z).card := by
  classical
  calc
    _ = ∑ z, ∑ y, bit (G.Adj x y) * bit (P z ∧ G.Adj y z) := by
      apply sum_congr rfl; intro z _
      by_cases h : P z <;> simp [h,cn_eq_wedges]
    _ = _ := by
      rw [sum_comm]; simp only [← mul_sum,sum_bit]
      congr! 7

/-- At an actual directed edge fewer than `M` distinct opposite vertices can
have large codegree. All `2M` internal labels in the contradiction are distinct. -/
theorem high_neighbors_lt (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M)
    {x y : V} (hxy : G.Adj x y) :
    (univ.filter fun z => (x ≠ z ∧ bookCut M ≤ cn G x z) ∧ G.Adj y z).card < M := by
  classical
  let T := univ.filter fun z => (x ≠ z ∧ bookCut M ≤ cn G x z) ∧ G.Adj y z
  by_contra! h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin M) ≤ Fintype.card (↥T) by simpa only [Fintype.card_fin,Fintype.card_coe] using h)
  let v (i : Fin M) : V := e i
  have vi : Function.Injective v := Subtype.val_injective.comp e.injective
  have hv (i : Fin M) : (x ≠ v i ∧ bookCut M ≤ cn G x (v i)) ∧ G.Adj y (v i) :=
    (mem_filter.mp (e i).2).2
  let S := insert y (univ.image v)
  have hS : S.card ≤ 1 + M := (card_insert_le ..).trans (by
    have := card_image_le (s := (univ : Finset (Fin M))) (f := v)
    simp only [card_univ,Fintype.card_fin] at this; omega)
  let : Nonempty V := ⟨x⟩
  obtain ⟨u,ui,ud,hu⟩ := chooseFresh S (fun i => G.neighborFinset x ∩ G.neighborFinset (v i)) (by
    intro i
    have h' := (hv i).1.2
    change 2*M+5 ≤ _ at h'
    change S.card + Fintype.card (Fin M) < cn G x (v i)
    rw [Fintype.card_fin]; omega)
  have uv (i j : Fin M) : u i ≠ v j := fun h' => ud i (h' ▸ mem_insert_of_mem (mem_image_of_mem _ (mem_univ j)))
  have uy (i : Fin M) : u i ≠ y := fun h' => ud i (h' ▸ mem_insert_self ..)
  apply hf hxy
  refine ⟨u,v,ui.sumElim vi uv,fun i => ?_⟩
  obtain ⟨hx,hz⟩ := mem_inter.mp (hu i)
  have xa := (G.mem_neighborFinset ..).mp hx
  have va := (G.mem_neighborFinset ..).mp hz
  exact ⟨xa.ne.symm,uy i,(hv i).1.1.symm,(hv i).2.ne.symm,xa,va.symm,(hv i).2.symm⟩

/-- Rowwise version: the high-codegree budget is `M` times the actual degree of `x`. -/
theorem highRow_le (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M) (x : V) :
    (∑ z, if x ≠ z ∧ bookCut M ≤ cn G x z then cn G x z else 0) ≤ M * G.degree x := by
  classical
  calc
    _ = ∑ y, bit (G.Adj x y) * (univ.filter fun z => (x ≠ z ∧ bookCut M ≤ cn G x z) ∧ G.Adj y z).card := by
      convert! cn_row_count G x (fun z => x ≠ z ∧ bookCut M ≤ cn G x z) using 8
    _ ≤ ∑ y, bit (G.Adj x y) * M := by
      apply sum_le_sum; intro y _
      by_cases h : G.Adj x y
      · simpa only [bit,if_pos h,one_mul] using (high_neighbors_lt G M hf h).le
      · simp [bit,h]
    _ = _ := by rw [← sum_mul, bit_degree, mul_comm]

/-- Total over ORDERED distinct high pairs, with each pair carrying its full codegree. -/
theorem highWeight_le (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M) :
    (∑ x, ∑ z, if x ≠ z ∧ 2*M+5 ≤ cn G x z then cn G x z else 0) ≤ 2*M*G.edgeFinset.card := calc
  _ ≤ ∑ x, M * G.degree x := sum_le_sum fun x _ => highRow_le G M hf x
  _ = _ := by rw [← mul_sum,sum_degrees_eq_twice_card_edges]; ring

/-- Literal `Fin n` form, including its concrete decidable equality in the displayed sum. -/
theorem highWeight_le_fin {n : ℕ} (G : SimpleGraph (Fin n)) (M : ℕ) (hf : BookFree G M) :
    (∑ x, ∑ z, if x ≠ z ∧ 2*M+5 ≤ cn G x z then cn G x z else 0) ≤ 2*M*G.edgeFinset.card := by
  convert! highWeight_le G M hf using 7

/-- Equivalent product-type / filtered-sum form for counting walks. -/
theorem high_pair_weight_le (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M) :
    (∑ a ∈ univ.filter (fun p : V × V => p.1 ≠ p.2 ∧ 2*M+5 ≤ cn G p.1 p.2), cn G a.1 a.2) ≤
      2*M*G.edgeFinset.card := by
  rw [sum_filter,Fintype.sum_prod_type]; exact highWeight_le G M hf

/-- Count all length-two walks, including returns exactly once per oriented incident edge. -/
theorem sum_cn_eq_sum_degree_sq (G : SimpleGraph V) :
    (∑ x, ∑ z, cn G x z) = ∑ x, G.degree x ^ 2 := by
  calc
    _ = ∑ x, ∑ y, bit (G.Adj x y) * G.degree y := by
      apply sum_congr rfl; intro x _
      simpa only [if_true,true_and,← neighborFinset_eq_filter,card_neighborFinset_eq_degree] using
        cn_row_count G x fun _ => True
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro y _
      simp only [← sum_mul, G.adj_comm (v := y),bit_degree,sq]

/-- Explicit second-moment bound, retaining the sharper linear-in-edges error. -/
theorem bookFree_moment (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M) :
    (∑ x, G.degree x ^ 2) ≤ bookCut M * (Fintype.card V)^2 + (M+1)*(2*G.edgeFinset.card) := by
  classical
  have row (x : V) : (∑ z, cn G x z) ≤ bookCut M * Fintype.card V + (M+1)*G.degree x := by
    have h₀ : (∑ z, cn G x z) ≤ ∑ z, (bookCut M +
        (if x ≠ z ∧ bookCut M ≤ cn G x z then cn G x z else 0) +
        (if z = x then G.degree x else 0)) := by
      apply sum_le_sum; intro z _
      by_cases h : z = x
      · simp [h]
      · by_cases hl : bookCut M ≤ cn G x z <;> simp [h,Ne.symm h,hl]; omega
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,
      sum_ite_eq',mem_univ,if_true] at h₀
    have h₁ := highRow_le G M hf x
    exact h₀.trans ((Nat.add_le_add_right (Nat.add_le_add_left h₁ _) _).trans_eq (by ring))
  calc
    _ = ∑ x, ∑ z, cn G x z := (sum_cn_eq_sum_degree_sq G).symm
    _ ≤ ∑ x, (bookCut M * Fintype.card V + (M+1)*G.degree x) := sum_le_sum fun x _ => row x
    _ = _ := by rw [sum_add_distrib,← mul_sum (a := M+1),sum_degrees_eq_twice_card_edges]; simp; ring

/-- A homogeneous bound on the second moment, for use in the deletion tail. -/
theorem bookFree_moment_uniform (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M) :
    (∑ x, G.degree x ^ 2) ≤ (3*M+6) * (Fintype.card V)^2 := by
  have he : 2*G.edgeFinset.card ≤ (Fintype.card V)^2 := calc
    _ = ∑ x, G.degree x := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _x : V, Fintype.card V := sum_le_sum fun x _ => by
      simpa only [← card_neighborFinset_eq_degree] using card_le_univ (G.neighborFinset x)
    _ = _ := by simp [sq]
  calc
    _ ≤ _ := bookFree_moment G M hf
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _
    _ = _ := by unfold bookCut; ring

/-- The explicit base edge bound, including its `O(√M)` coefficient. -/
theorem bookFree_twice_edges (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M) :
    (2 : ℝ)*G.edgeFinset.card ≤ Real.sqrt (3*(M : ℝ)+6) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V) := by
  classical
  let n : ℝ := Fintype.card V
  have hmoment : (∑ x, (G.degree x : ℝ)^2) ≤ (3*(M : ℝ)+6)*n^2 := by
    dsimp only [n]; exact_mod_cast bookFree_moment_uniform G M hf
  have hCS := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1 : ℝ)) (fun x => (G.degree x : ℝ))
  have hDE : (∑ x, (G.degree x : ℝ)) = (2 : ℝ)*G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,hDE] at hCS
  change ((2 : ℝ)*G.edgeFinset.card)^2 ≤ n * _ at hCS
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have bound := hCS.trans (mul_le_mul_of_nonneg_left hmoment hn)
  have heq : (Real.sqrt (3*(M : ℝ)+6)*n*Real.sqrt n)^2 = n*((3*(M : ℝ)+6)*n^2) := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt (by positivity)]; ring
  rw [← heq] at bound
  exact le_of_sq_le_sq bound (by positivity)

/-- If the additive `O_M(n)` is kept, the leading coefficient of `2e` can be
sharpened to `√(2M+5)` as in the square-book reduction. -/
theorem bookFree_twice_edges_sharp (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M) :
    (2 : ℝ)*G.edgeFinset.card ≤ Real.sqrt (bookCut M)*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V) +
      ((M : ℝ)+1)*(Fintype.card V : ℝ) := by
  let n : ℝ := Fintype.card V
  let E : ℝ := 2*G.edgeFinset.card
  let a := Real.sqrt (bookCut M)*n*Real.sqrt n
  let b := ((M : ℝ)+1)*n
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have he : (∑ x, (G.degree x : ℝ)) = E := by dsimp only [E]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hm : (∑ x, (G.degree x : ℝ)^2) ≤ (bookCut M : ℝ)*n^2 + ((M : ℝ)+1)*E := by
    dsimp only [n,E]; exact_mod_cast bookFree_moment G M hf
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => (1 : ℝ)) (fun x => (G.degree x : ℝ))
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,he] at cs
  have bound := cs.trans (mul_le_mul_of_nonneg_left hm hn)
  have a2 : a^2 = (bookCut M : ℝ)*n^3 := by
    dsimp only [a]; rw [mul_pow,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  change E ≤ a+b
  by_contra! h
  have prod : a*a < E*(E-b) :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (show a ≤ E by linarith) (show a < E-b by linarith) ha (by linarith)
  dsimp only [b] at prod
  nlinarith only [prod,bound,a2]

end HeavyTag713
