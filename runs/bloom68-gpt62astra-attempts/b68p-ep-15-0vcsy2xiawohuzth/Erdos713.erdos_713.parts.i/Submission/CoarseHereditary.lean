import Submission.SeqAPI

/-! # The hereditary edge bound

A nonflexible edge has few high-codegree continuations: otherwise two successive
choices outside its hitting set give a detour. In the pin-ready piece instead use
`highRoot`, with fixed reciprocal density two. Both estimates count wedges, with
no upper cutoff on codegrees and no bound on the original maximum degree.
-/
namespace E713
namespace Coarse
open Finset SimpleGraph Capture
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

lemma row_univ (G : SimpleGraph V) (x : V) : row G.Adj univ x = N G x := by
  ext y; simp [row]

lemma inc_univ (G : SimpleGraph V) : (pairs G.Adj univ univ).card = 2 * G.edgeFinset.card := by
  rw [card_pairs]; simp_rw [row_univ, card_neighborFinset_eq_degree]
  exact G.sum_degrees_eq_twice_card_edges

private def low (G : SimpleGraph V) (k : ℕ) (x y : V) : Prop := cg G x y < k

/-- Low endpoint pairs pay for at most `k` middle vertices per pair. -/
private lemma low_total (G : SimpleGraph V) (k : ℕ) :
    (∑ v, (pairs (low G k) (N G v) (N G v)).card) ≤ k*(Fintype.card V)^2 := by
  let S := pairs (low G k) univ univ
  have eq (v : V) : pairs (low G k) (N G v) (N G v) =
      S.filter (fun p => G.Adj p.1 v ∧ G.Adj p.2 v) := by
    ext ⟨x,y⟩; simp [S,pairs,G.adj_comm (v := v),and_comm]
  simp_rw [eq,card_filter]; rw [sum_comm]
  have h (p : V × V) (hp : p ∈ S) : (∑ v, if G.Adj p.1 v ∧ G.Adj p.2 v then 1 else 0) ≤ k := by
    rw [sum_boole]; have he : (univ.filter (fun v => G.Adj p.1 v ∧ G.Adj p.2 v)) = common G p.1 p.2 := by ext; simp
    rw [he,common_card]; exact ((mem_filter.mp hp).2 : low G k p.1 p.2).le
  apply (sum_le_sum h).trans
  simp only [sum_const,nsmul_eq_mul]; rw [mul_comm]
  exact Nat.mul_le_mul_left k (S.card_le_univ.trans_eq (by simp [sq]))

private lemma wedge_split (G : SimpleGraph V) (A : Finset V) (k : ℕ) :
    A.card^2 ≤ (pairs (High G k) A A).card + (pairs (low G k) A A).card + A.card := by
  have sub : A ×ˢ A ⊆ pairs (High G k) A A ∪ pairs (low G k) A A ∪ A.diag := by
    rintro ⟨x,y⟩ h; obtain ⟨hx,hy⟩ := mem_product.mp h
    by_cases he : x = y
    · exact mem_union_right _ (mem_diag.mpr ⟨hx,he⟩)
    by_cases hk : k ≤ cg G x y
    · apply mem_union_left; apply mem_union_left; simp only [pairs,mem_filter]; exact ⟨h,he,hk⟩
    · apply mem_union_left; apply mem_union_right; simp only [pairs,mem_filter]; exact ⟨h,lt_of_not_ge hk⟩
  simpa only [card_product,diag_card,sq] using (card_le_card sub).trans
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

private abbrev nonflex (G : SimpleGraph V) := G \ flexGraph G

private lemma nonflex_row (G : SimpleGraph V) (v x : V) (hx : x ∈ N (nonflex G) v) :
    (row (High (nonflex G) 1001) (N (nonflex G) v) x).card ≤ 1000 := by
  let B := nonflex G
  have e : B.Adj x v := (memN.mp hx).symm
  by_contra! many
  apply e.2
  refine ⟨e.1,?_⟩
  intro T hT
  obtain ⟨y,hy,nyt⟩ := exists_mem_notMem_of_card_lt_card (hT.trans_lt many)
  simp only [row,mem_filter] at hy
  obtain ⟨hyv,hxy⟩ := hy
  have room : T.card < (common B x y).card := by rw [common_card]; exact hT.trans_lt hxy.2
  obtain ⟨z,hz,nzt⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨ex,ey⟩ := memCommon.mp hz
  exact ⟨z,nzt,y,nyt,ex.1,ey.1.symm,(memN.mp hyv).1.symm⟩

private lemma nonflex_moment (G : SimpleGraph V) :
    ∑ v, ((N (nonflex G) v).card)^2 ≤ 2002*(Fintype.card V)^2 := by
  let B := nonflex G
  let n := Fintype.card V
  let l (v : V) := (pairs (low B 1001) (N B v) (N B v)).card
  have per (v : V) : (N B v).card^2 ≤ l v + 1001*n := by
    have hh : (pairs (High B 1001) (N B v) (N B v)).card ≤ (N B v).card*1000 := by
      rw [card_pairs]; exact (sum_le_sum (s := N B v) (fun x h => nonflex_row G v x h)).trans_eq (by simp only [sum_const,nsmul_eq_mul,Nat.cast_id])
    have h := wedge_split B (N B v) 1001
    have bd : (N B v).card ≤ n := card_le_univ _
    dsimp only [l]; omega
  have all := sum_le_sum (s := univ) (fun v _ => per v)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at all
  have mass : ∑ v, l v ≤ 1001*n^2 := low_total B 1001
  change _ ≤ (∑ v, l v) + n*(1001*n) at all
  nlinarith only [all,mass]

private def threshold := 1001 + 2*2*((8*2)^8)^2*(2000+1*4000^2)

private lemma clean_moment (G : SimpleGraph V) (free : H.Free G) :
    ∑ v, ((N (cleaned G) v).card)^2 ≤ (2*threshold+300)*(Fintype.card V)^2 := by
  let Γ := cleaned G
  let n := Fintype.card V
  let l (v : V) := (pairs (low Γ threshold) (N Γ v) (N Γ v)).card
  have per (v : V) : (N Γ v).card^2 ≤ 2*l v + 300*n := by
    let A := N Γ v
    change A.card^2 ≤ _
    have bd : A.card ≤ n := card_le_univ _
    by_cases sz : 300 ≤ A.card
    · by_cases ord : n ≤ A.card^2
      · have sparse : ¬ A.card^2 ≤ 2*(pairs (High Γ threshold) A A).card := fun dens =>
          free (highRoot (d := 2) (C := 1) A (cleaned_ready G) sz (by simpa using ord) dens (by unfold threshold; omega))
        have h := wedge_split Γ A threshold
        change A.card^2 ≤ _ + l v + A.card at h
        omega
      · omega
    · have h : A.card^2 ≤ 300*n := by rw [sq]; exact Nat.mul_le_mul (by omega) bd
      omega
  have all := sum_le_sum (s := univ) (fun v _ => per v)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at all
  have mass : ∑ v, l v ≤ threshold*n^2 := low_total Γ threshold
  change _ ≤ 2*(∑ v, l v) + 300*(n*n) at all
  nlinarith only [all,mass]

/-- Cauchy--Schwarz converts the wedge estimate into an oriented edge estimate. -/
private lemma inc_of_moment (G : SimpleGraph V) (c : ℕ)
    (hm : (∑ v, (N G v).card^2) ≤ c*(Fintype.card V)^2) :
    ((pairs G.Adj univ univ).card : ℝ) ≤ Real.sqrt c * size32 (Fintype.card V) := by
  let n := Fintype.card V
  have cs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => (N G v).card)
  rw [card_univ,Nat.cast_id] at cs
  have h : ((pairs G.Adj univ univ).card)^2 ≤ n*(c*n^2) := by
    simp only [card_pairs,row_univ]; exact cs.trans (Nat.mul_le_mul_left _ hm)
  have hr : ((pairs G.Adj univ univ).card : ℝ)^2 ≤ (n:ℝ)*((c:ℝ)*(n:ℝ)^2) := by exact_mod_cast h
  apply (Real.le_sqrt_of_sq_le hr).trans_eq
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  ring

/-- Flexible edges omitted by the one-round cleanup have a low-flex-degree endpoint. -/
private lemma split_edges (G : SimpleGraph V) :
    (pairs G.Adj univ univ).card ≤ (pairs (nonflex G).Adj univ univ).card +
      (pairs (cleaned G).Adj univ univ).card + 2000*Fintype.card V := by
  let F := flexGraph G
  let L := univ.filter (fun v => (N F v).card ≤ 1000)
  have bd : (pairs F.Adj L univ).card ≤ (Fintype.card V)*1000 := by
    simp only [card_pairs,row_univ]; apply (sum_le_sum (s := L) (g := fun _ => 1000) (fun v hv => (mem_filter.mp hv).2)).trans
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using Nat.mul_le_mul_right 1000 L.card_le_univ
  have bd' : (pairs F.Adj univ L).card ≤ (Fintype.card V)*1000 := by
    rw [card_pairs_swap (fun _ _ h => h.symm)]; exact bd
  have cov : pairs G.Adj univ univ ⊆
      (pairs (nonflex G).Adj univ univ ∪ pairs (cleaned G).Adj univ univ) ∪
      (pairs F.Adj L univ ∪ pairs F.Adj univ L) := by
    rintro ⟨x,y⟩ h
    have adj := (mem_filter.mp h).2
    simp only [pairs,L,mem_union,mem_filter,mem_product,mem_univ,true_and,and_true]
    by_cases f : F.Adj x y
    · by_cases hx : (N F x).card ≤ 1000
      · exact Or.inr (Or.inl ⟨hx,f⟩)
      · by_cases hy : (N F y).card ≤ 1000
        · exact Or.inr (Or.inr ⟨hy,f⟩)
        · exact Or.inl (Or.inr ⟨f,lt_of_not_ge hx,lt_of_not_ge hy⟩)
    · exact Or.inl (Or.inl ⟨adj,f⟩)
  have h := (card_le_card cov).trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
  omega

lemma order_le_size32 (n : ℕ) : (n : ℝ) ≤ size32 n := by
  rcases n with _|n
  · simp [size32]
  · have h : (1:ℝ) ≤ Real.sqrt (n+1 : ℕ) := (Real.one_le_sqrt).mpr (by norm_cast; omega)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((n+1:ℕ):ℝ))

end
end Coarse
open Finset SimpleGraph Capture Coarse
open scoped Classical
noncomputable section

/-- Absolute hereditary `O(n^(3/2))` bound, with the order including all isolates. -/
theorem hereditaryBound : HereditaryBound := by
  let c : ℕ := 2*threshold+300
  refine ⟨Real.sqrt 2002 + Real.sqrt c + 2000,by linarith [Real.sqrt_nonneg 2002, Real.sqrt_nonneg (c:ℝ)],?_⟩
  intro V _ G free
  have hb := inc_of_moment (nonflex G) 2002 (nonflex_moment G)
  have hc := inc_of_moment (cleaned G) c (clean_moment G free)
  have hs := split_edges G
  rw [inc_univ] at hs
  have hs' : (2:ℝ)*ec G ≤ ((pairs (nonflex G).Adj univ univ).card:ℝ) +
      ((pairs (cleaned G).Adj univ univ).card:ℝ) + 2000*(Fintype.card V:ℝ) := by exact_mod_cast hs
  have ho := order_le_size32 (Fintype.card V)
  have epos : 0 ≤ ec G := by positivity
  norm_num only [Nat.cast_ofNat] at hb
  linarith only [hb,hc,hs',ho,epos]

end
end E713
