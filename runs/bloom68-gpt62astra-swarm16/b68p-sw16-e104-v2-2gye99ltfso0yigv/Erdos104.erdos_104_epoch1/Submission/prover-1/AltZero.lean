import Submission.PowerCount
noncomputable section
namespace Erdos104.AltZero
open Set Function Filter MvPolynomial
attribute [local instance low] Classical.propDecidable
open scoped Topology
private theorem nested_preconnected {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]
    {K : ℕ → Set X} (hK : Antitone K) (hc : ∀ n, IsCompact (K n))
    (hh : ∀ n, IsPreconnected (K n)) : IsPreconnected (⋂ n, K n) := by
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter fun n => (hc n).isClosed)).2
  intro a b ha hb hab hd
  obtain ⟨u,v,hu,hv,hau,hbv,huv⟩ := normal_separation ha hb hd
  obtain ⟨n,hn⟩ := exists_subset_nhds_of_isCompact' (V := K)
    (fun i j => ⟨max i j,hK (le_max_left ..),hK (le_max_right ..)⟩) hc (fun n => (hc n).isClosed)
    (fun _ hx => (hu.union hv).mem_nhds ((union_subset_union hau hbv) (hab hx)))
  rcases (hh n).subset_or_subset hu hv huv hn with h | h
  · left; intro x hx; exact (hab hx).resolve_right fun xb => Set.disjoint_left.mp huv (h (mem_iInter.mp hx n)) (hbv xb)
  · right; intro x hx; exact (hab hx).resolve_left fun xa => Set.disjoint_left.mp huv (hau xa) (h (mem_iInter.mp hx n))
private theorem compact_comp {X : Type*} [TopologicalSpace X] {K : Set X} (h : IsCompact K) (x : X) :
    IsCompact (connectedComponentIn K x) := by
  by_cases hx : x ∈ K
  · rw [connectedComponentIn_eq_image hx]; let := isCompact_iff_compactSpace.mp h
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  · rw [connectedComponentIn_eq_empty hx]; exact isCompact_empty
private theorem compact_separation {X α : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X] [Fintype α]
    (x : α → X) {K : ℕ → Set X} (hK : Antitone K) (hcompact : ∀ n, IsCompact (K n))
    (L : Set X) (limit : (⋂ n, K n) ⊆ L) (hmem : ∀ i n, x i ∈ K n)
    (hsep : Injective fun i => connectedComponentIn L (x i)) :
    ∃ n, Injective fun i => connectedComponentIn (K n) (x i) := by
  have one (i j : α) : ∃ n, i ≠ j → x j ∉ connectedComponentIn (K n) (x i) := by
    by_contra! hh
    let F (n : ℕ) := connectedComponentIn (K n) (x i)
    have hf := nested_preconnected (K := F) (fun _ _ h => connectedComponentIn_mono _ (hK h))
      (fun n => compact_comp (hcompact n) _) (fun _ => isPreconnected_connectedComponentIn)
    have sub : (⋂ n, F n) ⊆ L := (iInter_mono fun n => connectedComponentIn_subset (K n) (x i)).trans limit
    exact (hh 0).1 (hsep (connectedComponentIn_eq (hf.subset_connectedComponentIn
      (mem_iInter.mpr fun n => mem_connectedComponentIn (hmem i n)) sub (mem_iInter.mpr fun n => (hh n).2))))
  choose n hn using one
  let N := Finset.univ.sup fun p : α × α => n p.1 p.2
  refine ⟨N,fun i j he => ?_⟩
  by_contra ne
  exact hn i j ne (connectedComponentIn_mono (x i) (hK (show n i j ≤ N from Finset.le_sup (f := fun p : α × α => n p.1 p.2) (Finset.mem_univ (i,j))))
    (by change connectedComponentIn (K N) (x i) = connectedComponentIn (K N) (x j) at he; rw [he]; exact mem_connectedComponentIn (hmem j N)))
variable {σ α : Type*} [Fintype σ] [Fintype α]
abbrev Poly (σ : Type*) := MvPolynomial σ ℝ
omit [Fintype σ] in
private theorem line_deriv (f : Poly σ) (x : σ → ℝ) (i : σ) :
    HasDerivAt (fun t => eval (update x i t) f) (eval x (pderiv i f)) (x i) := by
  induction f using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const (x i) r
  | add f g hf hg => simpa only [map_add, Pi.add_def] using hf.add hg
  | mul_X f j hf =>
    by_cases e : j = i
    · subst j; simpa [pderiv_mul,Pi.mul_def,add_comm,mul_comm] using hf.mul (hasDerivAt_id (x i))
    · simpa [pderiv_mul,pderiv_X_of_ne e,Pi.mul_def,update_of_ne e,mul_comm] using hf.mul (hasDerivAt_const (x i) (x j))
private theorem partial_small (i : σ) (f : Poly σ) : (pderiv i f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]; apply totalDegree_finsetSum_le; intro m hm
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le ..).trans (le_trans ?_ (le_totalDegree hm))
  simp only [Function.id_def, Finsupp.sum_fintype _ (fun _ s => s) (fun _ => rfl), Finsupp.tsub_apply]
  exact Finset.sum_le_sum fun j _ => Nat.sub_le _ _
private def diag (D : ℕ) : Poly σ := ∑ j, X j ^ (2*D+2)
private theorem read_diag (D : ℕ) (x : σ → ℝ) : eval x (diag D) = ∑ j, x j ^ (2*D+2) := by
  simp [diag]
private theorem read_partial_diag (D : ℕ) (x : σ → ℝ) (i : σ) :
    eval x (pderiv i (diag D)) = (2*(D:ℝ)+2)*x i ^ (2*D+1) := by
  rw [diag,map_sum,map_sum,Finset.sum_eq_single i]
  · simp [Derivation.leibniz_pow, nsmul_eq_mul]
  · intro j _ hj; simp [Derivation.leibniz_pow,pderiv_X_of_ne hj]
  · simp
theorem card_zero (f : Poly σ) (D : ℕ) (hd : f.totalDegree ≤ D) (x : α → σ → ℝ)
    (hz : ∀ i, eval (x i) f = 0) (hsep : Injective fun i => connectedComponentIn {y | eval y f = 0} (x i)) :
    Fintype.card α ≤ (2*D+1)^Fintype.card σ := by
  let Q (n : ℕ) : Poly σ := C (n:ℝ) * f^2 + diag D
  let T : ℝ := 1 + ∑ i, |eval (x i) (diag D)|
  let K (n : ℕ) := {y | eval y (Q n) ≤ T}
  have ev (n : ℕ) (y : σ → ℝ) : eval y (Q n) = n * (eval y f)^2 + eval y (diag D) := by simp [Q]
  have sT (i : α) : eval (x i) (diag D) < T := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => |eval (x i) (diag D)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [T]; linarith [le_abs_self (eval (x i) (diag D))]
  have spos (i n) : eval (x i) (Q n) < T := by rw [ev,hz]; simpa using sT i
  have xmem (i n) : x i ∈ K n := (spos i n).le
  have mono : Antitone K := by
    intro a b h y hy; change eval y (Q _) ≤ T at hy ⊢; rw [ev] at hy ⊢
    exact (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (sq_nonneg _)) _).trans hy
  have nn (t : ℝ) : 0 ≤ t^(2*D+2) := (show Even (2*D+2) from ⟨D+1,by omega⟩).pow_nonneg _
  have cc (n) : IsCompact (K n) := by
    let B := max 1 T
    apply (isCompact_Icc (a := fun _ : σ => -B) (b := fun _ : σ => B)).of_isClosed_subset
      (isClosed_le (Q n).continuous_eval continuous_const)
    intro y hy
    have bound (j : σ) : |y j| ≤ B := by
      by_cases hh : |y j| ≤ 1
      · exact hh.trans (le_max_left ..)
      have h1 := pow_le_pow_right₀ (le_of_not_ge hh) (show 1 ≤ 2*D+2 by omega)
      rw [pow_one,← abs_pow, abs_of_nonneg (nn _)] at h1
      have h2 := Finset.single_le_sum (s := Finset.univ) (f := fun j => y j ^(2*D+2)) (fun _ _ => nn _) (Finset.mem_univ j)
      change eval y (Q n) ≤ T at hy; rw [ev,read_diag] at hy
      have h3 : 0 ≤ (n:ℝ)*(eval y f)^2 := by positivity
      exact (h1.trans (h2.trans ((le_add_of_nonneg_left h3).trans hy))).trans (le_max_right ..)
    exact ⟨fun j => (abs_le.mp (bound j)).1,fun j => (abs_le.mp (bound j)).2⟩
  have limit : (⋂ n, K n) ⊆ {y | eval y f = 0} := by
    intro y hy; by_contra hn
    have pos : 0 < (eval y f)^2 := sq_pos_of_ne_zero hn
    obtain ⟨n,hn⟩ := exists_nat_gt ((T - eval y (diag D))/(eval y f)^2)
    have hk := mem_iInter.mp hy n; change eval y (Q n) ≤ T at hk; rw [ev] at hk
    linarith [(div_lt_iff₀ pos).mp hn]
  obtain ⟨n,hin⟩ := compact_separation x mono cc _ limit xmem hsep
  let V (i : α) := connectedComponentIn (K n) (x i)
  have hv (i) : x i ∈ V i := mem_connectedComponentIn (xmem i n)
  choose z hV hm using fun i => (compact_comp (cc n) (x i)).exists_isMinOn ⟨_,hv i⟩ (Q n).continuous_eval.continuousOn
  have inj : Injective z := by
    intro i j he; apply hin; change connectedComponentIn (K n) (x i) = connectedComponentIn (K n) (x j)
    rw [connectedComponentIn_eq (hV i),he,← connectedComponentIn_eq (hV j)]
  have lm (i) : IsLocalMin (fun y => eval y (Q n)) (z i) := by
    apply (hm i).isLocalMin
    rw [connectedComponentIn_eq (hV i)]
    apply connectedComponentIn_mem_nhds
    apply Filter.mem_of_superset ((isOpen_lt (Q n).continuous_eval continuous_const).mem_nhds (lt_of_le_of_lt ((hm i) (hv i)) (spos i n)))
    intro y h; exact le_of_lt (show eval y (Q n) < T from h)
  let g (j : σ) : Poly σ := C (-(n:ℝ)/(2*(D:ℝ)+2)) * pderiv j (f^2)
  apply PowerCount.card_le_of_leading_powers z inj _ g
  · intro j; refine (totalDegree_mul ..).trans_lt ?_
    rw [totalDegree_C,zero_add]; exact ((partial_small ..).trans ((totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 hd))).trans_lt (by omega)
  · intro i j
    let φ (t : ℝ) := update (z i) j t
    have cont : Continuous φ := (continuous_update (A := fun _ : σ => ℝ) j).comp ((continuous_const (y := z i)).prodMk continuous_id)
    have hmin : IsLocalMin (fun y => eval y (Q n)) (φ (z i j)) := by simpa [φ] using lm i
    have dd := (hmin.comp_continuous cont.continuousAt).hasDerivAt_eq_zero (line_deriv (Q n) (z i) j)
    simp only [Q,map_add,pderiv_mul,pderiv_C,zero_mul,zero_add,map_mul,eval_C,read_partial_diag] at dd
    simp only [g,map_mul,eval_C]; field_simp; linarith
end Erdos104.AltZero
