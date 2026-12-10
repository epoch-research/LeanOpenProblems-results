import Submission.UpperReduceSets

namespace E571.UpperProof
open Finset

/-- Density increment on smaller vertex subsets. If `q` is large enough, all
edges incident to the high-degree set can be covered by `q` strictly smaller
induced hosts with a total cost less than half the inductive budget. Peeling
the complement produces the bounded-ratio host required by the path theorem. -/
theorem from_almost (F : Frame) (k : ℕ) (η : ℝ) (hη : 0<η)
    (hr : ∀ K : ℕ, 1 ≤ K → ∃ A : ℝ, 0<A ∧ ∀ {W : Type} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj] (d : ℕ),
      (∀ v, d≤G.degree v) → (∀ v, G.degree v≤K*d) → ¬F.Anchored k G → (d:ℝ) ≤ A*(Fintype.card W:ℝ)^η) :
    ∃ C : ℝ, 0<C ∧ ∀ {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj], ¬F.Anchored k G →
      (G.edgeFinset.card:ℝ) ≤ C*(Fintype.card W:ℝ)^(1+η) := by
  classical
  let u := 1+η
  have hu : 0<u := by dsimp [u];linarith
  obtain ⟨q₀,hq₀⟩ := exists_nat_ge ((2*(3:ℝ)^u)^(1/η))
  let q := q₀+8
  have hq : 8 ≤ q := by dsimp [q];omega
  have hqr : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hqη : 2*(3:ℝ)^u ≤ (q:ℝ)^η := by
    calc 2*(3:ℝ)^u = ((2*(3:ℝ)^u)^(1/η))^η := by rw [←Real.rpow_mul (by positivity),one_div_mul_cancel hη.ne',Real.rpow_one]
         _ ≤ (q₀:ℝ)^η := Real.rpow_le_rpow (by positivity) hq₀ hη.le
         _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast (show q₀≤q by dsimp [q];omega)) hη.le
  obtain ⟨A,hA,hreg⟩ := hr (8*q) (by omega)
  let C : ℝ := 8*A+q+1
  have hC : 0<C := by dsimp [C];positivity
  have hfactor (n : ℝ) (hn : 0<n) : (q:ℝ)*(C*(3*n/q)^u) ≤ C*n^u/2 := by
    have hp := Real.rpow_pos_of_pos hqr η
    have hratio : (3:ℝ)^u / (q:ℝ)^η ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith)
    calc (q:ℝ)*(C*(3*n/q)^u) = C*n^u*((3:ℝ)^u/(q:ℝ)^η) := by
           rw [Real.div_rpow (by positivity) hqr.le,Real.mul_rpow (by norm_num) hn.le,show (q:ℝ)^u = q*(q:ℝ)^η by rw [show u=1+η from rfl,Real.rpow_add hqr,Real.rpow_one]]
           field_simp <;> ring
         _ ≤ C*n^u*(1/2) := mul_le_mul_of_nonneg_left hratio (by positivity)
         _ = _ := by ring
  refine ⟨C,hC,?_⟩; intro W _ G _ hfree
  have aux (s : Finset W) : ((darts G s).card:ℝ) ≤ C*(s.card:ℝ)^u := by
    refine strongInductionOn s ?_; intro s ih
    by_contra! hbad
    let n : ℝ := s.card; let e : ℝ := (darts G s).card
    have he : 0<e := lt_of_le_of_lt (by positivity : 0≤C*(s.card:ℝ)^u) hbad
    have hcr : e ≤ n*n := by dsimp only [n,e]; exact_mod_cast darts_le G s
    have hsn : 0<s.card := by
      by_contra! hz; have h : s=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
      simpa [h,e,darts] using he
    have hn : 0<n := Nat.cast_pos.mpr hsn
    have hu' : n^u = n*n^η := by rw [show u=1+η from rfl, Real.rpow_add hn,Real.rpow_one]
    change C*n^u < e at hbad
    have hsq : q ≤ s.card := by
      by_contra! hs; have hnq : n ≤ (q:ℝ) := by dsimp only [n]; exact_mod_cast hs.le
      have h1 : 1≤n^η := Real.one_le_rpow (by dsimp only [n]; exact_mod_cast hsn) hη.le
      rw [hu'] at hbad
      have hnn : n≤n*n^η := le_mul_of_one_le_right hn.le h1
      have hqC : (q:ℝ) ≤ C := by dsimp [C];linarith
      exact hbad.not_ge (hcr.trans (calc n*n ≤ C*n := mul_le_mul_of_nonneg_right (hnq.trans hqC) hn.le
                                         _ ≤ C*(n*n^η) := mul_le_mul_of_nonneg_left hnn hC.le))
    let δ := e/(8*n)
    have hδ : 0<δ := by dsimp [δ];positivity
    have hδn : (8*n)*δ=e := by dsimp [δ];field_simp
    let T := s.filter (fun v => 8*(q:ℝ)*δ < (nbr G s v).card)
    have hT : (T.card:ℝ)*q ≤ n := by
      have hcalc : T.card*(8*(q:ℝ)*δ) ≤ e := calc
        T.card*(8*(q:ℝ)*δ) = ∑ _v ∈ T, 8*(q:ℝ)*δ := by simp
        _ ≤ ∑ v ∈ T, ((nbr G s v).card:ℝ) := sum_le_sum (fun v hv => (mem_filter.mp hv).2.le)
        _ ≤ ∑ v ∈ s, ((nbr G s v).card:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
        _ = e := by dsimp only [e]; rw [darts_card,Nat.cast_sum]
      apply le_of_mul_le_mul_right (a := 8*δ) _ (by positivity); nlinarith only [hcalc,hδn]
    let m := s.card/q+1
    obtain ⟨f,hf,hcover⟩ := buckets q m s (Nat.lt_mul_div_succ _ (by omega)).le
    have hm : q*m≤2*s.card := by dsimp [m];rw [Nat.mul_add,Nat.mul_one]; have := Nat.mul_div_le s.card q;omega
    let block (i : Fin q) := T∪f i
    have hblock (i) : ((block i).card:ℝ) ≤ 3*n/q := by
      apply (le_div_iff₀ hqr).mpr
      have hh : ((block i).card:ℝ) ≤ T.card+(f i).card := by exact_mod_cast card_union_le T (f i)
      have hfi : ((f i).card:ℝ)*q ≤ 2*n := by dsimp only [n]; exact_mod_cast (show (f i).card*q ≤ 2*s.card by rw [Nat.mul_comm];exact (Nat.mul_le_mul_left _ (hf i).2).trans hm)
      nlinarith only [mul_le_mul_of_nonneg_right hh hqr.le,hT,hfi]
    have hex (i) : ((darts G (block i)).card:ℝ) ≤ C*(3*n/q)^u := by
      have hlt : (block i).card<s.card := by
        have hq' : (3:ℝ)<q := by exact_mod_cast (show 3<q by omega)
        have hlt : 3*n/q < n := (div_lt_iff₀ hqr).mpr (by nlinarith only [mul_lt_mul_of_pos_right hq' hn])
        exact Nat.cast_lt.mp ((hblock i).trans_lt hlt)
      have hsub : block i ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨union_subset (filter_subset ..) (hf i).1,fun eq => hlt.ne (congrArg card eq)⟩
      exact (ih _ hsub).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hblock _) hu.le) hC.le)
    have hsum : (∑ i, ((darts G (block i)).card:ℝ)) ≤ C*n^u/2 := by
      refine (sum_le_sum (fun i _ => hex i)).trans ?_; simpa using hfactor n hn
    let low := s\T
    have hc : e ≤ (darts G low).card + ∑ i, ((darts G (block i)).card:ℝ) := by dsimp only [e,low,block]; exact_mod_cast darts_cover G f hcover (T:=T)
    have hlc : (low.card:ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (card_le_card (show low⊆s from sdiff_subset))
    have hdense : 2*δ*low.card < (darts G low).card := by nlinarith only [mul_le_mul_of_nonneg_left hlc hδ.le,hδn,hc,hsum,hbad,he]
    obtain ⟨B,hB,hBn,hmn⟩ := peel G low δ hdense
    let H := G.induce (B : Set W)
    letI : Nonempty B := hBn.coe_sort
    let d := H.minDegree
    obtain ⟨w,hw⟩ := H.exists_minimal_degree_vertex
    have hmin : δ ≤ (d:ℝ) := by change δ≤ (H.minDegree:ℝ);rw [hw,degree_restrict]; exact hmn _ w.2
    have high (v : B) : H.degree v ≤ 8*q*d := by
      have h := (mem_sdiff.mp (hB v.2)); have hp : (nbr G s v.val).card ≤ 8*(q:ℝ)*δ := by
        apply le_of_not_gt;intro hp;exact h.2 (mem_filter.mpr ⟨h.1,hp⟩)
      have hc := card_le_card (nbr_mono G (hB.trans sdiff_subset) v.val)
      have hh : (H.degree v:ℝ) ≤ 8*(q:ℝ)*d := by
        rw [show H.degree v=(nbr G B v.val).card from degree_restrict ..];exact (Nat.cast_le.mpr hc).trans (hp.trans (mul_le_mul_of_nonneg_left hmin (by positivity)))
      exact_mod_cast hh
    have hr' := hreg H d H.minDegree_le_degree high (fun h => hfree (anchored_restrict G B h))
    have hb : ((Fintype.card B):ℝ) ≤ n := by simpa only [Fintype.card_coe] using (show (B.card:ℝ) ≤ n by dsimp only [n]; exact_mod_cast card_le_card (hB.trans sdiff_subset))
    have hbd := hmin.trans (hr'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hb hη.le) hA.le))
    have hC' : 8*A≤C := by dsimp [C];linarith
    exact hbad.not_ge (calc e = (8*n)*δ := hδn.symm
                            _ ≤ (8*n)*(A*n^η) := mul_le_mul_of_nonneg_left hbd (by positivity)
                            _ = (8*A)*n^u := by rw [hu'];ring
                            _ ≤ _ := mul_le_mul_of_nonneg_right hC' (by positivity))
  have he := aux univ
  rw [univ_darts,card_univ] at he;push_cast at he
  exact (show (G.edgeFinset.card:ℝ) ≤ 2*G.edgeFinset.card by linarith [Nat.cast_nonneg (α:=ℝ) G.edgeFinset.card]).trans he
end E571.UpperProof
