import Submission.BookBalls
import Submission.BookCentersScalar
import Submission.BookClean
import FormalConjecturesUtil

/-! # Strong twin balls in an ordinary near-extremal square-book-free graph -/

open Finset Fintype SimpleGraph Filter
open scoped Classical
noncomputable section
namespace MarkStab
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma monoBook (G H : SimpleGraph V) {t : ℕ} (hf : Book713.IsBookFree G t) (hle : H ≤ G) :
    Book713.IsBookFree H t := by
  intro x y hxy ⟨f,g,fi,gi,dis,hp⟩
  exact hf x y (hle hxy) ⟨f,g,fi,gi,dis, fun i ↦ ⟨(hp i).1,(hp i).2.1,hle (hp i).2.2.1,
    hle (hp i).2.2.2.1, hle (hp i).2.2.2.2⟩⟩

omit [Fintype V] in
private lemma cleaningBook (G : SimpleGraph V) {t : ℕ} (hf : Book713.IsBookFree G t) :
    BookCleaning.BookFree G t := fun {x y} ↦ hf x y

private lemma cap_avg_le (G : SimpleGraph V) [DecidableRel G.Adj] {t L : ℕ}
    (hf : Book713.IsBookFree G t) (hL : 4*t+2 < L) (hthin : Book713.NoFatEdges G L) :
    2*dartsum G (cap G L) ≤ ((t:ℝ)+1) * S G := by
  have rev : dartsum G (fun x y ↦ cap G L y x) = dartsum G (cap G L) := by
    unfold dartsum
    exact sum_comm' (by simp [adj_comm])
  have hsum : dartsum G (fun x y ↦ cap G L x y + cap G L y x) ≤
        dartsum G (fun _ _ ↦ (t:ℝ)+1) :=
    sum_le_sum fun x _ ↦ sum_le_sum fun y hy ↦ by
      change (Book713.s G L x y:ℝ) + Book713.s G L y x ≤ t+1
      exact_mod_cast Book713.s_add_s_le G hf hL hthin ((G.mem_neighborFinset x y).mp hy)
  simp only [dartsum, sum_add_distrib] at rev hsum ⊢
  rw [rev] at hsum
  have he : (∑ x, (G.degree x:ℝ)) = S G := by unfold S; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp only [sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, ← Finset.sum_mul, he] at hsum
  linarith only [hsum]

private lemma cost_hi' (G : SimpleGraph V) [DecidableRel G.Adj] {L t : ℕ} {e : ℝ}
    (hf : Book713.IsBookFree G t) (hp : 8*((t:ℝ)+1)*((L:ℝ)+1)*S G ≤ e*(nR V)^2) :
    W G L ≤ (1+e)*(nR V)^2 := by
  open CenterProof in
    have h := walkSum_mono G (f := fun y x _ ↦ 1/cap G L y x)
        (g := fun y x u ↦ 1/co G x u + miss G L y x u) (fun y x u hyx hyu ↦ by
      by_cases h : Compatible G L y x u
      · simpa [miss,h] using one_div_le_one_div_of_le (co_pos G hyx hyu) (co_le_cap G h)
      · have hc : 1 / cap G L y x ≤ 1 := (div_le_one (zero_lt_one.trans_le (one_le_cap G L y x))).mpr (one_le_cap G L y x)
        have hcp := (co_pos G hyx hyu).le
        simpa [miss,h] using hc.trans (le_add_of_nonneg_left (by positivity)))
    rw [walkSum_inv_cap] at h
    simp only [walkSum, sum_add_distrib] at h
    change W G L ≤ walkSum G (fun _ x u ↦ 1/co G x u) + walkSum G (miss G L) at h
    linarith only [h,walkSum_inv_co_le G,miss_le G hf hp]

private lemma edges_cap (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∃ J : SimpleGraph V, J ≤ G ∧ J.edgeFinset.card = min G.edgeFinset.card k := by
  classical
  obtain ⟨U, hU, hcard⟩ := G.edgeFinset.exists_subset_card_eq (min_le_left _ k)
  have hu : (U : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦ (mem_edgeFinset.mp (hU he))
  have hend : (U : Set (Sym2 V)) \ Sym2.diagSet = (U : Set (Sym2 V)) :=
    sdiff_eq_left.mpr (Set.disjoint_left.mpr fun _ h hdiag ↦ G.edgeSet_subset_compl_diagSet (hu h) hdiag)
  refine ⟨fromEdgeSet U, (fromEdgeSet_le G).mpr (Set.sdiff_subset.trans hu), ?_⟩
  simpa only [edgeFinset, edgeSet_fromEdgeSet, hend, Finset.toFinset_coe] using hcard

/-- A finite packing-ready stability certificate. All sizes, degrees, and distances in
this structure are in absolute, rather than normalized, units. -/
structure BallCert (G : SimpleGraph V) [DecidableRel G.Adj] (d D τ r : ℝ) : Prop where
  edgelo : (1-τ)*nR V*D ≤ S G
  sets : ∃ T1 T0 : Finset V, T1 ⊆ T0 ∧
    mass G D T1ᶜ ≤ τ*nR V ∧
    (∀ x∈T0, (1-τ)*D ≤ degR G x ∧ degR G x ≤ (1+τ)*D) ∧
    ∀ x∈T1, (1-τ)*d ≤ ((twinBall G T0 x (r*D)).card:ℝ) ∧
      ((twinBall G univ x (2*r*D)).card:ℝ) ≤ (1+τ)*d

/-- Trim a near-extremal book-free graph, preserving its number of vertices and producing
both thin edges and the capacity/mass input for concentration. -/
private lemma makeInput (G : SimpleGraph V) (d m t L : ℕ) (e : ℝ)
    (hn : Fintype.card V = d*m^2) (hd : 0 < d) (hd3 : 3 ≤ d) (hm : 0 < m) (ht : t = 2*d+3)
    (he : 0 < e) (_he1 : e≤1) (hdd : 2≤e*d) (hL : 4*t+2 < L) (htL : 4*(t:ℝ)≤e*L)
    (hmL : 16*((t:ℝ)+1)*((L:ℝ)+1) ≤ e*m) (hfree : Book713.IsBookFree G t)
    (hl : (1-e/2)*nR V*((d:ℝ)*m) ≤ S G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ Book713.IsBookFree H t ∧ Input H L d ((d:ℝ)*m) e ∧
      8*((t:ℝ)+1)*((L:ℝ)+1)*S H ≤ e*(nR V)^2 := by
  classical
  let N := nR V
  let D : ℝ := d*m
  let k := Fintype.card V * (d*m)
  have hN : N = (d:ℝ)*(m:ℝ)^2 := by dsimp [N,nR]; rw [hn]; push_cast; rfl
  have hk : (k:ℝ) = N*D := by dsimp [k,N,D,nR]; push_cast; rfl
  have hNp : 0 < N := by rw [hN]; positivity
  have hDp : 0 < D := by positivity
  have hsize : D*(m:ℝ)=N := by dsimp only [D]; rw [hN]; ring
  have hsq : D^2=(d:ℝ)*N := by dsimp only [D]; rw [hN]; ring
  obtain ⟨J,Jle,hJ⟩ := edges_cap G k
  have hJ' : S J = min (S G) (2*(N*D)) := by
    change 2*(J.edgeFinset.card:ℝ) = _
    rw [hJ,Nat.cast_min,hk,mul_min_of_nonneg _ _ (by norm_num)]
  have hJl : (1-e/2)*N*D ≤ S J := by
    rw [hJ']; refine le_min hl ?_
    calc _ = (1-e/2)*(N*D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [he]) (mul_nonneg hNp.le hDp.le)
  have hJu : S J ≤ 2*(N*D) := hJ'.trans_le (min_le_right ..)
  have hbf := monoBook G J hfree Jle
  let H := BookCleaning.cleanGraph J L
  have hh := BookCleaning.cleanGraph_le J L
  have hf := monoBook J H hbf hh
  have hthin : Book713.NoFatEdges H L := fun _ _ h ↦ BookCleaning.cleanGraph_codeg_lt J h
  have hle : S H ≤ S J := by
    have : H.edgeFinset.card ≤ J.edgeFinset.card := Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr hh)
    dsimp [S]; gcongr
  have hloss' := BookCleaning.cleanGraph_loss_le_of_two_mul_le J (cleaningBook J hbf) (by omega : 2*t ≤ L)
  have hcard : (BookCleaning.cleanGraph J L).edgeFinset.card ≤ J.edgeFinset.card :=
    Finset.card_le_card (edgeFinset_subset_edgeFinset.mpr hh)
  have hloss : (L:ℝ)*(S J - S H) ≤ (t:ℝ)*S J := by
    have hloss'' := (Nat.cast_le (α:=ℝ)).mpr (hloss'.trans (Nat.mul_le_mul_right _ (Nat.sub_le t 1)))
    simp only [Nat.cast_mul,Nat.cast_sub hcard] at hloss''
    change _*(2*(J.edgeFinset.card:ℝ)-2*((BookCleaning.cleanGraph J L).edgeFinset.card:ℝ)) ≤ _*(2*_) 
    linarith only [hloss'']
  have hLoss : S J-S H ≤ (e/2)*N*D := by
    apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by exact_mod_cast (show 0 < L by omega))
    calc _ ≤ (t:ℝ)*S J := hloss
         _ ≤ (t:ℝ)*(2*(N*D)) := mul_le_mul_of_nonneg_left hJu (by positivity)
         _ = (4*(t:ℝ))*(N*D/2) := by ring
         _ ≤ (e*L)*(N*D/2) := mul_le_mul_of_nonneg_right htL (by positivity)
         _ = _ := by ring
  have hparam : 8*((t:ℝ)+1)*((L:ℝ)+1)*S H ≤ e*N^2 := calc
    _ ≤ _ * (2*(N*D)) := mul_le_mul_of_nonneg_left (hle.trans hJu) (by positivity)
    _ = (16*((t:ℝ)+1)*((L:ℝ)+1))*(D*N) := by ring
    _ ≤ (e*m)*(D*N) := mul_le_mul_of_nonneg_right hmL (by positivity)
    _ = _ := by rw [show e*(m:ℝ)*(D*N)=e*(D*m)*N by ring,hsize]; ring
  have htup : (t:ℝ)+1 ≤ 2*((1+e)*d) := by rw [ht]; push_cast; linarith only [hdd]
  refine ⟨H,hh.trans Jle,hf,?_,hparam⟩
  refine ⟨hNp,hDp,by positivity,hsq,by linarith only [hJl,hLoss], ?_, ?_, cost_hi' H hf hparam⟩
  · intro x y hxy
    have hnat := Book713.s_add_s_le H hf hL hthin hxy
    have hcap := CenterProof.one_le_cap H L y x
    have hreal : cap H L x y + cap H L y x ≤ (t:ℝ)+1 := by exact_mod_cast hnat
    have : (d:ℝ) ≥ 3 := by exact_mod_cast hd3
    rw [ht] at hreal; push_cast at hreal; linarith
  · have hcap := cap_avg_le H hf hL hthin
    have Hpos : 0 ≤ S H := by positivity
    linarith only [hcap,mul_le_mul_of_nonneg_right htup Hpos]

private lemma ball_of_input (G : SimpleGraph V) [DecidableRel G.Adj] {t L d : ℕ}
    {D e t0 τ : ℝ} (I : Input G L d D e) (hf : Book713.IsBookFree G t)
    (hp : 8*((t:ℝ)+1)*((L:ℝ)+1)*S G ≤ e*(nR V)^2)
    (he : 0 < e) (he100 : e≤1/100) (hd : 0 < d) (ht : 0 < t0) (ht0 : t0≤1/1000)
    (htτ : 40*t0≤τ) (heτ : e≤τ) (he9 : 161000*e ≤ t0^9) (hL : 10*(L:ℝ) ≤ D) :
    BallCert G d D τ (8*t0) := by
  have h1 : t0 ≤ 1 := by linarith
  have hsq1 : t0^2 ≤ 1 := by nlinarith only [sq_nonneg t0, mul_le_mul_of_nonneg_left h1 ht.le]
  obtain ⟨T,hT⟩ := exists_niceCenters_scalar G I hf hp he he100
    (show (1:ℝ) ≤ d by exact_mod_cast hd) (sq_pos_of_pos ht) hsq1 (sq_pos_of_pos ht) hsq1
  have hC : 161000*e/((t0^2)^2*t0^2) ≤ t0^3 := by
    rw [div_le_iff₀ (by positivity)]
    exact he9.trans_eq (by ring)
  obtain ⟨T1,hsub,hm,hs⟩ := exists_twinBall_centers G I hT ht ht0 (le_refl _) (le_refl _) hC hL
  have ht2 : t0^2 ≤ t0 := by nlinarith only [mul_le_mul_of_nonneg_left h1 ht.le]
  refine ⟨?_, T1,T,hsub,hm.trans (mul_le_mul_of_nonneg_right (by linarith only [htτ, ht2, ht.le]) I.Npos.le), ?_, ?_⟩
  · apply le_trans _ I.edgeLo; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [heτ]) I.Npos.le) I.Dpos.le
  · intro x hx; have h := abs_le.mp (hT.regD x hx)
    have hl := (le_div_iff₀ I.Dpos).mp (show 1-t0^2 ≤ degR G x/D by linarith only [h.1])
    have hu := (div_le_iff₀ I.Dpos).mp (show degR G x/D ≤ 1+t0^2 by linarith only [h.2])
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith only [htτ,ht2,ht.le]) I.Dpos.le).trans hl
    · exact hu.trans (mul_le_mul_of_nonneg_right (by linarith only [htτ,ht2,ht.le]) I.Dpos.le)
  · intro x hx
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [htτ,ht.le]) I.dpos.le).trans (hs x hx).1,
      (hs x hx).2.trans (mul_le_mul_of_nonneg_right (by linarith only [htτ]) I.dpos.le)⟩

/-- On orders `d*m^2`, near the square-book threshold a spanning subgraph exhibits
`(1±τ)d`-sized balls of strong near-twins on almost all of its degree mass.
The parameters `ξ,r` are fixed *before* `d` and `m`; this uniformity allows `d` to be
chosen much larger than the pruning loss. -/
theorem near_book_balls (τ : ℝ) (hτ : 0 < τ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ∃ r : ℝ, 0 < r ∧ r ≤ τ ∧
    ∀ᶠ d : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin (d*m^2))), Book713.IsBookFree G (2*d+3) →
      (1-ξ)*nR (Fin (d*m^2))*((d:ℝ)*m) ≤ S G →
      ∃ J : SimpleGraph (Fin (d*m^2)), J ≤ G ∧ Book713.IsBookFree J (2*d+3) ∧
        BallCert J d ((d:ℝ)*m) τ r := by
  let t0 : ℝ := min (τ/100) (1/1000)
  let e : ℝ := t0^9/161001
  have ht : 0 < t0 := lt_min (by positivity) (by norm_num)
  have hts : t0 ≤ 1/1000 := min_le_right ..
  have hτt : t0 ≤ τ/100 := min_le_left ..
  have hep : 0 < e := by dsimp [e]; positivity
  have het : e ≤ t0 := by
    dsimp only [e]
    have h9 : t0^9 ≤ t0 := pow_le_of_le_one ht.le (by linarith) (by decide)
    linarith only [h9,ht.le]
  have he100 : e ≤ 1/100 := by linarith only [hts,het]
  have hE9 : 161000*e ≤ t0^9 := by dsimp only [e]; nlinarith only [pow_nonneg ht.le 9]
  refine ⟨e/2,half_pos hep,by linarith only [he100],8*t0,by positivity,by linarith only [hτt,hτ],?_⟩
  filter_upwards [eventually_ge_atTop (3:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2/e)] with d hd hd'
  have hdd : 2 ≤ e*d := by simpa [mul_comm e] using (div_le_iff₀ hep).mp hd'
  let t := 2*d+3
  obtain ⟨L,hL⟩ := exists_nat_gt (max (4*(t:ℝ)+2) (4*(t:ℝ)/e))
  have hl1 : 4*t+2 < L := by exact_mod_cast (lt_of_le_of_lt (le_max_left ..) hL : 4*(t:ℝ)+2 < L)
  have hl2 : 4*(t:ℝ) ≤ e*L := by
    simpa [mul_comm e] using (div_le_iff₀ hep).mp ((le_max_right ..).trans hL.le)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max (10*(L:ℝ)) (16*((t:ℝ)+1)*((L:ℝ)+1)/e))] with m hm hm'
  have hmL : 16*((t:ℝ)+1)*((L:ℝ)+1) ≤ e*m := by
    simpa [mul_comm e] using (div_le_iff₀ hep).mp ((le_max_right ..).trans hm')
  have hLD : 10*(L:ℝ) ≤ (d:ℝ)*m := ((le_max_left ..).trans hm').trans (by
    have h1 : (1:ℝ) ≤ d := by exact_mod_cast (show 1≤d by omega)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg m))
  intro G hfree hl
  obtain ⟨J,hJG,hJ,I,hpar⟩ := makeInput G d m t L e (Fintype.card_fin _) (by omega) hd hm rfl
    hep (by linarith only [he100]) hdd hl1 hl2 hmL hfree hl
  refine ⟨J,hJG,hJ,ball_of_input J I hJ hpar hep he100 (by omega) ht hts (by linarith only [hτt,hτ])
    (by linarith only [het,hτt,hτ]) hE9 hLD⟩

/-- Raw form of the certificate, using only ordinary finite-graph counts. -/
theorem near_book_raw (τ : ℝ) (hτ : 0 < τ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ∀ᶠ d : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin (d*m^2))), Book713.IsBookFree G (2*d+3) →
      (1-ξ)*(d:ℝ)^2*(m:ℝ)^3 ≤ 2*(G.edgeFinset.card:ℝ) →
      ∃ J : SimpleGraph (Fin (d*m^2)), J ≤ G ∧ ∃ (r : ℝ) (s t : Finset (Fin (d*m^2))),
        0 ≤ r ∧ r ≤ τ ∧ s ⊆ t ∧
        (1-τ)*(nR (Fin (d*m^2))) ≤ (s.card:ℝ) ∧
        (∑ x ∈ sᶜ, degR J x) ≤ τ*nR (Fin (d*m^2))*((d:ℝ)*m) ∧
        (∀ x∈t, (1-τ)*((d:ℝ)*m) ≤ degR J x) ∧
        (1-τ)*nR (Fin (d*m^2))*((d:ℝ)*m) ≤ S J ∧
        (∀ x∈s, (1-τ)*(d:ℝ) ≤ ((twinBall J t x (r*((d:ℝ)*m))).card:ℝ)) ∧
        ∀ x∈s, ((twinBall J t x (2*(r*((d:ℝ)*m)))).card:ℝ) ≤ (1+τ)*d := by
  obtain ⟨ξ,hξ,hξ1,r,hr,hrτ,hd⟩ := near_book_balls τ hτ
  refine ⟨ξ,hξ,hξ1,?_⟩
  filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with d hd hd0
  filter_upwards [hd,eventually_gt_atTop (0:ℕ)] with m hm hm0
  intro G hf hsize
  let D : ℝ := (d:ℝ)*m
  let N := nR (Fin (d*m^2))
  have hD : 0 < D := by positivity
  have hN : nR (Fin (d*m^2)) = (d:ℝ)*(m:ℝ)^2 := by simp [nR]
  obtain ⟨J,hJG,_,hJ⟩ := hm G hf (by change _ ≤ (2*(G.edgeFinset.card:ℝ)); rw [hN]; linarith only [hsize])
  obtain ⟨s,t,ht,hM,hdeg,hballs⟩ := hJ.sets
  have hMs : mass J D sᶜ = (sᶜ.card:ℝ) + (∑ x ∈ sᶜ, degR J x)/D := by
    simp [mass,sum_add_distrib,Finset.sum_div]
  have hM' : mass J D sᶜ ≤ τ*N := by
    convert! hM using 1; congr!
  rw [hMs] at hM'
  have hsum : 0 ≤ (∑ x ∈ sᶜ, degR J x)/D := by positivity
  have hc : (s.card:ℝ) + sᶜ.card = N := by
    dsimp only [N,nR]; exact_mod_cast Finset.card_add_card_compl s
  refine ⟨J,hJG,r,s,t,hr.le,hrτ,ht,?_,?_,fun x hx ↦ (hdeg x hx).1,hJ.edgelo,
    fun x hx ↦ (hballs x hx).1,?_⟩
  · change (1-τ)*N ≤ s.card; linarith only [hc,hM',hsum]
  · change (∑ x ∈ sᶜ, degR J x) ≤ (τ*N)*D
    exact (div_le_iff₀ hD).mp (by linarith only [hM', Nat.cast_nonneg (α:=ℝ) sᶜ.card])
  · intro x hx
    rw [← mul_assoc (2:ℝ) r]
    apply le_trans _ (hballs x hx).2
    exact_mod_cast Finset.card_le_card (show twinBall J t x (2*r*((d:ℝ)*m)) ⊆ twinBall J univ x _ from
      fun y hy ↦ mem_filter.mpr ⟨mem_univ y,(mem_filter.mp hy).2⟩)

end MarkStab
