import Submission.RankCenter18
import Submission.RaySeeds18
import Submission.FusedHeight18

/-! From dense bounded-separated four-slot arrangements to large true physical patches.
No assumption is made about either the number of lines through a limiting site or the
physical size of the input. The large patch scales below are in the actual finite planes. -/
namespace Erdos101.PhysicalPatch18
noncomputable section

open RankPotential RankTrackBridge RankCenter18 RaySeeds18 FusedHeight18
open Finset Set Metric MeasureTheory Filter
open scoped InnerProductSpace Classical

abbrev Param := ℝ × ℝ
abbrev HeightAngle (S : Finset Param) (E : Finset Plane) (δ k : ℝ) : Prop := ∀ e ∈ E, ∀ w : Plane,
  δ*‖w-e‖*(‖rank (nS S) (bS S) 0 w-rank (nS S) (bS S) 0 e‖-k) ≤
    ⟪w-e,rank (nS S) (bS S) 0 w-rank (nS S) (bS S) 0 e⟫_ℝ

/-- All subpatches below use actual selected physical sites and *original* line names.
`J` contains every incident original label, not just one assigned witness in each slot. -/
def Core (S T : Finset Param) (L σ C κ : ℝ) : Prop :=
  ∃ (o : Plane) (H : ℝ), 0 < H ∧ ∃ (P : Finset Plane) (J : Finset Param),
    J ⊆ S ∧ (∀ e ∈ P, (e 0,e 1) ∈ T) ∧ (∀ e ∈ P, ∀ i ∈ S, OnGraph i.1 i.2 e → i ∈ J) ∧
    (J.card:ℝ) ≤ C*L ∧ κ*L^2 ≤ (P.card:ℝ) ∧ (∀ e ∈ P, e ∈ ball o H) ∧
    (P : Set Plane).Pairwise (fun e p => σ*H/L ≤ dist e p)

private theorem core_of_cut (S T : Finset Param) (E : Finset Plane) (z : Plane)
    {c D θ m M A : ℝ} {K L : ℕ} (hc : 0 < c) (hD : 0 < D) (hK : 0 < K) (hM : 0 < M)
    (hsize : 2*M ≤ (L:ℝ)) (hcap : CapFour (mS S) (bS S)) (hn : ∀ i, ‖nS S i‖ ≤ M)
    (hcT : ∀ e ∈ E, (e 0,e 1) ∈ T) (hm : ∀ e ∈ E, Margin (nS S) (bS S) e c)
    (hV : (flagMeasure (mS S) (bS S)).real (ball z (40*(L:ℝ))) < A*(L:ℝ)^2)
    (hp : Patch (nS S) (centers (mS S) (bS S) E) (invRank (nS S) (bS S)) z K L D θ m) :
    Core S T L (θ*m) (2*A/(1/M)) (θ^2/(4*D*(K:ℝ))^2) := by
  let t : ℝ := L
  let f := invRank (nS S) (bS S)
  let G := centers (mS S) (bS S) E
  obtain ⟨disk,o,H,hH,Q,hQ,hcard,hball,hsep⟩ := hp
  have hqG : (Q : Set Plane) ⊆ G := hQ.trans inter_subset_left
  let P := Q.image f
  let J' := selectedLabels (mS S) (bS S) (P : Set Plane) z (9*t)
  let J : Finset Param := J'.image Subtype.val
  have hP : ∀ e ∈ P, e ∈ E ∧ centerRank (mS S) (bS S) e ∈ closedBall z (9*t) := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact ⟨(center_inv hc hm (hqG ha)).1, (center_inv hc hm (hqG ha)).2.symm ▸ (hQ ha).2⟩
  have hvisit : Visits (mS S) (bS S) (P : Set Plane) J' z (9*t) :=
    (visits_iff_subset ..).mpr subset_rfl
  have ht : 0<t := by linarith only [hsize,hM]
  have hMa : M*(1/M*t)=t := by field_simp
  have hMb : M*(1/M*t+4)=t+4*M := by rw [mul_add,hMa]; ring
  have hwin := flag_windows z ht (show M ≤ t by linarith)
  have hb : closedBall z (9*t+M*(1/M*t)) ⊆ zonogon (nS S) := by
    rw [hMa]; exact hwin.1.trans (disk.trans interior_subset)
  have hd : 2 ≤ 1/M*t := by simpa only [one_div,←div_eq_inv_mul] using (le_div_iff₀ hM).mpr hsize
  have hlist : (#{q | dist (pairRank (mS S) (bS S) q) z ≤ 9*t+t+4*M} : ℝ) ≤ A*t^2 := by
    rw [flagMeasure_real _ _ _ measurableSet_ball] at hV
    apply le_trans _ hV.le
    exact Nat.cast_le.mpr (Finset.card_le_card (show univ.filter (fun q => dist (pairRank (mS S) (bS S) q) z ≤ 9*t+t+4*M) ⊆
        univ.filter (fun q => pairRank (mS S) (bS S) q ∈ ball z (40*t)) from
      fun q hq => mem_filter.mpr ⟨mem_univ _,hwin.2 (mem_filter.mp hq).2⟩))
  have hJ' := roster_bound_linear_of_list (mS S) (bS S) (P : Set Plane) J' z hM
    (show 0≤9*t by positivity) hn hcap (one_div_pos.mpr hM) hd hb hvisit (by rw [hMb]; linarith : 9*t+M*(1/M*t+4) ≤ 9*t+t+4*M) hlist
  have hJ : J.card=J'.card := card_image_of_injective _ Subtype.val_injective
  have hPc : P.card=Q.card := card_image_of_injOn ((inv_inj hc hm).mono hqG)
  refine ⟨o,H,hH,P,J,?_,(fun e he => hcT e (hP e he).1),?_,?_,?_,?_,?_⟩
  · intro l hl; obtain ⟨i,_,rfl⟩ := mem_image.mp hl; exact i.property
  · intro e he i hi hinc
    apply mem_image.mpr
    refine ⟨⟨i,hi⟩,?_,rfl⟩
    let a : ↥S := ⟨i,hi⟩
    apply (visits_iff_subset (mS S) (bS S) (↑P) {a} z (9*t)).mp _ (mem_singleton_self a)
    intro a' ha'; rw [mem_singleton.mp ha']; exact ⟨e,he,hinc,(hP e he).2⟩
  · simpa only [hJ] using hJ'
  · rw [hPc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [hcard]
  · intro e he; obtain ⟨a,ha,rfl⟩ := mem_image.mp he; exact hball a ha
  · rintro _ he _ he' hne; obtain ⟨a,ha,rfl⟩ := mem_image.mp he; obtain ⟨b,hb,rfl⟩ := mem_image.mp he'
    simpa only [mul_right_comm θ m H] using hsep a ha b hb (fun h => hne (congrArg f h))

/-- **Finite physical patch theorem.** With a genuine cap and four separated slope slots,
a positive density of fourfolds along any growing sequence yields fixed positive packing
and density constants. For EVERY sufficiently large scale `L`, infinitely many of the
original arrangements have such a physically separated `L`-patch on `O(L)` actual lines. -/
theorem regular_cores {M0 Δ ρ : ℝ} (hM : 0 ≤ M0) (hΔ : 0 < Δ) (hρ : 0 < ρ)
    (S T : ℕ → Finset Param) (role : ℕ → Param → Fin 4)
    (hsize : ∀ j, j+1 ≤ (S j).card)
    (hb : ∀ j l, l ∈ S j → |l.1| ≤ M0)
    (hg : ∀ j l, l ∈ S j → ∀ l', l' ∈ S j → role j l < role j l' → Δ ≤ l'.1-l.1)
    (cap : ∀ j (p : Param), ((S j).filter fun l => p.2 = l.1*p.1+l.2).card ≤ 4)
    (four : ∀ j p, p ∈ T j → ∀ s, ∃ l ∈ S j, role j l = s ∧ p.2 = l.1*p.1+l.2)
    (dens : ∀ j, ρ*((S j).card:ℝ)^2 ≤ (T j).card) :
    ∃ σ > (0:ℝ), ∃ C > (0:ℝ), ∃ κ > (0:ℝ), ∀ᶠ L : ℕ in atTop,
       ∃ᶠ j : ℕ in atTop, Core (S j) (T j) L σ C κ := by
  classical
  obtain ⟨δ,hδ,h1,k,hk,c,hc,γ,hγ,sel⟩ := uniform_good_rank M0 Δ ρ hM hΔ hρ
  choose E _ hET hEc margin hang capS bn using
    (fun j => sel (S j) (T j) (role j) (hb j) (hg j) (cap j) (four j) (dens j))
  let M := M0+1
  have hM' : 0<M := by dsimp [M]; linarith
  let I (j : ℕ) := ↥(S j)
  let m (j : ℕ) := mS (S j)
  let b (j : ℕ) := bS (S j)
  let n (j : ℕ) := nS (S j)
  let N (j : ℕ) : ℝ := (S j).card
  let f (j : ℕ) := invRank (n j) (b j)
  let F (j : ℕ) := rank (n j) (b j) 0
  let G (j : ℕ) := centers (m j) (b j) (E j)
  let V (j : ℕ) := flagMeasure (m j) (b j)
  have hN (j : ℕ) : 0 < N j := Nat.cast_pos.mpr (zero_lt_one.trans_le (le_trans (by omega) (hsize j)))
  have hN' : Tendsto N atTop atTop := tendsto_atTop_mono (f := fun j : ℕ => (j:ℝ))
    (fun j => (Nat.cast_le.mpr (by have := hsize j; omega))) tendsto_natCast_atTop_atTop
  have cardG (j) : γ*(N j)^2 ≤ ((G j).card:ℝ) := by
    change _ ≤ ((centers _ _ _).card:ℝ)
    rw [card_centers hc (margin j)]; exact hEc j
  have neG (j) : (G j).Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hγ (sq_pos_of_pos (hN j))).trans_le (cardG j)))
  have boxG (j) : (↑(G j) : Set Plane) ⊆ closedBall 0 (M*N j) := by
    intro a ha; obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    simpa only [mem_closedBall,dist_zero_right,Fintype.card_coe,N]
      using rank_norm (b j) (n:=n j) (by norm_num : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1) (bn j) e
  let k' := 2*(2*(4*M)+k+2*(4*M)/δ)
  have ang (j) : ConeLens.AngleOn (interior (zonogon (n j))) (G j) (f j) (δ/2) k' := by
    change ConeLens.AngleOn _ (centers _ _ _ : Set Plane) _ _ _
    rw [coe_centers]
    exact angleOn_inverse (n j) (b j) (E j) hδ hc (tie_sum_le hM'.le (bn j) (capS j))
      (margin j) (hang j) le_rfl
  obtain ⟨η,hη,θ,hθ,cut⟩ := exists_frequent_cut_height (δ/2) (by positivity) (by linarith only [h1])
  have hv (j) : (V j).real Set.univ ≤ 1*(N j)^2 := by simp [V,N,flagMeasure_univ,m,b]
  obtain ⟨K,hK,A,hA,patch⟩ := cut k' n G V N f F neG hN hN' hM'.le boxG hc hγ cardG
    (fun j _ ha _ hb hn => sep_centers hc (margin j) ha hb hn) zero_le_one hv
    (fun j => inside_centers hc (margin j)) (fun j => inv_inj hc (margin j)) ang
    (fun j w _ ha => monotone_centers hc (margin j) w ha)
  let D := factor η
  let t := floorAt η k'
  have hD : 0<D := zero_lt_one.trans_le (le_max_left ..)
  have ht : 0<t := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨θ*t,by positivity,2*A/(1/M),by positivity,θ^2/(4*D*(K:ℝ))^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (Lmin D K), eventually_ge_atTop ⌈2*M⌉₊] with L hL hML
  apply (patch L hL).mono
  rintro j ⟨z,_,hv,hp⟩
  exact core_of_cut (S j) (T j) (E j) z hc hD hK hM' (Nat.ceil_le.mp hML) (capS j)
    (bn j) (hET j) (margin j) hv hp

end
end Erdos101.PhysicalPatch18
