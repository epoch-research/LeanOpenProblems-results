import Mathlib


namespace HNTriple

open Filter Real
open scoped Topology

-- For n = 6m + 5, this half-angle equals π(m + 1)/n.
private noncomputable def starAngle (n : ℕ) : ℝ := π / 6 + (π / 6) / n

private noncomputable def starRadius (n : ℕ) : ℝ := (2 * sin (starAngle n))⁻¹

private theorem tendsto_star_height :
    Tendsto (fun n : ℕ ↦ √(1 - starRadius n ^ 2)) atTop (𝓝 0) := by
  have ha : Tendsto starAngle atTop (𝓝 (π / 6)) := by
    unfold starAngle
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (π / 6)).const_add (π / 6)
  have hc : Tendsto (fun n ↦ 2 * sin (starAngle n)) atTop (𝓝 1) := by
    simpa [Function.comp_def, sin_pi_div_six] using
      ((continuous_sin.tendsto (π / 6)).comp ha).const_mul 2
  have hr : Tendsto starRadius atTop (𝓝 1) := by
    unfold starRadius
    simpa only [inv_one] using hc.inv₀ one_ne_zero
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hr.pow 2)).sqrt

private theorem exp_pow_of_full_turns (n k : ℕ) (θ : ℝ)
    (hθ : (n : ℝ) * θ = k * (2 * π)) : Complex.exp (Complex.I * θ) ^ n = 1 := by
  have hc : (n : ℂ) * θ = k * (2 * (π : ℂ)) := by exact_mod_cast hθ
  rw [← Complex.exp_nat_mul, mul_left_comm, hc, mul_comm Complex.I, mul_assoc,
    Complex.exp_nat_mul_two_pi_mul_I]

theorem exists_star_radius (D : ℝ) (hD : 0 < D) :
    ∃ (n : ℕ) (r s : ℝ) (z : ℂ), Odd n ∧ 0 < r ∧ 0 < s ∧ 2 * s < D ∧
      s ^ 2 + r ^ 2 = 1 ∧ ‖z‖ = 1 ∧ z ^ n = 1 ∧ r * ‖z - 1‖ = 1 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (tendsto_star_height.eventually_lt_const (half_pos hD))
  let n := 6 * m + 5
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by dsimp [n]; omega)
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn
  have hsmall := hm n (by dsimp [n]; omega)
  -- The half-angle is strictly above π/6, but still in the increasing part of sine.
  have hlo : π / 6 < starAngle n := lt_add_of_pos_right _ (div_pos (by positivity) hn₀)
  have hhi : starAngle n ≤ π / 2 := by
    unfold starAngle
    linarith [div_le_self (show 0 ≤ π / 6 by positivity) hn, pi_pos]
  have hc : 1 < 2 * sin (starAngle n) := by
    have h := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hhi hlo
    rw [sin_pi_div_six] at h
    linarith
  have hc₀ := zero_lt_one.trans hc
  have hr : 0 < starRadius n := inv_pos.mpr hc₀
  have hr' : starRadius n < 1 := inv_lt_one_of_one_lt₀ hc
  have hs : 0 < 1 - starRadius n ^ 2 := sub_pos.mpr (pow_lt_one₀ hr.le hr' (by decide))
  let z := Complex.exp (Complex.I * ((2 * starAngle n : ℝ) : ℂ))
  refine ⟨n, starRadius n, √(1 - starRadius n ^ 2), z, ⟨3 * m + 2, by dsimp [n]; omega⟩,
    hr, sqrt_pos.mpr hs, ?_, ?_, Complex.norm_exp_I_mul_ofReal _, ?_, ?_⟩
  · linarith
  · rw [sq_sqrt hs.le, sub_add_cancel]
  · apply exp_pow_of_full_turns n (m + 1) (2 * starAngle n)
    rw [mul_left_comm (n : ℝ) 2, starAngle, mul_add, mul_div_cancel₀ _ hn₀.ne']
    push_cast [n]
    ring
  · dsimp only [z]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * starAngle n / 2 = starAngle n by ring,
      Real.norm_of_nonneg hc₀.le]
    exact inv_mul_cancel₀ hc₀.ne'

end HNTriple



namespace HNTriple

open Set

/-- A continuous injection of the circle cannot send a whole open neighborhood into
a totally disconnected set. -/
private theorem dense_avoid_circle {Y : Type*} [TopologicalSpace Y] (f : Circle → Y)
    (hf : Continuous f) (hinj : Function.Injective f) {s : Set Y}
    (hs : IsTotallyDisconnected s) : Dense (f ⁻¹' s)ᶜ := by
  have hlc : LocallyConnectedSpace Circle :=
    Circle.isAddQuotientCoveringMap_exp.isCoinducing.locallyConnectedSpace
  let : Nontrivial Circle := ⟨⟨-1, 1, Circle.neg_ne_self 1⟩⟩
  rw [← interior_eq_empty_iff_dense_compl, eq_empty_iff_forall_notMem]
  intro r hr
  obtain ⟨V, hVs, hVopen, hrV, hVconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp hlc r _
      (mem_interior_iff_mem_nhds.mp hr)
  have hVsing : V.Subsingleton := subsingleton_of_image hinj V
    (hs _ (image_subset_iff.mpr hVs) (hVconn.isPreconnected.image f hf.continuousOn))
  exact not_isOpen_singleton r (hVsing.eq_singleton_of_mem hrV ▸ hVopen)

open Classical in
/-- On every translated unit circle, directions hitting at most two of the five closed
sets are dense if every intersection of three distinct sets is totally disconnected. -/
theorem rare_of_triple_disconnected {F : Fin 5 → Set ℂ} (hclosed : ∀ i, IsClosed (F i))
    (hthree : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → IsTotallyDisconnected (F i ∩ F j ∩ F k))
    (x : ℂ) : Dense {r : Circle | (Finset.univ.filter (fun i => x + (r : ℂ) ∈ F i)).card ≤ 2} := by
  let f (r : Circle) : ℂ := x + (r : ℂ)
  have hf : Continuous f := continuous_const.add continuous_subtype_val
  have hinj : Function.Injective f := fun _ _ h ↦ Circle.coe_injective (add_left_cancel h)
  let T := {t : Fin 5 × Fin 5 × Fin 5 // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
  let good : T → Set Circle := fun ⟨(i, j, k), _⟩ ↦ (f ⁻¹' (F i ∩ F j ∩ F k))ᶜ
  have heach (t : T) : IsOpen (good t) ∧ Dense (good t) := by
    obtain ⟨⟨i, j, k⟩, hij, hik, hjk⟩ := t
    exact ⟨(IsClosed.preimage hf (((hclosed i).inter (hclosed j)).inter (hclosed k))).isOpen_compl,
      dense_avoid_circle f hf hinj (hthree i j k hij hik hjk)⟩
  have hall : Dense (⋂ t, good t) := by
    rw [← sInter_range]
    exact (finite_range good).dense_sInter
      (forall_mem_range.mpr fun t ↦ (heach t).1) (forall_mem_range.mpr fun t ↦ (heach t).2)
  refine hall.mono ?_
  intro r hr
  rw [mem_ofPred_eq]
  apply le_of_not_gt
  intro hcard
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hcard
  have hout : f r ∉ F i ∩ F j ∩ F k := mem_iInter.mp hr ⟨(i, j, k), hij, hik, hjk⟩
  exact hout
    ⟨⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩, (Finset.mem_filter.mp hk).2⟩

end HNTriple


/-!
A continuum of common limit points of three open colors sweeps a forbidden region
containing an entire odd equilateral star and its small translates.
-/

namespace HNTriple
open Set Filter
open scoped Topology ComplexConjugate

private theorem open_closure_unitFree {A : Set ℂ} (hA : IsOpen A)
    (hf : ∀ p∈A, ∀ q∈A, ‖p-q‖ ≠ 1) {p q : ℂ} (hp : p∈A) (hq : q∈closure A) :
    dist p q ≠ 1 := by
  intro h
  have hO : IsOpen ((fun z : ℂ ↦ p + (z-q)) ⁻¹' A) :=
    hA.preimage (by fun_prop)
  obtain ⟨z,hz',hz⟩ := mem_closure_iff.mp hq _ hO (by simpa using hp)
  apply hf _ hz' z hz
  change ‖p+(z-q)-z‖=1
  rw [show p+(z-q)-z=p-q by abel]
  simpa only [dist_eq_norm_sub] using h

private theorem odd_re_nonzero {z : ℂ} {n : ℕ} (hn : Odd n) (hz : z^n=1) : z.re ≠ 0 := by
  intro hh
  have hc : conj z = -z := Complex.ext (by simp [hh]) (by simp)
  have he : conj z ^ n = 1 := by rw [← map_pow, hz, map_one]
  rw [hc, hn.neg_pow, hz] at he
  norm_num at he

/-- Inside/outside test for the two unit disks with prescribed midpoint offset. -/
private def crosses (a b : ℂ) : Set ℂ :=
  {x | dist x a < 1 ∧ 1 < dist x b} ∪ {x | dist x b < 1 ∧ 1 < dist x a}

private theorem open_crosses (a b : ℂ) : IsOpen (crosses a b) := by
  have hlt (c : ℂ) : IsOpen {x : ℂ | dist x c < 1} :=
    isOpen_lt (f := fun x : ℂ ↦ dist x c) (g := fun _ : ℂ ↦ (1:ℝ)) (by fun_prop) continuous_const
  have hgt (c : ℂ) : IsOpen {x : ℂ | 1 < dist x c} :=
    isOpen_lt (f := fun _ : ℂ ↦ (1:ℝ)) (g := fun x : ℂ ↦ dist x c) continuous_const (by fun_prop)
  exact ((hlt a).inter (hgt b)).union ((hlt b).inter (hgt a))

private theorem crosses_image {K : Set ℂ} (hK : IsPreconnected K) {a b x : ℂ}
    (ha : a∈K) (hb : b∈K) (hx : x∈crosses a b) : ∃ y∈K, dist x y = 1 := by
  have h : ContinuousOn (dist x) K := (continuous_const.dist continuous_id).continuousOn
  rcases hx with h'|h'
  · exact hK.intermediate_value ha hb h ⟨h'.1.le,h'.2.le⟩
  · exact hK.intermediate_value hb ha h ⟨h'.1.le,h'.2.le⟩

private theorem norm_shift_sq {s r : ℝ} {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(s:ℂ)+(r:ℂ)*w‖^2 = s^2+r^2+2*s*r*w.re := by
  have hw' : Complex.normSq w = 1 := by simp [Complex.normSq_eq_norm_sq, hw]
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, hw']
  simp [Complex.normSq_ofReal, Complex.mul_re]
  ring

private theorem star_walk (a b : ℂ) (n : ℕ) (r s : ℝ) (z : ℂ)
    (hab : dist a b = 2*s) (hn : Odd n) (hr : 0 < r) (hs : 0 < s)
    (he : s^2+r^2=1) (hz : ‖z‖=1) (hp : z^n=1) (hc : r*‖z-1‖=1) :
    ∃ p : ℕ → ℂ, p n = p 0 ∧ (∀ j, dist (p (j+1)) (p j) = 1) ∧
      ∀ j, p j ∈ crosses a b := by
  let d : ℝ := 2*s
  have hd : 0 < d := by dsimp [d]; positivity
  let u := (b-a)/(d:ℂ)
  have hu : ‖u‖=1 := by
    dsimp [u]
    rw [norm_div, ← dist_eq_norm_sub, dist_comm, hab, Complex.norm_real,
      Real.norm_of_nonneg hd.le]
    exact div_self hd.ne'
  let L (w : ℂ) := a + u*w
  have hL (x y : ℂ) : dist (L x) (L y) = ‖x-y‖ := by
    rw [dist_eq_norm_sub]; dsimp [L]; rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hu, one_mul]
  have hLa : a = L 0 := by simp [L]
  have hLb : b = L (d:ℂ) := by
    have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simp [L,u,hd']
  let p (j : ℕ) := L ((s:ℂ)+(r:ℂ)*z^j)
  refine ⟨p,by simp [p,hp],?_,?_⟩
  · intro j
    dsimp only [p]; rw [hL, pow_succ, add_sub_add_left_eq_sub,
      show (r:ℂ)*(z^j*z) - (r:ℂ)*z^j = (r:ℂ)*z^j*(z-1) by ring,
      norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]; exact hc
  · intro j
    have hw : ‖z^j‖=1 := by simp [norm_pow,hz]
    have ht : (z^j)^n=1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hp, one_pow]
    have hnc : (z^j).re ≠ 0 := odd_re_nonzero hn ht
    have hx : dist (p j) a ^ 2 = 1 + 2*s*r*(z^j).re := by
      dsimp only [p]
      rw [hLa, hL, sub_zero, norm_shift_sq hw, he]
    have hy : dist (p j) b ^ 2 = 1 - 2*s*r*(z^j).re := by
      dsimp only [p]
      rw [hLb, hL, show (s:ℂ)+(r:ℂ)*z^j-(d:ℂ) = ↑(-s:ℝ)+(r:ℂ)*z^j by
        dsimp only [d]; push_cast; ring, norm_shift_sq hw]; nlinarith
    by_cases h : (z^j).re < 0
    · left
      have h0 : 2*s*r*(z^j).re < 0 := mul_neg_of_pos_of_neg (by positivity) h
      exact ⟨by nlinarith [dist_nonneg (x:=p j) (y:=a)],by nlinarith [dist_nonneg (x:=p j) (y:=b)]⟩
    · right
      have hp0 : 0 < (z^j).re := lt_of_le_of_ne (le_of_not_gt h) hnc.symm
      have h0 : 0 < 2*s*r*(z^j).re := by positivity
      exact ⟨by nlinarith [dist_nonneg (x:=p j) (y:=b)],by nlinarith [dist_nonneg (x:=p j) (y:=a)]⟩

private theorem shift_into {ι : Type*} [Fintype ι] (p : ι → ℂ)
    {U W : Set ℂ} (hU : Dense U) (hUo : IsOpen U) (hWo : IsOpen W) (hW : ∀i, p i∈W) :
    ∃ t : ℂ, ∀ i, p i+t ∈ W ∩ U := by
  let S (A : Set ℂ) := ⋂ i, (fun t : ℂ ↦ p i + t) ⁻¹' A
  have hop (A : Set ℂ) (hA : IsOpen A) : IsOpen (S A) :=
    isOpen_iInter_of_finite fun i ↦ hA.preimage (by fun_prop)
  have hden : Dense (S U) := dense_iInter_of_isOpen
    (fun i ↦ hUo.preimage (by fun_prop)) (fun i ↦ hU.preimage (isOpenMap_add_left (p i)))
  have hm : (0 : ℂ) ∈ S W := mem_iInter.mpr fun i ↦ by simpa using hW i
  obtain ⟨t,htw,htu⟩ := hden.inter_open_nonempty _ (hop W hWo) ⟨_, hm⟩
  exact ⟨t,fun i ↦ ⟨mem_iInter.mp htw i,mem_iInter.mp htu i⟩⟩

private theorem odd_walk_false {P : ℕ→Prop} {n : ℕ} (hn : Odd n)
    (hstep : ∀ j < n, (P (j+1) ↔ ¬P j)) (hend : P n ↔ P 0) : False := by
  obtain ⟨k,rfl⟩ := hn
  have he (j : ℕ) (hj : j ≤ k) : P (2*j) ↔ P 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2*(j+1)=2*j+1+1 by omega,hstep _ (by omega),hstep _ (by omega),not_not]
      exact ih (by omega)
  apply iff_not_self (a:=P 0)
  exact hend.symm.trans ((hstep _ (by omega)).trans (not_congr (he k le_rfl)))

private theorem five_indices : ∀ i j k : Fin 5, i≠j → i≠k → j≠k → ∃ u v : Fin 5,
    ∀ c : Fin 5, c=i ∨ c=j ∨ c=k ∨ c=u ∨ c=v := by decide

/-- For any dense open partial proper 5-coloring of the planar unit-distance graph,
three distinct closed color supports have totally disconnected common intersection. -/
theorem triple_disconnected {O : Fin 5 → Set ℂ} (hO : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hf : ∀ i, ∀ z∈O i, ∀ w∈O i, ‖z-w‖ ≠ 1)
    (i j k : Fin 5) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    IsTotallyDisconnected (closure (O i) ∩ closure (O j) ∩ closure (O k)) := by
  intro K hsub hK a ha b₀ hb₀
  by_contra hab₀
  have hD : 0 < dist a b₀ := dist_pos.mpr hab₀
  obtain ⟨n,r,s,z,hn,hr,hs,hsm,he,hz,hp,hc⟩ := exists_star_radius _ hD
  have hdist : ContinuousOn (dist a) K := (continuous_const.dist continuous_id).continuousOn
  have hI : 2*s ∈ Icc (dist a a) (dist a b₀) := ⟨by simp only [dist_self]; positivity,hsm.le⟩
  obtain ⟨b,hb,hab⟩ := hK.intermediate_value ha hb₀ hdist hI
  obtain ⟨p,hclose,hstep,hmem⟩ := star_walk a b n r s z hab hn hr hs he hz hp hc
  obtain ⟨t,ht⟩ := shift_into (p := fun l : Fin (n+1) ↦ p l.val) hd (isOpen_iUnion hO)
    (open_crosses a b) (fun l ↦ hmem l.val)
  obtain ⟨u,v,huv⟩ := five_indices i j k hij hik hjk
  have avail (l : ℕ) (hl : l≤n) : p l+t ∈ O u ∨ p l+t ∈ O v := by
    obtain ⟨hw,ho⟩ := ht ⟨l,by omega⟩
    obtain ⟨y,hy,hxy⟩ := crosses_image hK ha hb hw
    obtain ⟨c,hc⟩ := mem_iUnion.mp ho
    have hnot (hsup : y ∈ closure (O c)) : False :=
      open_closure_unitFree (hO c) (hf c) hc hsup hxy
    rcases huv c with e|e|e|e|e
    · exact (hnot (e ▸ (hsub hy).1.1)).elim
    · exact (hnot (e ▸ (hsub hy).1.2)).elim
    · exact (hnot (e ▸ (hsub hy).2)).elim
    · exact Or.inl (e ▸ hc)
    · exact Or.inr (e ▸ hc)
  let P l := p l+t ∈ O u
  have no (l : ℕ) (c : Fin 5) (h1 : p (l+1)+t∈O c) (h2 : p l+t∈O c) : False := by
    apply hf c _ h1 _ h2
    simpa [dist_eq_norm_sub] using hstep l
  apply odd_walk_false (P:=P) hn _ (by dsimp [P]; rw [hclose])
  intro l hl
  constructor
  · exact fun h1 h2 ↦ no l u h1 h2
  · intro h2
    by_contra h1
    exact no l v ((avail _ (by omega)).resolve_left h1) ((avail _ hl.le).resolve_left h2)

open Classical in
/-- Regular angles with at most two incident closed hues are dense on every circle. -/
theorem rare {O : Fin 5 → Set ℂ} (hO : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hf : ∀ i, ∀ z∈O i, ∀ w∈O i, ‖z-w‖ ≠ 1) (x : ℂ) :
    Dense {r : Circle | (Finset.univ.filter (fun i => x+(r:ℂ)∈closure (O i))).card ≤ 2} :=
  rare_of_triple_disconnected (fun _ ↦ isClosed_closure) (triple_disconnected hO hd hf) x

end HNTriple
