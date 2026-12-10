import Submission.Proof.BuildShelf20

/-! Broad aligned exponent bands imply positive model gain, without limiting support measures. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Shell20
open Finset Filter
noncomputable section

lemma narrow {ι : Type*} [DecidableEq ι] (S : Finset ι) (w x : ι → ℝ) (K : ℕ) (hK : 0<K)
    {lo hi η : ℝ} (hl : 0≤lo) (hh : hi≤1) (he : 0<η) (hm : η ≤ ∑ p∈S, w p)
    (hx : ∀ p∈S, lo≤x p ∧ x p≤hi) :
    ∃ a ∈ Set.Icc lo hi, ∃ A ⊆ S, η / (K+1) ≤ ∑ p∈A,w p ∧ ∀ p∈A, a ≤ x p ∧ x p ≤ a+1/(K:ℝ) := by
  let ix (p : ι) := ⌊x p*K⌋₊
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  have hxr (p) (hp : p ∈ S) : ix p ∈ range (K+1) := mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le (by nlinarith [mul_le_mul_of_nonneg_right ((hx p hp).2.trans hh) hk.le])))
  let f (j : ℕ) := S.filter fun p ↦ ix p = j
  have de : ∑ i∈range (K+1), ∑ p∈f i,w p = ∑ p∈S,w p := sum_fiberwise_of_maps_to hxr w
  have hl' : (∑ _i∈range (K+1), (η/((K:ℝ)+1))) ≤ ∑ i∈range (K+1),∑ p∈f i,w p := by
    rw [de]
    simpa [mul_div_cancel₀ _ (show (K:ℝ)+1 ≠ 0 by positivity)] using hm
  obtain ⟨i,_,h⟩ := Finset.exists_le_of_sum_le (show (range (K+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩) hl'
  have hn : (f i).Nonempty := by
    by_contra! hem; rw [hem,sum_empty] at h; exact (div_pos he (by positivity)).not_ge h
  have lines (p) (hp : p ∈ f i) : (i:ℝ)/K ≤ x p ∧ x p ≤ (i:ℝ)/K + 1/K := by
    obtain ⟨hp₀,hd⟩ := mem_filter.mp hp; change ix p = i at hd
    have hlx := Nat.floor_le (mul_nonneg (hl.trans (hx p hp₀).1) hk.le)
    have hux := Nat.lt_floor_add_one (x p*K)
    change ((ix p):ℝ) ≤ _ at hlx; change _<((ix p):ℝ)+1 at hux
    rw [hd] at hlx hux
    exact ⟨(div_le_iff₀ hk).2 hlx,by rw [←add_div]; exact (le_div_iff₀ hk).2 hux.le⟩
  obtain ⟨p₀,h₀⟩ := hn
  refine ⟨max lo ((i:ℝ)/K),⟨le_max_left ..,max_le ((hx p₀ (mem_filter.mp h₀).1).1.trans (hx p₀ (mem_filter.mp h₀).1).2)
       ((lines p₀ h₀).1.trans (hx p₀ (mem_filter.mp h₀).1).2)⟩,f i,filter_subset ..,h,?_⟩
  intro p hp; exact ⟨max_le (hx p (mem_filter.mp hp).1).1 (lines p hp).1,
    (lines p hp).2.trans (by gcongr; exact le_max_right ..)⟩

lemma tune {ξ a t : ℝ} {K k : ℕ} (_hξ : 0<ξ) (hξ' : ξ≤1/8) (ha₀ : 0≤a) (ha : a≤1/4)
    (ht₀ : 0<t) (ht : t≤ξ/20) (hk : 1≤k*t) (hK : 0<K) (hw : (k+1)/(K:ℝ)≤ξ/8) :
    ∃ r : ℕ, r≤k ∧ 1/2-3*ξ/5 ≤ a+t*r ∧ (a+1/(K:ℝ))+(t+1/K)*r ≤ 1/2-3*ξ/8 := by
  let z := (1/2-ξ/2-a)/t
  have hz : 0≤z := div_nonneg (by linarith) ht₀.le
  let r := ⌊z⌋₊
  have hrle : (r:ℝ) ≤ z := Nat.floor_le hz
  have hrlo : z < r+1 := Nat.lt_floor_add_one z
  have e : r≤k := Nat.floor_le_of_le ((div_le_iff₀ ht₀).mpr (by linarith))
  have eK : (0:ℝ)<K := by exact_mod_cast hK
  have hδ : ((r:ℝ)+1) / K ≤ ξ/8 := (div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right e 1) eK.le).trans hw
  have hprod1 := (le_div_iff₀ ht₀).mp hrle
  have hprod2 := (div_lt_iff₀ ht₀).mp hrlo
  refine ⟨r,e,by linarith,?_⟩
  calc
    _ = (a+t*r) + ((r:ℝ)+1)/K := by ring
    _ ≤ _ := by linarith

/-- A single explicit uniform estimate from *broad* harmonic shelves and geometry of
scales. No support subtleties: the selected major shelf can vary freely with the row.
Use `n ≍ B log log Y` if `V = R (log Y)^B`; the model gain coefficient is independent of `B`. -/
theorem broad_gain {Y al ah ql qh ξ u : ℝ} {k K R U V : ℕ} (A Q E : Finset ℕ)
    (hY : 1<Y) (hξ : 0<ξ) (hξ' : ξ≤1/8) (hql : 0<ql) (hqh : qh≤ξ/20) (hsep : qh<al)
    (ha : ah≤1/4) (hk : 1≤k*ql) (hK : 0<K) (hmesh : (k+1)/(K:ℝ) ≤ ξ/8)
    (hu : 0<u) (hatom : (Y^min al ql)⁻¹ ≤ u) (htiny : (k+1)*(2*u)≤1/200)
    (hR : Y^(1/2-ξ/4) ≤ R) (hU : Y^(3*ξ/4)≤U) (hur : U≤R) (hV : 2*V≤Y^(1/2+ξ/10))
    (hp : ∀p∈A∪Q, Nat.Prime p ∧ p∉E) (hA : ∀p∈A, Y^al ≤ p ∧ (p:ℝ)≤Y^ah)
    (hQ : ∀p∈Q, Y^ql ≤ p ∧ (p:ℝ)≤Y^qh)
    (hsA : (K+1)*u ≤ ∑ p∈A,(p:ℝ)⁻¹) (hsQ : (K+1)*(2*(k+1)*u) ≤ ∑ p∈Q, (p:ℝ)⁻¹) :
    ∃ A' ⊆ A, u ≤ ∑ p∈A',(p:ℝ)⁻¹ ∧
      ∀ n : ℕ, 2^n*R ≤ V → n*(u^(k+1)/160) ≤ totMass (extra R V A' E U) := by
  classical
  let w (p : ℕ) := (p:ℝ)⁻¹
  let x (p : ℕ) := Real.logb Y (p:ℝ)
  have hy := zero_lt_one.trans hY
  have hrp (p) (hpq : p∈A∪Q) : Y^x p=(p:ℝ) := Real.rpow_logb hy hY.ne' (by exact_mod_cast (hp p hpq).1.pos)
  have hAx (p) (hp : p ∈ A) : al ≤ x p ∧ x p ≤ ah := by
    have h := hA p hp
    rw [← hrp p (mem_union_left Q hp)] at h
    exact ⟨(Real.rpow_le_rpow_left_iff hY).mp h.1,(Real.rpow_le_rpow_left_iff hY).mp h.2⟩
  have hQx (p) (hp : p ∈ Q) : ql ≤ x p ∧ x p ≤ qh := by
    have h := hQ p hp
    rw [← hrp p (mem_union_right A hp)] at h
    exact ⟨(Real.rpow_le_rpow_left_iff hY).mp h.1,(Real.rpow_le_rpow_left_iff hY).mp h.2⟩
  have hQpos : 0 < ((K:ℝ)+1)*(2*((k:ℝ)+1)*u) := by positivity
  have hnQ : Q.Nonempty := by by_contra! hem; simp [hem] at hsQ; linarith
  have hq0 : ql≤qh := let ⟨p,hp⟩ := hnQ; (hQx p hp).1.trans (hQx p hp).2
  have hal : 0≤al := (hql.trans_le hq0 |>.trans hsep).le
  obtain ⟨a,ha',A₀,hsubA,hMassA,hBinA⟩ := narrow A w x K hK hal (by linarith : ah ≤ 1) (by positivity) hsA hAx
  obtain ⟨t,ht',Q₀,hsubQ,hMassQ,hBinQ⟩ := narrow Q w x K hK hql.le (by linarith : qh ≤ 1) hQpos hsQ hQx
  obtain ⟨r,hr,hll,huu⟩ := tune hξ hξ' (hal.trans ha'.1) (ha'.2.trans ha) (hql.trans_le ht'.1) (ht'.2.trans hqh)
    (hk.trans (mul_le_mul_of_nonneg_left ht'.1 k.cast_nonneg)) hK hmesh
  have dr : Disjoint A Q := disjoint_left.mpr (fun p pA pQ ↦ hsep.not_ge ((hAx p pA).1.trans (hQx p pQ).2))
  have hgood (p) (h : p∈A₀∪Q₀) : p.Prime ∧ p∉E ∧ p≤R ∧ (p:ℝ)⁻¹ ≤ u := by
    have hh := (union_subset_union hsubA hsubQ) h
    have hh' : min al ql ≤ x p ∧ x p ≤ 1/4 := (mem_union.mp hh).elim (fun hp ↦
      ⟨(min_le_left ..).trans (hAx p hp).1,(hAx p hp).2.trans ha⟩) (fun hp ↦ ⟨(min_le_right ..).trans (hQx p hp).1,
      (hQx p hp).2.trans (by linarith)⟩)
    refine ⟨(hp p hh).1,(hp p hh).2,?_,?_⟩
    · exact_mod_cast (hrp p hh ▸ ((Real.rpow_le_rpow_of_exponent_le hY.le (hh'.2.trans (by linarith))).trans hR) : (p:ℝ)≤ R)
    · apply le_trans _ hatom
      exact inv_anti₀ (Real.rpow_pos_of_pos hy _) ((Real.rpow_le_rpow_of_exponent_le hY.le hh'.1).trans_eq (hrp p hh))
  let al' := ⌈Y^a⌉₊; let ah' := ⌊Y^(a+1/(K:ℝ))⌋₊
  let ql' := ⌈Y^t⌉₊; let qh' := ⌊Y^(t+1/(K:ℝ))⌋₊
  have hrange {G : Finset ℕ} {b : ℝ} (hsub : G ⊆ A∪Q) (hbin : ∀ p∈G, b≤x p ∧ x p≤b+1/K)
      (p) (hp : p∈G) : ⌈Y^b⌉₊≤p ∧ p≤⌊Y^(b+1/(K:ℝ))⌋₊ := by
    obtain ⟨h₁,h₂⟩ := hbin p hp
    exact ⟨Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hY.le h₁).trans_eq (hrp p (hsub hp))),
      Nat.le_floor ((hrp p (hsub hp)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hY.le h₂))⟩
  have hprod (b c : ℝ) : Y^b*(Y^c)^r = Y^(b+c*r) := by rw [Real.rpow_add hy,Real.rpow_mul_natCast hy.le]
  have hhprod : ah' * qh'^r ≤ R := by
    have h₁ := Nat.floor_le (Real.rpow_nonneg hy.le (a+1/(K:ℝ)))
    have h₂ := Nat.floor_le (Real.rpow_nonneg hy.le (t+1/(K:ℝ)))
    have h' : (ah':ℝ)*(qh':ℝ)^r ≤ (R:ℝ) := ((mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)).trans_eq (hprod _ _)).trans <|
      (Real.rpow_le_rpow_of_exponent_le hY.le (huu.trans (by linarith))).trans hR
    exact_mod_cast h'
  have hlprod : 2*V≤U*(al'*ql'^r) := by
    have h₁ := Nat.le_ceil (Y^a)
    have h₂ := Nat.le_ceil (Y^t)
    have h' : (2:ℝ)*V ≤ U*((al':ℝ)*(ql':ℝ)^r) := calc
      _ ≤ _ := hV
      _ ≤ Y^(3*ξ/4+(a+t*r)) := Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
      _ = Y^(3*ξ/4)*(Y^a*(Y^t)^r) := by rw [hprod,Real.rpow_add hy]
      _ ≤ _ := mul_le_mul hU (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity) (by positivity)) (by positivity) (by positivity)
    exact_mod_cast h'
  have ku : 0 < (K:ℝ)+1 := by positivity
  have hbase := two_shelf_gain A₀ Q₀ E r al' ah' ql' qh' R U V u (by exact_mod_cast (Real.rpow_pos_of_pos hy _).trans_le hR) hur hu.le hgood
    (dr.mono hsubA hsubQ) (hrange (hsubA.trans subset_union_left) hBinA) (hrange (hsubQ.trans subset_union_right) hBinQ)
    (by simpa [mul_div_cancel_left₀ _ ku.ne'] using hMassA) (by
      have hrr : (r:ℝ) ≤ k := by exact_mod_cast hr
      apply le_trans _ hMassQ
      rw [mul_div_cancel_left₀ _ ku.ne']; nlinarith [mul_le_mul_of_nonneg_right hrr hu.le])
    (by calc
      _ ≤ (k+1)*(2*u) := by gcongr
      _ ≤ _ := htiny) hhprod hlprod
  obtain ⟨A',hs,hM,ht⟩ := hbase
  have u1 : u ≤ 1 := by nlinarith only [htiny,mul_nonneg k.cast_nonneg hu.le]
  exact ⟨A',hs.trans hsubA,hM,fun n hn ↦ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hu.le u1 (Nat.succ_le_succ hr)) (by norm_num))
    n.cast_nonneg).trans (ht n hn)⟩

end
end Erdos970.Shell20
