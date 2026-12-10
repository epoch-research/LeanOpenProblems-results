import Submission.RRBlocks16

/-! RRAnyPlace16. -/


namespace Erdos101.RRAnyPlace16

open TauCeti TauCeti.AlgebraicGeometry RRSwitch16 RRBlocks16

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private def roundUp (B d : ℤ) := -((-B)/d)

private lemma round_spec (B d : ℤ) (hd : 0 < d) :
    B ≤ roundUp B d * d ∧ roundUp B d * d < B+d := by
  unfold roundUp; rw [neg_mul]
  have := Int.ediv_mul_add_emod (-B) d
  have := Int.emod_nonneg (-B) hd.ne'
  have := Int.emod_lt_of_pos (-B) hd
  omega

private theorem exists_nonzero_rr (hF : IsFunctionField k F) (D : Divisor k F)
    (hD : (genus k F : ℤ) ≤ Divisor.degree D) : ∃ q : Fˣ, 0 ≤ Divisor.principal hF q + D := by
  have hdim := Divisor.degree_add_one_sub_genus_le_dim hF D
  have hne := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega)
  obtain ⟨x,hx,hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  exact ⟨Units.mk0 x hx0, (mem_riemannRochSpace_units_iff hF).mp hx⟩

theorem switch (hF : IsFunctionField k F) (P : Place k F) {ι : Type*} (m : ι → Divisor k F) :
    ∃ s : ι → Fˣ, ∀ i j a,
      Divisor.degree (Divisor.poles hF (s i*a / s j)) ≤
        (genus k F : ℤ) + P.degree - 1 + mass (m i - m j - Divisor.principal hF a) := by
  classical
  let d := (P.degree : ℤ)
  have hd : 0 < d := Int.natCast_pos.mpr (P.one_le_degree_of_isFunctionField hF)
  let t := fun i ↦ roundUp ((genus k F : ℤ) - Divisor.degree (m i)) d
  let D₀ := fun i ↦ m i+t i • WeilDivisor.ofPoint P
  have hg (i) : genus k F ≤ Divisor.degree (D₀ i) ∧ Divisor.degree (D₀ i) < (genus k F : ℤ)+d := by
    simp only [D₀,map_add, Divisor.degree_zsmul, Divisor.degree_ofPoint]
    have hs := round_spec ((genus k F : ℤ)-Divisor.degree (m i)) d hd
    change _ ≤ Divisor.degree (m i) + t i*d ∧ Divisor.degree (m i) + t i*d < _
    dsimp only [t]; omega
  choose s hs using fun i ↦ exists_nonzero_rr hF (D₀ i) (hg i).1
  refine ⟨s,fun i j a ↦ ?_⟩
  let E := fun i ↦ Divisor.principal hF (s i)+D₀ i
  have hE (i) : mass (E i) = Divisor.degree (m i)+t i*d := by
    rw [mass_of_nonneg (hs i)]
    simp [D₀, d, Divisor.degree_principal]
  have hb (i) : mass (E i) < (genus k F : ℤ)+d := by
    rw [mass_of_nonneg (hs i), map_add, Divisor.degree_principal, zero_add]
    exact (hg i).2
  let D := m i-m j-Divisor.principal hF a
  have hdd : Divisor.degree D = Divisor.degree (m i) - Divisor.degree (m j) := by
    simp only [D, map_sub, Divisor.degree_principal, sub_zero]
  have hid : Divisor.principal hF (s i*a / s j) = -D+(E i-E j)+(t j-t i) • WeilDivisor.ofPoint P := by
    rw [Divisor.principal_div,Divisor.principal_mul]
    simp only [D,E,D₀,sub_zsmul]; abel
  have ha : mass (Divisor.principal hF (s i*a / s j)) ≤ mass D + (mass (E i)+mass (E j))+|(t j-t i)*d| := calc
    _ = _ := congrArg mass hid
    _ ≤ (mass (-D) + mass (E i - E j)) + mass ((t j-t i) • WeilDivisor.ofPoint P) :=
      (mass_add_le _ _).trans (add_le_add_left (mass_add_le _ _) _)
    _ ≤ _ := by
      rw [mass_neg,mass_zsmul_ofPoint,abs_mul, abs_of_pos hd]
      exact add_le_add_left (add_le_add_right (mass_sub_le ..) _) _
  have hdelta : (t j-t i)*d = Divisor.degree D+(mass (E j)-mass (E i)) := by
    rw [sub_mul,hdd,hE i,hE j]; omega
  rw [mass_principal,hdelta] at ha
  have he₁ := abs_add_le (Divisor.degree D) (mass (E j) - mass (E i))
  have he₂ := abs_degree_le_mass D
  have hj := hb j
  have hi := hb i
  change _ ≤ (genus k F : ℤ)+d-1+mass D
  rcases le_total (mass (E i)) (mass (E j)) with hh|hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at he₁; omega
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at he₁; omega

theorem denominator (hF : IsFunctionField k F) (P : Place k F) {ι : Type*}
    (S : Finset ι) (a : ι → Fˣ) :
    ∃ H : ℤ, 0 ≤ H ∧ H*P.degree < (genus k F : ℤ)+(∑ i∈S, (height hF (a i) : ℤ))+P.degree ∧
    ∃ q : Fˣ, (q : F) ∈ riemannRochSpace (H • WeilDivisor.ofPoint P) ∧
      ∀ i∈S, (a i : F)*q ∈ riemannRochSpace (H • WeilDivisor.ofPoint P) := by
  classical
  let d := (P.degree : ℤ)
  have hd : 0 < d := Int.natCast_pos.mpr (P.one_le_degree_of_isFunctionField hF)
  let T := ∑ i ∈ S, Divisor.poles hF (a i)
  let B := (genus k F : ℤ)+Divisor.degree T
  let H := roundUp B d
  have hH := round_spec B d hd
  change B ≤ H*d ∧ H*d < B+d at hH
  have hp0 (i) : 0 ≤ Divisor.poles hF (a i) :=
    WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_poles hF _)
  have ht0 : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ hp0 i
  have hB : 0 ≤ B := add_nonneg (Int.natCast_nonneg _) (Divisor.degree_nonneg ht0)
  have hH₀ : 0 ≤ H := by
    by_contra! hn; have := mul_neg_of_neg_of_pos hn hd; omega
  have hB' : B = (genus k F : ℤ) + (∑ i∈S, (height hF (a i) : ℤ)) := by simp [B,T]
  have hpole (i) (hi : i∈S) : Divisor.poles hF (a i) ≤ T := Finset.single_le_sum (fun j _ ↦ hp0 j) hi
  have hdeg : (genus k F : ℤ) ≤ Divisor.degree (H • WeilDivisor.ofPoint P - T) := by
    rw [map_sub,Divisor.degree_zsmul,Divisor.degree_ofPoint]
    have := hH.1; dsimp only [B,d] at this; omega
  obtain ⟨q,hq⟩ := exists_nonzero_rr hF _ hdeg
  refine ⟨H,hH₀,by rw [← hB']; exact hH.2,q, (mem_riemannRochSpace_units_iff hF).mpr ?_, fun i hi ↦ ?_⟩
  · exact le_trans hq (add_le_add_right (sub_le_self _ ht0) _)
  · change ((a i * q : Fˣ) : F) ∈ _
    rw [mem_riemannRochSpace_units_iff hF,Divisor.principal_mul,←Divisor.zeros_sub_poles hF]
    have hz : 0 ≤ Divisor.zeros hF (a i) := WeilDivisor.isEffective_iff_zero_le.mp (Divisor.isEffective_zeros hF _)
    have hh := add_nonneg (add_nonneg hz (sub_nonneg.mpr (hpole i hi))) hq
    have he : Divisor.zeros hF (a i) + (T-Divisor.poles hF (a i)) +
        (Divisor.principal hF q+(H • WeilDivisor.ofPoint P - T)) =
        Divisor.zeros hF (a i)-Divisor.poles hF (a i)+Divisor.principal hF q+H • WeilDivisor.ofPoint P := by abel
    rw [he] at hh; exact hh

private theorem dim_bounds (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (P : Place k F)
    (n : ℤ) (hn : 0 ≤ n) : let D : Divisor k F := n • WeilDivisor.ofPoint P
    n*P.degree +1-genus k F ≤ (D.dim : ℤ) ∧ (D.dim : ℤ) ≤ n*P.degree+1 := by
  intro D
  have heff : 0 ≤ D := zsmul_nonneg (WeilDivisor.isEffective_iff_zero_le.mp (WeilDivisor.isEffective_ofPoint _)) hn
  have hd : Divisor.degree D = n*P.degree := by simp [D]
  exact ⟨by simpa only [hd] using Divisor.degree_add_one_sub_genus_le_dim hF D,
    by simpa only [posPart_eq_self.mpr heff,hd] using Divisor.dim_le_degree_posPart_add_one hF hex D⟩

theorem spread (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (P : Place k F)
    (r s : ℕ) (hr : 9*genus k F + 8*s + 4*P.degree ≤ r*P.degree) (a c : Fˣ)
    (ha : height hF (a : F) ≤ s) (hc : height hF (c : F) ≤ s)
    {V : Type*} [AddCommGroup V] [Module F V] [Module k V] [IsScalarTower k F V]
    (x y z : V) (hz : z = (a : F) • x + (c : F) • y) :
    let D : Divisor k F := (r : ℤ) • WeilDivisor.ofPoint P
    2 * Module.finrank k (block D x ⊔ block D y ⊔ block D z : Submodule k V) ≤ 5*D.dim := by
  intro D
  let u : Fin 2 → Fˣ := ![a,c]
  obtain ⟨H,hH,hdeg,q,hq,hu⟩ := denominator hF P Finset.univ u
  let E : Divisor k F := H • WeilDivisor.ofPoint P
  have hcost : H*P.degree < (genus k F : ℤ) + (height hF (a : F) + (height hF (c : F) : ℤ)) + P.degree := by
    simpa [u,Fin.sum_univ_two] using hdeg
  have hab : (q : F) * a ∈ riemannRochSpace E := by simpa [u,E,mul_comm] using hu 0 (Finset.mem_univ _)
  have hcb : (q : F) * c ∈ riemannRochSpace E := by simpa [u,E,mul_comm] using hu 1 (Finset.mem_univ _)
  let U := block (D+E) ((q : F)⁻¹ • x)
  let W := block (D+E) ((q : F)⁻¹ • y)
  have : FiniteDimensional k U := block_finite hF _ _
  have : FiniteDimensional k W := block_finite hF _ _
  have hle : block D x ⊔ block D y ⊔ block D z ≤ U ⊔ W := block_triple_le hq hab hcb hz
  have hdim := Submodule.finrank_mono hle
  have he := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hU : Module.finrank k U ≤ (D+E).dim := finrank_block_le hF _ _
  have hW : Module.finrank k W ≤ (D+E).dim := finrank_block_le hF _ _
  have hd : (r : ℤ)*P.degree+1-genus k F ≤ D.dim := (dim_bounds hF hex P r (Int.natCast_nonneg _)).1
  have hde := (dim_bounds hF hex P ((r : ℤ)+H) (add_nonneg (Int.natCast_nonneg _) hH)).2
  rw [add_zsmul, add_mul] at hde
  change ((D+E).dim : ℤ) ≤ (r : ℤ)*P.degree + H*P.degree+1 at hde
  have hr' : 9*(genus k F : ℤ)+8*(s : ℤ)+4*P.degree ≤ (r : ℤ)*P.degree := by exact_mod_cast hr
  omega

end Erdos101.RRAnyPlace16

