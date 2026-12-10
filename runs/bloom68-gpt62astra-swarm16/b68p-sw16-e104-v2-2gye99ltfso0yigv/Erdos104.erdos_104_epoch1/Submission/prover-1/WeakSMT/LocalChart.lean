import Submission.WeakSMT.DiscTools

namespace Erdos104.Disc
open MvPolynomial
open Fuchs (val₂)
noncomputable abbrev Biv (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R
variable {F K : Type*} [Field F] [Field K]
local notation "R" => PowerSeries F
local notation "L" => LaurentSeries F
local notation "emb" => HahnSeries.ofPowerSeries ℤ F
local notation "Δ" => LaurentSeries.derivative F
local notation "π" => (PowerSeries.X : R)

noncomputable def shift {S : Type*} [CommRing S] (y v lam : S) : Biv S →ₐ[S] Biv S :=
  bind₁ ![C y + X 0,C v + C lam * X 1]

lemma val_shift {S : Type*} [CommRing S] (p : Biv S) (y v lam x u : S) :
    val₂ (shift y v lam p) x u = val₂ p (y+x) (v+lam*u) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [shift,val₂]
  | add f g h₁ h₂ => simp only [val₂,map_add] at h₁ h₂ ⊢; rw [h₁,h₂]
  | mul_X f i hf =>
    simp only [val₂,map_mul] at hf ⊢
    rw [hf]
    have hi : i=0 ∨ i=1 := by fin_cases i <;> decide
    rcases hi with rfl|rfl <;> simp [shift]

lemma pderiv_shift {S : Type*} [CommRing S] (p : Biv S) (y v lam : S) :
    pderiv 1 (shift y v lam p) = C lam * shift y v lam (pderiv 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add f g h₁ h₂ => simp [h₁,h₂,mul_add]
  | mul_X f i hf =>
    have hi : i=0 ∨ i=1 := by fin_cases i <;> decide
    rcases hi with rfl|rfl
    · simp [shift] at hf ⊢; rw [hf]; ring
    · simp [shift] at hf ⊢; rw [hf]; ring

lemma val_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (p : Biv A) (x y : A) :
    val₂ (map f p) (f x) (f y) = f (val₂ p x y) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [val₂]
  | add p q hp hq => simp only [val₂,map_add] at hp hq ⊢; rw [hp,hq]
  | mul_X p i hp =>
    simp only [val₂,map_mul, map_X,eval_X] at hp ⊢
    rw [hp]
    have hi : i=0 ∨ i=1 := by fin_cases i <;> decide
    rcases hi with rfl|rfl <;> simp

lemma clear_local (p : Biv L) :
    ∃ (N : ℕ) (q : Biv R), map emb q = C (emb (π^N))*p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    let N := (-c.order).toNat
    have hh : 0 ≤ (emb (π^N)*c).order := by
      rcases eq_or_ne c 0 with rfl|hn
      · simp
      · rw [scale_order_mul hn]; dsimp [N]; omega
    obtain ⟨r,hr⟩ : ∃ r : R, emb r = emb (π^N)*c := ⟨_,(positive_part hh).symm⟩
    exact ⟨N,C r,by rw [map_C,← map_mul,hr]⟩
  | add p q hp hq =>
    obtain ⟨m,u,hu⟩ := hp
    obtain ⟨n,v,hv⟩ := hq
    refine ⟨m+n,C (π^n)*u + C (π^m)*v,?_⟩
    rw [map_add, map_mul,map_mul,map_C,map_C,hu,hv,pow_add,map_mul,map_mul]
    ring
  | mul_X p i hp =>
    obtain ⟨m,u,hu⟩ := hp
    refine ⟨m,u*X i,?_⟩
    rw [map_mul,map_X,hu,mul_assoc]

/-- The affine germ at a single smooth place. The finite ramification and
product-formula conditions involve several such places and are kept separate. -/
structure Chart (K F : Type*) [Field K] [Field F] (D : K → K) where
  e : K →+* LaurentSeries F
  lam : LaurentSeries F
  nlam : lam ≠ 0
  compat (x : K) : e (D x) = lam * LaurentSeries.derivative F (e x)

namespace Chart
variable {D : K → K} (c : Chart K F D)

noncomputable def trans (p : Biv K) (a : K) : Biv L :=
  shift (c.e a) (c.e (D a)) c.lam (map c.e p)

lemma subval (p : Biv K) (a s : K) {u : R} (hu : emb u = c.e (s-a)) :
    val₂ (c.trans p a) (emb u) (emb (PowerSeries.derivative F u)) = c.e (val₂ p s (D s)) := by
  rw [trans,val_shift,← coe_deriv,hu,map_sub,map_sub,mul_sub,← c.compat,← c.compat]
  simpa using val_map c.e p s (D s)

lemma origin (p : Biv K) (a : K) :
    val₂ (c.trans p a) 0 0 = c.e (val₂ p a (D a)) := by
  simpa only [trans,val_shift,add_zero,mul_zero] using val_map c.e p a (D a)

lemma sep_origin (p : Biv K) (a : K) :
    val₂ (pderiv 1 (c.trans p a)) 0 0 = c.lam * c.e (val₂ (pderiv 1 p) a (D a)) := by
  simp only [trans,pderiv_shift,pderiv_map,val₂,map_mul,eval_C]
  change _ * val₂ _ _ _ = _
  rw [val_shift,add_zero,mul_zero,add_zero,val_map]

noncomputable def excess (s a : K) : ℕ := (c.e (s-a)).order.toNat-1

lemma represent {s a : K} (hs : s ≠ a) (hm : 0 < (c.e (s-a)).order.toNat) :
    ∃ u : R, PowerSeries.constantCoeff u ≠ 0 ∧ emb (π^(c.excess s a+1)*u) = c.e (s-a) := by
  have nz : c.e (s-a) ≠ 0 := (map_ne_zero c.e).mpr (sub_ne_zero.mpr hs)
  have ord : 0 ≤ (c.e (s-a)).order := by omega
  refine ⟨_,const_part_ne nz,?_⟩
  rw [excess, Nat.sub_add_cancel hm]
  exact (positive_part ord).symm


lemma originLift (p : Biv K) (a : K) {N : ℕ} {q : Biv R}
    (hq : map emb q = C (emb (π^N))*c.trans p a) :
    emb (val₂ q 0 0) = emb (π^N)*c.e (val₂ p a (D a)) := by
  rw [← val_map, map_zero, hq]
  simpa only [val₂,map_mul,eval_C] using congrArg (emb (π^N)* ·) (c.origin p a)

lemma originLiftSep (p : Biv K) (a : K) {N : ℕ} {q : Biv R}
    (hq : map emb q = C (emb (π^N))*c.trans p a) :
    emb (val₂ (pderiv 1 q) 0 0) = emb (π^N)*(c.lam*c.e (val₂ (pderiv 1 p) a (D a))) := by
  have hc := congrArg (pderiv (1:Fin 2)) hq
  rw [pderiv_map,pderiv_mul,pderiv_C,zero_mul,zero_add] at hc
  rw [← val_map,map_zero,hc]
  simpa only [val₂,map_mul,eval_C] using congrArg (emb (π^N)* ·) (c.sep_origin p a)

lemma subvalLift (p : Biv K) (a s : K) {N : ℕ} {q : Biv R}
    (hq : map emb q = C (emb (π^N))*c.trans p a)
    {u : R} (hu : emb u = c.e (s-a)) :
    emb (val₂ q u (PowerSeries.derivative F u)) = emb (π^N)*c.e (val₂ p s (D s)) := by
  rw [← val_map,hq]
  simpa only [val₂,map_mul,eval_C] using congrArg (emb (π^N)* ·) (c.subval p a s hu)

lemma emb_pi_ne_zero (m : ℕ) : emb (π^m) ≠ 0 := by rw [HahnSeries.ofPowerSeries_X_pow]; simp

/-- If a shifted integral equation at the target passes through its jet,
positive contact exceeding one digit costs the same vanishing order in the
candidate evaluation, up to the pole cost of clearing the equation. -/
lemma pay (p : Biv K) (a s : K) {N : ℕ} {q : Biv R}
    (hq : map emb q = C (emb (π^N))*c.trans p a)
    (h₀ : val₂ p a (D a)=0) (h₁ : val₂ p s (D s) ≠ 0) :
    c.excess s a ≤ N+(c.e (val₂ p s (D s))).order.toNat := by
  by_cases he : 0 < c.excess s a
  · have ha : s ≠ a := fun hs => h₁ (hs ▸ h₀)
    obtain ⟨u,_,hu⟩ := c.represent ha (by unfold excess at he; omega)
    have hq₀ : val₂ q 0 (PowerSeries.derivative F 0)=0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [map_zero,c.originLift p a hq,h₀,map_zero,mul_zero,map_zero]
    have hd := Fuchs.jet_payment q 0 (c.excess s a) u hq₀
    simp only [zero_add] at hd
    exact order_of_dvd ((map_ne_zero c.e).mpr h₁) (c.subvalLift p a s hq hu) hd
  · omega

/-- Fixed equation, target solution of nonzero separant: even very bad
places have a uniform local contact ceiling. -/
lemma cap [CharZero F] (p : Biv K) (a : K)
    (h₀ : val₂ p a (D a)=0) (hsep : val₂ (pderiv 1 p) a (D a) ≠ 0) :
    ∃ M : ℕ, ∀ s : K, val₂ p s (D s)=0 → c.excess s a ≤ M := by
  obtain ⟨N,q,hq⟩ := clear_local (c.trans p a)
  have hz : val₂ q 0 (PowerSeries.derivative F 0)=0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero,c.originLift p a hq,h₀,map_zero,mul_zero,map_zero]
  have hsig : val₂ (pderiv 1 q) 0 (PowerSeries.derivative F 0) ≠ 0 := by
    rw [map_zero]
    apply fun h => (ne_of_apply_ne emb ?_) h
    rw [c.originLiftSep p a hq, map_zero]
    exact mul_ne_zero (emb_pi_ne_zero N) (mul_ne_zero c.nlam ((map_ne_zero c.e).mpr hsep))
  obtain ⟨M,hM⟩ := Fuchs.contact_cap q 0 hz hsig
  refine ⟨M, fun s hs => ?_⟩
  by_cases hpos : 0 < c.excess s a
  · have ha : s ≠ a := by rintro rfl; simp [excess] at hpos
    obtain ⟨u,hu,h⟩ := c.represent ha (by unfold excess at hpos; omega)
    apply hM hu
    rw [zero_add]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [c.subvalLift p a s hq h,hs,map_zero,mul_zero,map_zero]
  · omega

lemma unit_of_order_zero {x : R} (hx : emb x ≠0) (ho : (emb x).order=0) :
    PowerSeries.constantCoeff x ≠ 0 := by
  simpa only [ho,← Int.natCast_zero, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] using (HahnSeries.coeff_order_eq_zero.not.mpr hx)

/-- No tangency at an ordinary place. -/
lemma simple [CharZero F] (p : Biv K) (a : K) {q : Biv R}
    (hq : map emb q = c.trans p a) (h₀ : val₂ p a (D a)=0)
    (hsep : val₂ (pderiv 1 p) a (D a) ≠ 0)
    (ho : (c.e (val₂ (pderiv 1 p) a (D a))).order=0) (hl : c.lam.order=0) :
    ∀ s : K, val₂ p s (D s)=0 → c.excess s a=0 := by
  have hq' : map emb q = C (emb (π^0))*c.trans p a := by simpa using hq
  have hz : val₂ q 0 (PowerSeries.derivative F 0)=0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero,c.originLift p a hq',h₀,map_zero,mul_zero,map_zero]
  have hsig : PowerSeries.constantCoeff (val₂ (pderiv 1 q) 0 (PowerSeries.derivative F 0)) ≠ 0 := by
    have hsep' := (map_ne_zero c.e).mpr hsep
    apply unit_of_order_zero
    · rw [map_zero,c.originLiftSep p a hq']
      exact mul_ne_zero (emb_pi_ne_zero _) (mul_ne_zero c.nlam hsep')
    · rw [map_zero,c.originLiftSep p a hq',pow_zero,map_one,one_mul,HahnSeries.order_mul c.nlam hsep',ho,hl,add_zero]
  intro s hs
  by_contra! hpos
  have ha : s ≠ a := by rintro rfl; simp [excess] at hpos
  have hk : 0 < c.excess s a := Nat.pos_of_ne_zero hpos
  obtain ⟨u,hu,h⟩ := c.represent ha (by unfold excess at hk; omega)
  apply Fuchs.no_deep_unit q 0 hz hsig hk hu
  rw [zero_add]
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [c.subvalLift p a s hq' h,hs,map_zero,mul_zero,map_zero]

end Chart
end Erdos104.Disc
