import Submission.Transform

/-! # Combining the two-apex operation and rooted power bounds -/

namespace Erdos571.Realization
open SimpleGraph Filter Asymptotics Erdos571.PowerGraph Erdos571.Transform

abbrev Up {V : Type*} (G : SimpleGraph V) (x : ℝ) : Prop :=
  (fun n : ℕ ↦ (extremalNumber n G : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)^(1+x))

def Achieved (x : ℝ) : Prop := ∃ r a s, ∃ F : Template r a (a+s), Nonempty (Good F) ∧
    x = (s:ℝ)/(a+s:ℕ) ∧ ∀ t : ℕ, 0<t → Up (F.G t) x

def ApexRule : Prop := ∀ {V E : Type} [Fintype V] [Fintype E] (L : Apex.Pattern V E)
    (k : ℕ) (x : ℝ), L.graph.Connected → 0 ≤ x → x < 1 → Up L.graph x →
      Up (L.subGraph k) (1/((k:ℝ)+2-x))

private theorem up_mono {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W} (h : H ⊑ G)
    {x : ℝ} (hu : Up G x) : Up H x := by
  refine IsBigO.trans (g := fun n : ℕ ↦ (extremalNumber n G : ℝ)) (IsBigO.of_bound 1 ?_) hu
  refine Eventually.of_forall fun n ↦ ?_
  simp only [Real.norm_natCast, one_mul, Nat.cast_le]
  exact h.extremalNumber_le

theorem achieved_next (hupper : ApexRule) {x : ℝ} (hx0 : 0≤x) (hx1 : x<1)
    (h : Achieved x) (k : ℕ) : Achieved (1/((k:ℝ)+2-x)) := by
  obtain ⟨r,a,s,F,⟨g⟩,hx,hF⟩ := h
  refine ⟨_,_,_,g.next k,⟨g.nextGood k⟩,?_,fun t ht ↦ ?_⟩
  · have hpos : 0 < (a:ℝ)+s := by exact_mod_cast g.edge_pos
    rw [hx]
    push_cast
    have key : ((k:ℝ)+2 - (s:ℝ)/((a:ℝ)+s))*((a:ℝ)+s) =
        (a:ℝ)+k*((a:ℝ)+s)+((a:ℝ)+s) := by field_simp; ring
    rw [div_eq_div_iff (by nlinarith only [hpos, key, show 0 ≤ (k:ℝ)*((a:ℝ)+s) by positivity, show 0 ≤ (a:ℝ) by positivity] : ((k:ℝ)+2-(s:ℝ)/((a:ℝ)+s)) ≠ 0) (by positivity)]
    linarith [mul_comm (((k:ℝ)+2 - (s:ℝ)/((a:ℝ)+s))) ((a:ℝ)+s)]
  · apply up_mono (g.next_power_isContained t k)
    exact hupper (g.pattern t) k x (g.pattern_connected ht) hx0 hx1 (by simpa only [g.pattern_graph] using hF t ht)

theorem of_fraction {P : ℝ → Prop} (h0 : P 0)
    (step : ∀ x : ℝ, 0≤x → x<1 → P x → ∀ k : ℕ, P (1/((k:ℝ)+2-x)))
    (p q : ℕ) (hpq : p < q) : P ((p:ℝ)/q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    rcases p.eq_zero_or_pos with rfl | hp
    · simpa using h0
    let d := (q-1)/p
    let m := (q-1)%p
    let u := p-1-m
    let k := d-1
    have hd : 0 < d := (Nat.one_le_div_iff hp).2 (by omega)
    have hm : m<p := Nat.mod_lt _ hp
    have hu : u < p := by dsimp [u]; omega
    have hq := Nat.mod_add_div (q-1) p
    change m+p*d=q-1 at hq
    have hd' : k+1=d := by dsimp [k]; omega
    have hu' : u+1+m=p := by dsimp [u]; omega
    have hprod : (k+1)*p=d*p := congrArg (fun n ↦ n*p) hd'
    have hnat : (k+2)*p = q+u := by
      have hsuc : q-1+1=q := by omega
      nlinarith only [hsuc, hq, hu', hprod]
    have hrel : ((k:ℝ)+2)*(p:ℝ)=(q:ℝ)+u := by exact_mod_cast hnat
    have hpos : (0:ℝ)<p := by exact_mod_cast hp
    have hu' : (u:ℝ)/p<1 := (div_lt_one hpos).2 (by exact_mod_cast hu)
    have key : 1/((k:ℝ)+2-(u:ℝ)/p) = (p:ℝ)/q := by
      have hq' : (0:ℝ)<q := by exact_mod_cast (hp.trans hpq)
      rw [div_eq_div_iff (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (k:ℝ)+2 - (u:ℝ)/p ≠ 0) hq'.ne']
      field_simp; nlinarith only [hrel]
    rw [← key]
    exact step _ (by positivity) hu' (ih p hpq u hu) k

theorem achieved_rat (hupper : ApexRule) (base : Achieved 0) (β : ℚ) (h0 : 0≤β) (h1 : β<1) :
    Achieved (β:ℝ) := by
  let p := β.num.toNat
  have hn : (p:ℤ)=β.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr h0)
  have hnum : (p:ℝ)=(β.num:ℝ) := by exact_mod_cast hn
  have heq : (p:ℝ)/β.den=(β:ℝ) := by rw [hnum, Rat.cast_def]
  rw [← heq]
  have hden : (0 : ℝ) < β.den := by exact_mod_cast β.den_pos
  apply of_fraction base (fun x hx hx' ht k ↦ achieved_next hupper hx hx' ht k)
  have : (p:ℝ)/β.den<1 := heq ▸ (by exact_mod_cast h1 : (β:ℝ)<1)
  exact_mod_cast (div_lt_one hden).1 this

def LowerRule : Prop := ∀ {r a s : ℕ} (F : Template r a (a+s)), Good F →
    ∀ᶠ t : ℕ in atTop,
      (fun n : ℕ ↦ (n:ℝ)^(1+(s:ℝ)/(a+s:ℕ))) =O[atTop] (fun n : ℕ ↦ (extremalNumber n (F.G t):ℝ))

theorem finish (hupper : ApexRule) (base : Achieved 0) (hlower : LowerRule)
    (α : ℚ) (h1 : 1≤α) (h2 : α<2) : ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ ↦ (extremalNumber n G : ℝ)) (fun n : ℕ ↦ (n:ℝ)^(α:ℝ)) := by
  obtain ⟨r,a,s,F,⟨g⟩,heq,hu⟩ := achieved_rat hupper base (α-1) (by linarith) (by linarith)
  obtain ⟨t,ht,hl⟩ := ((eventually_gt_atTop 0).and (hlower F g)).exists
  let e := Fintype.equivFin (PowerVertex r a t)
  let i := SimpleGraph.Iso.map e (F.G t)
  refine ⟨_,(F.G t).map e,(g.bipartite_G t).of_hom i.symm.toHom,?_⟩
  have hnum : 1 + ((α-1:ℚ):ℝ) = (α:ℝ) := by push_cast; ring
  have eqn (n : ℕ) := extremalNumber_congr_right (n := n) i
  have hupper' := hu t ht
  rw [← heq, hnum] at hl
  change IsBigO _ _ (fun n : ℕ ↦ (n:ℝ)^(1+((α-1:ℚ):ℝ))) at hupper'
  rw [hnum] at hupper'
  simpa only [← eqn] using (show IsTheta _ _ _ from ⟨hupper',hl⟩)

end Erdos571.Realization
