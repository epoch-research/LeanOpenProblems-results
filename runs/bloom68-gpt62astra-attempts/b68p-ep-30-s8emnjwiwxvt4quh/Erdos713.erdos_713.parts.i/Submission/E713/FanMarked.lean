import Submission.E713.FanLimits

/-! # Interface for a partially marked host

The upstream packing argument need only supply `FreeOn` and the count of
nonunique wedges outside the marked set. No constraint is imposed on fans
centered entirely outside it. -/
namespace E713.Fan
open SimpleGraph Finset Filter
open scoped Classical Topology
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Delete exactly the edges with neither end marked. -/
def markedGraph (A : Finset V) : SimpleGraph V where
  Adj x a := G.Adj x a ∧ (x ∈ A ∨ a ∈ A)
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => G.irrefl e.1⟩

omit [Fintype V] in
theorem marked_le (A : Finset V) : markedGraph G A ≤ G := fun _ _ e => e.1

omit [Fintype V] in
theorem marked_free {A : Finset V} {s : ℕ} (hf : FreeOn G A s) : FanFree (markedGraph G A) s := by
  intro x a; refine ⟨fun F => (hf F.adj.2).false ?_⟩
  exact ⟨F.adj.1,F.inner,F.fresh,fun j => ⟨(F.path j).1.1,(F.path j).2.1.1,(F.path j).2.2.1⟩⟩

theorem marked_volume (A : Finset V) : volume (markedGraph G A) + outsideArcs G A = volume G := by
  let p (x a : V) := x ∉ A ∧ a ∉ A
  have split (x : V) : (markedGraph G A).degree x + (∑ a ∈ N G x, if p x a then 1 else 0) = G.degree x := by
    have eq : N (markedGraph G A) x = (N G x).filter fun a => ¬p x a := by
      ext a; simp only [mem_filter,mem_neighborFinset]; change (G.Adj x a ∧ (x ∈ A ∨ a ∈ A)) ↔ _
      dsimp only [p]; tauto
    change (N (markedGraph G A) x).card + _ = (N G x).card
    rw [eq,sum_boole,Nat.cast_id,add_comm]
    exact card_filter_add_card_filter_not ..
  simpa only [outsideArcs,arcs,volume,sum_add_distrib,p] using sum_congr rfl (fun x _ => split x)

theorem marked_rate (A : Finset V) : rate (markedGraph G A) = rate G - (outsideArcs G A:ℝ)/(order V*root V) := by
  have vol : (volume (markedGraph G A) : ℝ) + outsideArcs G A = volume G := by exact_mod_cast marked_volume G A
  rw [rate_vol,rate_vol,← sub_div,← vol,add_sub_cancel_right]

variable {U : ℕ → Type*} [∀ i, Fintype (U i)]

/-- The sharp rate ceiling follows from the localized estimates even without
assuming that the rates are bounded or convergent. -/
theorem marked_ceiling (G : ∀ i, SimpleGraph (U i)) (A : ∀ i, Finset (U i))
    (hn : Tendsto (fun i => Fintype.card (U i)) atTop atTop) (hf : ∀ i, FreeOn (G i) (A i) 9)
    (ho : Tendsto (fun i => (outsideWedges (G i) (A i):ℝ)/(order (U i))^2) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, rate (G i) < Real.sqrt 5 + ε := by
  let s := Real.sqrt 5
  let t i := (height (U i):ℝ)/root (U i)
  let d i := 3*t i-(t i/5)*(5+32/(level (U i):ℝ))-10*(17/root (U i)+16*((level (U i):ℝ)/root (U i)))
  let b i := 5+10*((outsideWedges (G i) (A i):ℝ)/(order (U i))^2)+t i^2
  have sp : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have ss : s^2 = 5 := Real.sq_sqrt (by norm_num)
  have ht : Tendsto t atTop (𝓝 s) := height_ratio hn
  have sd := ((root_top hn).const_div_atTop 17).add ((level_ratio hn).const_mul 16)
  have hd := (ht.const_mul 3).sub ((ht.div_const 5).mul (((level_top hn).const_div_atTop 32).const_add 5)) |>.sub (sd.const_mul 10)
  have hde : Tendsto d atTop (𝓝 (2*s)) := by
    rw [show 3*s-s/5*(5+0)-10*(0+16*0)=2*s by ring] at hd; exact hd
  have hb := ((ho.const_mul 10).const_add 5).add (ht.pow 2)
  have hbe : Tendsto b atTop (𝓝 10) := by rw [ss] at hb; norm_num at hb; exact hb
  have rat := hbe.div hde (show 2*s ≠ 0 by positivity)
  rw [show 10/(2*s) = s by apply (div_eq_iff (by positivity)).mpr; linarith only [ss]] at rat
  filter_upwards [(order_top hn).eventually_gt_atTop 0,hde.eventually_const_lt (show 0 < 2*s by positivity),rat.eventually_lt_const (lt_add_of_pos_right s hε)] with i hi hp he
  exact lt_of_le_of_lt ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact normalized_ceiling (G i) (A i) (hf i) hi)) he

/-- At equality all edges entirely outside the marked set can be deleted at
negligible cost. The resulting graph is genuinely `FanFree`, at every index. -/
theorem marked_reduction (G : ∀ i, SimpleGraph (U i)) (A : ∀ i, Finset (U i))
    (hn : Tendsto (fun i => Fintype.card (U i)) atTop atTop) (hf : ∀ i, FreeOn (G i) (A i) 9)
    (ho : Tendsto (fun i => (outsideWedges (G i) (A i):ℝ)/(order (U i))^2) atTop (𝓝 0))
    (hr : Tendsto (fun i => rate (G i)) atTop (𝓝 (Real.sqrt 5))) :
    (∀ i, markedGraph (G i) (A i) ≤ G i) ∧ (∀ i, FanFree (markedGraph (G i) (A i)) 9) ∧
      Tendsto (fun i => rate (markedGraph (G i) (A i))) atTop (𝓝 (Real.sqrt 5)) := by
  have v := errorMass_tendsto G A hn hf ho hr
  let O i : ℝ := outsideArcs (G i) (A i)
  have v0 : Tendsto (fun i => (height (U i):ℝ)*O i/(order (U i))^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun i => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))) _ v
    exact Eventually.of_forall fun i => div_le_div_of_nonneg_right (le_add_of_nonneg_left (add_nonneg (variance_nonneg ..) (Nat.cast_nonneg _))) (sq_nonneg _)
  have small := v0.div (height_ratio hn) (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5)).ne'
  rw [zero_div] at small
  have o0 : Tendsto (fun i => O i/(order (U i)*root (U i))) atTop (𝓝 0) := by
    apply small.congr'; filter_upwards [(root_top hn).eventually_gt_atTop 0,(height_top hn).eventually_gt_atTop 0] with i hp hh
    change (height (U i):ℝ)*O i/(order (U i))^2 / ((height (U i):ℝ)/root (U i)) = _
    rw [← root_sq]; field_simp [hh.ne',hp.ne']
  refine ⟨fun i => marked_le _ _, fun i => marked_free _ (hf i),?_⟩
  simpa only [marked_rate,sub_zero,O] using hr.sub o0
end E713.Fan
