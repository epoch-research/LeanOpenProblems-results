import Mathlib

/-!
# Invariant means on discrete commutative monoids

Ultralimits of Cesàro averages on finite boxes give normalized, positive, shift-invariant
means on bounded functions. Neither the monoid nor the functions need a measurability assumption.
-/

noncomputable section
open Filter Finset
open scoped Topology BigOperators
namespace DiscreteBox

def Bdd {X : Type*} (f : X → ℝ) : Prop := ∃ C : ℝ, ∀ x, |f x| ≤ C

theorem bdd_const {X : Type*} (c : ℝ) : Bdd (fun _ : X => c) := ⟨|c|, fun _ => le_rfl⟩
theorem Bdd.add {X : Type*} {f h : X → ℝ} (hf : Bdd f) (hh : Bdd h) : Bdd (fun x => f x + h x) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hh
  exact ⟨_, fun x => (abs_add_le _ _).trans (add_le_add (hc x) (hd x))⟩

structure Mean (X : Type*) where
  eval : (X → ℝ) → ℝ
  map_const : ∀ c, eval (fun _ => c) = c
  map_add : ∀ {f h : X → ℝ}, Bdd f → Bdd h → eval (fun x => f x + h x) = eval f + eval h
  map_mono : ∀ {f h : X → ℝ}, Bdd f → Bdd h → (∀ x, f x ≤ h x) → eval f ≤ eval h

theorem Mean.eval_bound {X : Type*} (m : Mean X) {f : X → ℝ} {c : ℝ} (hc : ∀ x, |f x| ≤ c) : |m.eval f| ≤ c := by
  rw [abs_le]
  exact ⟨m.map_const (-c) ▸ m.map_mono (bdd_const (-c)) ⟨c,hc⟩ (fun x => (abs_le.mp (hc x)).1),
    m.map_const c ▸ m.map_mono ⟨c,hc⟩ (bdd_const c) (fun x => (abs_le.mp (hc x)).2)⟩

section Boxes
variable {G : Type*} [CommMonoid G]

private def av (g : G) (n : ℕ) (f : G → ℝ) (x : G) : ℝ :=
    (∑ i ∈ Finset.range (n+1), f (x*g^i)) / (n+1 : ℕ)

private theorem av_const (g : G) (n : ℕ) (c : ℝ) : av g n (fun _ => c) = fun _ => c := by
  funext x
  simp [av, nsmul_eq_mul]; field_simp

private theorem av_add (g : G) (n : ℕ) (f h : G → ℝ) (x : G) :
    av g n (fun y => f y + h y) x = av g n f x + av g n h x := by
  simp [av,Finset.sum_add_distrib,add_div]

private theorem av_mono (g : G) (n : ℕ) {f h : G → ℝ} (hfh : ∀ x, f x ≤ h x) (x : G) :
    av g n f x ≤ av g n h x := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => hfh _) (by positivity)

private theorem av_bound (g : G) (n : ℕ) (f : G → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) (x : G) :
    |av g n f x| ≤ C := by
  rw [abs_le]; constructor
  · simpa [av_const] using av_mono g n (f:=fun _ => -C) (h:=f) (fun y => (abs_le.mp (hf y)).1) x
  · simpa [av_const] using av_mono g n (f:=f) (h:=fun _ => C) (fun y => (abs_le.mp (hf y)).2) x

private theorem av_shift (g : G) (n : ℕ) (f : G → ℝ) (a x : G) :
    av g n (fun y => f (y*a)) x = av g n f (x*a) := by simp [av, mul_right_comm]

private theorem av_self_shift (g : G) (n : ℕ) (f : G → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) (x : G) :
    |av g n f (x*g) - av g n f x| ≤ (2*C)/((n+1:ℕ):ℝ) := by
  have hs : ∑ i ∈ range (n+1), f ((x*g)*g^i) - ∑ i ∈ range (n+1), f (x*g^i) = f (x*g^(n+1))-f x := by
    have h := sum_range_succ' (fun i => f (x*g^i)) (n+1)
    rw [sum_range_succ] at h
    simp only [pow_zero, mul_one] at h
    have hh : (∑ i ∈ range (n + 1), f ((x*g)*g^i)) = ∑ i ∈ range (n+1), f (x*g^(i+1)) := by
      simp only [pow_succ]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      ac_rfl
    linarith
  simp only [av, ← sub_div, hs, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ ((n+1:ℕ):ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans (by linarith [hf (x*g^(n+1)), hf x])

private def box : List G → ℕ → (G → ℝ) → G → ℝ
  | [], _, f => f
  | g::s, n, f => av g n (box s n f)

private theorem box_const (s : List G) (n : ℕ) (c : ℝ) : box s n (fun _ => c) = fun _ => c := by
  induction s <;> simp [box, *, av_const]

private theorem box_add (s : List G) (n : ℕ) (f h : G → ℝ) :
    box s n (fun y => f y + h y) = (fun x => box s n f x + box s n h x) := by
  induction s with
  | nil => rfl
  | cons g l ih => funext x; simp [box,ih,av_add]

private theorem box_mono (s : List G) (n : ℕ) {f h : G → ℝ} (hh : ∀ y, f y ≤ h y) : ∀ x, box s n f x ≤ box s n h x := by
  induction s with
  | nil => exact hh
  | cons g l ih => exact av_mono g n ih

private theorem box_bound (s : List G) (n : ℕ) (f : G → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) : ∀ x, |box s n f x| ≤ C := by
  induction s with
  | nil => exact hf
  | cons g l ih => exact av_bound g n _ ih

private theorem box_shift (s : List G) (n : ℕ) (f : G → ℝ) (a : G) :
    box s n (fun y => f (y*a)) = (fun x => box s n f (x*a)) := by
  induction s with
  | nil => rfl
  | cons g l ih => funext x; simp only [box,ih,av_shift]

private theorem box_shift_err (s : List G) {a : G} (ha : a ∈ s) (n : ℕ) (f : G → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) : ∀ x,
    |box s n f (x*a) - box s n f x| ≤ (2*C)/((n+1:ℕ):ℝ) := by
  induction s with
  | nil => simp at ha
  | cons g l ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact av_self_shift _ n _ (box_bound l n f hf)
    · let c := (2*C)/((n+1:ℕ):ℝ)
      have hh := ih ha
      intro x
      change |av _ _ _ (x*a) - av _ _ _ x| ≤ c
      rw [←av_shift,abs_le]; constructor
      · have h := av_mono g n (f:=box l n f) (h:=fun y=>box l n f (y*a)+c)
          (fun y=>by have := (abs_le.mp (hh y)).1; linarith [show c=2*C/((n+1:ℕ):ℝ) from rfl]) x
        rw [av_add (h:=fun _=>c),av_const] at h; linarith
      · have h := av_mono g n (f:=fun y=>box l n f (y*a)) (h:=fun y=>box l n f y+c)
          (fun y=>by have := (abs_le.mp (hh y)).2; linarith [show c=2*C/((n+1:ℕ):ℝ) from rfl]) x
        rw [av_add (h:=fun _=>c),av_const] at h; linarith

private abbrev Idx (G : Type*) := Finset G × ℕ
private def net (f : G → ℝ) (i : Idx G) := box i.1.toList i.2 f 1
private def U (G : Type*) := by
  classical exact Ultrafilter.of (Filter.atTop : Filter (Idx G))
private theorem U_le (G : Type*) : (U G : Filter (Idx G)) ≤ atTop := by classical exact Ultrafilter.of_le _
private def lim (f : G → ℝ) := Filter.limUnder (U G : Filter (Idx G)) (net f)

private theorem net_lim {f : G → ℝ} (hf : Bdd f) : Tendsto (net f) (U G : Filter (Idx G)) (𝓝 (lim f)) := by
  obtain ⟨C,hf⟩ := hf
  have h : ∀ᶠ i : Idx G in (U G : Filter _), net f i ∈ Set.Icc (-C) C :=
    Eventually.of_forall fun i => abs_le.mp (box_bound i.1.toList i.2 _ hf 1)
  obtain ⟨z,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' ((U G).map (net f)) (Filter.mem_map.mp h)
  exact tendsto_nhds_limUnder ⟨z,hz.2⟩

protected def commMean (G : Type*) [CommMonoid G] : Mean G where
  eval := lim
  map_const c := by
    apply tendsto_nhds_unique (net_lim (bdd_const c))
    change Tendsto (fun i : Idx G => box i.1.toList i.2 (fun _ => c) 1) _ _
    simpa only [box_const] using (tendsto_const_nhds : Tendsto (fun _ : Idx G => c) (U G : Filter _) (𝓝 c))
  map_add {f h} hf hh := by
    exact tendsto_nhds_unique_of_eventuallyEq (net_lim (hf.add hh)) ((net_lim hf).add (net_lim hh))
      (Eventually.of_forall fun i => by simp only [net,box_add])
  map_mono {f h} hf hh hfh := le_of_tendsto_of_tendsto (net_lim hf) (net_lim hh)
    (Eventually.of_forall fun i => box_mono i.1.toList i.2 hfh 1)

theorem commMean_shift {f : G → ℝ} (hf : Bdd f) (a : G) :
    (DiscreteBox.commMean G).eval (fun x => f (x*a)) = (DiscreteBox.commMean G).eval f := by
  obtain ⟨C,hC⟩ := hf
  have h1 := net_lim (f:=fun x=>f (x*a)) ⟨C,fun x=>hC _⟩
  have h2 := net_lim (f:=f) ⟨C,hC⟩
  have hA : ∀ᶠ i : Idx G in (U G : Filter _), a ∈ i.1 := by
    classical
    apply Eventually.filter_mono (U_le G)
    filter_upwards [eventually_ge_atTop (({a} : Finset G), 0)] with i hi
    exact hi.1 (by simp)
  have hN : Tendsto (fun i : Idx G => i.2+1) (U G : Filter _) atTop := by
    classical
    apply Tendsto.mono_left _ (U_le G)
    apply tendsto_atTop.2; intro b
    filter_upwards [eventually_ge_atTop ((∅ : Finset G), b)] with i hi
    exact hi.2.trans (Nat.le_succ _)
  have hZ : Tendsto (fun i : Idx G => 2*C/((i.2+1 : ℕ):ℝ)) (U G : Filter _) (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp hN
  have hdiff := (h1.sub h2).abs
  have herr : (fun i => |net (fun x => f (x*a)) i - net f i|) ≤ᶠ[(U G : Filter (Idx G))] (fun i => 2*C/((i.2+1 : ℕ):ℝ)) := by
    filter_upwards [hA] with i hai
    simpa only [net, box_shift] using box_shift_err i.1.toList (a:=a) (by simpa using hai) i.2 _ hC 1
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto hdiff hZ herr))

end Boxes

/-- An additive positive normalized mean is automatically homogeneous over the reals. -/
theorem Mean.map_const_mul {X : Type*} (m : Mean X) {f : X → ℝ} (hf : Bdd f) (c : ℝ) :
    m.eval (fun x => c * f x) = c * m.eval f := by
  obtain ⟨C, hC⟩ := hf
  have h (s : ℝ) (x : X) : |s * f x| ≤ C * |s| := by
    rw [abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg s)
  let L : ℝ →+ ℝ :=
    { toFun := fun s => m.eval (fun x => s * f x)
      map_zero' := by simp only [zero_mul, m.map_const]
      map_add' := fun a b => by
        simpa only [add_mul] using m.map_add (f := fun x => a * f x) (h := fun x => b * f x)
          ⟨_, h a⟩ ⟨_, h b⟩ }
  have hL : Continuous L := AddMonoidHomClass.continuous_of_bound L C fun s => by
    simpa [Real.norm_eq_abs, L] using m.eval_bound (h s)
  simpa [L, smul_eq_mul] using map_real_smul L hL c (1 : ℝ)

end DiscreteBox
