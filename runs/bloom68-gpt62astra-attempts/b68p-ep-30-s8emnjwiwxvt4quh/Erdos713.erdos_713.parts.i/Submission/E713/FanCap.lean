import Submission.E713.FanLimits

/-! # Capping the degrees before block extraction

Keep mutual selections of `min d h` neighbors. The loss is bounded by twice
the total excess, without any hereditary degree hypothesis. -/
namespace E713.Fan
open SimpleGraph Finset Filter
open scoped Classical Topology
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
theorem free_mono {H : SimpleGraph V} {s : ℕ} (hf : FanFree G s) (le : H ≤ G) : FanFree H s := by
  intro x a; refine ⟨fun F => (hf x a).false ?_⟩
  exact ⟨le F.adj,F.inner,F.fresh,fun j => ⟨le (F.path j).1,le (F.path j).2.1,le (F.path j).2.2⟩⟩

theorem exists_cap (h : ℕ) : ∃ H ≤ G, (∀ x, H.degree x ≤ h) ∧
    (volume G : ℝ) ≤ volume H + 2*∑ x, |(G.degree x : ℝ)-h| := by
  choose K sub num using fun x : V => exists_subset_card_eq (s:=N G x) (min_le_left (G.degree x) h)
  obtain ⟨H,hm⟩ : ∃ H : SimpleGraph V, ∀ x y, H.Adj x y ↔ y ∈ K x ∧ x ∈ K y :=
    ⟨{ Adj := fun x y => y ∈ K x ∧ x ∈ K y, symm := ⟨fun _ _ e => e.symm⟩,
                             loopless := ⟨fun x e => G.irrefl ((G.mem_neighborFinset _ _).mp (sub x e.1))⟩ },fun _ _ => Iff.rfl⟩
  have le : H ≤ G := fun x _ e => (G.mem_neighborFinset _ _).mp (sub x ((hm _ _).mp e).1)
  refine ⟨H,le,fun x => (card_le_card (s := N H x) (t := K x) fun y hy => ((hm _ _).mp ((H.mem_neighborFinset x y).mp hy)).1).trans ((num x).le.trans (min_le_right _ _)),?_⟩
  let cut (x a : V) : ℕ := if a ∉ K x then 1 else 0
  let keep (x a : V) : ℕ := if H.Adj x a then 1 else 0
  have c (x : V) : ∑ a ∈ N G x, cut x a = G.degree x - h := by
    simp only [cut,sum_boole,← sdiff_eq_filter,card_sdiff_of_subset (sub x),num,card_neighborFinset_eq_degree,Nat.cast_id]; omega
  have keep_eq (x : V) : ∑ a ∈ N G x, keep x a = H.degree x := by
    have eq : (N G x).filter (H.Adj x) = N H x := by ext y; simp only [mem_filter,mem_neighborFinset]; exact and_iff_right_of_imp (fun e => le e)
    simp only [keep,sum_boole,eq,Nat.cast_id,card_neighborFinset_eq_degree]
  have loc (x a : V) : 1 ≤ keep x a + cut x a + cut a x := by
    by_cases ha : a ∈ K x <;> by_cases hx : x ∈ K a <;> simp [keep,cut,hm,ha,hx]
  have pa := arcs_mono G fun x a _ => loc x a
  have eq := arcs_const G 1
  have flip := arcs_swap G cut
  simp only [arcs,sum_add_distrib,c,keep_eq,one_mul] at pa eq flip
  have vol : volume G ≤ volume H + 2*∑ x, (G.degree x - h) := by dsimp only [volume] at *; omega
  have volr : (volume G:ℝ) ≤ volume H + 2*(∑ x, ((G.degree x-h : ℕ):ℝ)) := by exact_mod_cast vol
  refine volr.trans ?_; gcongr with x
  by_cases hd : h ≤ G.degree x
  · rw [Nat.cast_sub hd]; exact le_abs_self _
  · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]; exact abs_nonneg _

theorem rate_cap_lower (H : SimpleGraph V) {h : ℕ} (hn : 0 < order V)
    (cost : (volume G : ℝ) ≤ volume H + 2*∑ x, |(G.degree x : ℝ)-h|) :
    rate G - 2 * Real.sqrt (variance G h / (order V)^2) ≤ rate H := by
  have hr : 0 < root V := Real.sqrt_pos.mpr hn
  let loss := ∑ x, |(G.degree x:ℝ)-h|
  have cs : loss^2 ≤ order V * variance G h := by
    simpa only [loss,sq_abs,variance,card_univ] using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun x => |(G.degree x:ℝ)-h|)
  have lc : loss/(order V*root V) ≤ Real.sqrt (variance G h/(order V)^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow,mul_pow,root_sq,div_le_div_iff₀ (mul_pos (sq_pos_of_pos hn) hn) (sq_pos_of_pos hn)]
    nlinarith only [mul_le_mul_of_nonneg_right cs (sq_nonneg (order V))]
  change _ ≤ _ + 2*loss at cost
  have cr := div_le_div_of_nonneg_right cost (mul_pos hn hr).le
  simp only [add_div,mul_div_assoc,← rate_vol] at cr
  linarith only [cr,lc]

/-- A full sequence of free spanning subgraphs, capped at the ceiling of the
ideal degree and retaining the original limiting rate. -/
theorem capped_sequence {V : ℕ → Type*} [∀ i, Fintype (V i)] (G : ∀ i, SimpleGraph (V i))
    (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop) (hf : ∀ i, FanFree (G i) 9)
    (hr : Tendsto (fun i => rate (G i)) atTop (𝓝 (Real.sqrt 5))) :
    ∃ H : ∀ i, SimpleGraph (V i), (∀ i, H i ≤ G i) ∧ (∀ i x, (H i).degree x ≤ height (V i)) ∧
      (∀ i, FanFree (H i) 9) ∧ Tendsto (fun i => rate (H i)) atTop (𝓝 (Real.sqrt 5)) := by
  choose H hH cap cost using fun i => exists_cap (G i) (height (V i))
  refine ⟨H,hH,cap,fun i => free_mono _ (hf i) (hH i),?_⟩
  have v := free_error_tendsto G hn hf hr
  have v0 : Tendsto (fun i => variance (G i) (height (V i))/(order (V i))^2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun i => div_nonneg (variance_nonneg ..) (sq_nonneg _))) _ v
    exact Eventually.of_forall fun i => div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (sq_nonneg _)
  have lo := hr.sub (v0.sqrt.const_mul 2)
  simp only [Real.sqrt_zero,mul_zero,sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hr
  · filter_upwards [(order_top hn).eventually_gt_atTop 0] with i hi using rate_cap_lower (G i) (H i) hi (cost i)
  · exact Eventually.of_forall fun i => by dsimp only [rate]; gcongr; exact hH i
end E713.Fan
