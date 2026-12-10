import Submission.E713.ShadowLift
import Submission.E713.ShadowKernel

/-! # Finite distinct-shadow density estimate

At each triple of roots admitting a good trajectory, fix just one. Its twelve
off-root labels block every good trajectory there. For a nonclosing witness
test we charge the *worst* witness given the past distribution and next root;
this upper bound no longer depends on later roots or the representative path.
-/
namespace E713.Shadow.Rows
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {r D : ℝ} (R : Rows G r)

private def cost (D : ℝ) (hn : r ≤ size V) (hr : 0 < r) (h : Roots V) :=
  1/r + D/size V + ∑ i : Fin 3, score G (R.prior hn hr h i.castSucc) (h i)

private lemma label_charge (hn : r ≤ size V) (hr : 0 < r) (hD : ∀ x, (G.degree x : ℝ) ≤ D)
    (h : Roots V) (z : V) (u : Slot) :
    av (fun x ↦ R.weight h x * bit (R.Good h x ∧ R.label x u = z)) ≤ R.cost D hn hr h := by
  have hd := (Nat.cast_nonneg _).trans (hD z)
  let s (i : Fin 3) := score G (R.prior hn hr h i.castSucc) (h i)
  have snn : 0 ≤ ∑ i, s i := sum_nonneg fun i _ ↦ score_nn _ _
  have dd : 0 ≤ D/size V := by positivity
  have inv : 0 ≤ 1/r := by positivity
  have test (i : Fin 4) (p : V → Prop) (cert : ∀ x, R.Good h x → R.label x u = z → p (x i)) :
      av (fun x ↦ R.weight h x * bit (R.Good h x ∧ R.label x u = z)) ≤ (R.prior hn hr h i).test p := by
    apply (av_mono (fun x ↦ mul_le_mul_of_nonneg_left (bit_mono (fun h' ↦ cert x h'.1 h'.2)) (R.weight_nn h x))).trans
    exact R.marginal hn hr h i _ (fun _ ↦ bit_nn _)
  change _ ≤ 1/r + D/size V + ∑ i, s i
  cases u with
  | inl i =>
    have hh := test i (fun a ↦ a ∈ ({z} : Finset V)) (fun _ _ he ↦ mem_singleton.mpr he)
    apply hh.trans (((R.prior hn hr h i).small {z}).trans _); simp only [card_singleton,Nat.cast_one]; linarith only [snn,dd]
  | inr w =>
    obtain ⟨i,k⟩ := w
    by_cases hi : i = 3
    · subst i
      have hh := test 0 (· ∈ G.neighborFinset z) (by
        intro x good he; apply (G.mem_neighborFinset ..).mpr; rw [← he]; exact R.right _ _ _ (good.state.1 3).1 k)
      change _ ≤ av (fun x ↦ 1 * bit (x ∈ G.neighborFinset z)) at hh
      simp only [one_mul,av_mem,card_neighborFinset_eq_degree] at hh
      apply hh.trans ((div_le_div_of_nonneg_right (hD _) (size_pos V).le).trans _); linarith only [snn,inv]
    · obtain ⟨j,rfl⟩ : ∃ j : Fin 3, j.castSucc = i := by fin_cases i <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact (hi rfl).elim
      have hh := test j.castSucc (fun a ↦ G.Adj z (h j) ∧ G.Adj z a) (by
        intro x good he; rw [← he]; constructor
        · have hj := good.live j; have eqn : j.succ = j.castSucc+1 := by fin_cases j <;> rfl
          rw [eqn] at hj; exact R.right _ _ _ hj k
        · exact R.left _ _ (good.state.1 j.castSucc).1 k)
      apply hh.trans ((le_score (R.prior hn hr h j.castSucc) (h j) z).trans _)
      have hs : s j ≤ ∑ i, s i := single_le_sum (f := s) (fun i _ ↦ score_nn (R.prior hn hr h i.castSucc) (h i)) (mem_univ j)
      change s j ≤ _; linarith only [hs,dd,inv]

private lemma blocked_mass (hf : J.Free G) (hn : r ≤ size V) (hr : 30 ≤ r) (hD : ∀ x, (G.degree x : ℝ) ≤ D) (h : Roots V) :
    R.goodMass h ≤ 144 * R.cost D hn (by linarith) h := by
  have rp : 0 < r := by linarith
  by_cases ex : ∃ y, R.Good h y
  · obtain ⟨y,hy⟩ := ex
    let p (u v : Slot) (x : States V) := R.Good h x ∧ R.label x u = R.label y v
    have hit (x : States V) : bit (R.Good h x) ≤ ∑ u, ∑ v, bit (p u v x) := by
      calc _ ≤ bit (∃ u v, p u v x) := bit_mono (by intro hx; obtain ⟨u,v,he⟩ := good_collision hr hf hx hy; exact ⟨u,v,hx,he⟩)
           _ ≤ _ := (bit_ex _).trans (sum_le_sum fun _ _ ↦ bit_ex _)
    apply (av_mono (fun x ↦ mul_le_mul_of_nonneg_left (hit x) (R.weight_nn h x))).trans
    simp only [mul_sum,av_sum]
    calc _ ≤ ∑ _u : Slot, ∑ _v : Slot, R.cost D hn rp h := sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ R.label_charge hn rp hD h (R.label y v) u
         _ = _ := by simp [Slot,nsmul_eq_mul]; ring
  · have hn' (x : States V) : ¬ R.Good h x := fun hh ↦ ex ⟨x,hh⟩
    simp only [goodMass,bit,if_neg (hn' _),mul_zero,av_const]
    have hd := (Nat.cast_nonneg _).trans (hD (Classical.arbitrary V)); unfold cost
    have hs : 0 ≤ ∑ i : Fin 3, score G (R.prior hn rp h i.castSucc) (h i) := sum_nonneg fun _ _ ↦ score_nn _ _
    positivity

/-- A finite shadow-reservoir inequality (with ample absolute constants). -/
theorem density_bound (hf : J.Free G) (hn : r ≤ size V) (hr : 30 ≤ r) {T : ℝ} (hT : 26 ≤ T)
    (hD : ∀ x, (G.degree x : ℝ) ≤ D) :
    R.density^4 ≤ 1152 * (1/r + D/size V + 3*Real.sqrt (15*(2*D/T)^13/r + T*D/size V)) + 144*((1+D)/size V) := by
  have rp : 0 < r := by linarith
  have hm := av_mono (R.blocked_mass hf hn hr hD)
  simp only [av_cmul,cost,av_add,av_const,av_sum] at hm
  have hs : (∑ i : Fin 3, av fun h ↦ score G (R.prior hn rp h i.castSucc) (h i)) ≤ 3 * Real.sqrt (15*(2*D/T)^13/r + T*D/size V) := by
    calc _ ≤ ∑ _ : Fin 3, Real.sqrt (15*(2*D/T)^13/r + T*D/size V) := sum_le_sum fun i _ ↦ R.fresh_score hn rp hD (by linarith) (static_bound hf hD hT) i
         _ = _ := by simp [nsmul_eq_mul]
  linarith only [R.mass_lb hr hD,hm,hs]

end
end E713.Shadow.Rows
