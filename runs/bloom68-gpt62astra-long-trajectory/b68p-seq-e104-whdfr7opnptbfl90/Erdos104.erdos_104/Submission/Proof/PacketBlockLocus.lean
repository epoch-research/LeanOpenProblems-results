import Submission.Proof.PacketBlockTube

/-! # Sign words on a projected finite correspondence, without real QE
`locus_count` uses the base-dimension power of the *cutting* degree. The
fixed-dimensional format prefactor is polynomial in the sum of the defining
degrees. Existential variables may have positive-dimensional fibers.
-/
namespace PacketBlock
noncomputable section
open MvPolynomial Set Finset Metric
open scoped Classical
variable {b f A J I : Type*} [Fintype b] [Fintype f] [Fintype A] [Fintype J] [Fintype I]

def readings (q : J → Pol (b ⊕ f)) (x : Pt b) (y : Pt f) : Pt J := fun j => eval (join x y) (q j)

/-- Geometric hypotheses: a successful low-test sign condition stays successful;
at each fixed base the *actual continuum image* of the measured cuts is finite.
The latter follows from a finite output fiber when the cuts ignore witnesses. -/
theorem locus_count (P : A → Pol (b ⊕ f)) (R : Pt b → Pt f → Prop)
    (hP : ∀ x u v, R x u → (∀ j, agrees (eval (join x u) (P j)) (eval (join x v) (P j))) → R x v)
    (q : J → Pol (b ⊕ f)) (hf : ∀ x, (readings q x '' {u | R x u}).Finite)
    (x : I → Pt b) (u : I → Pt f) (hs : ∀ a, R (x a) (u a))
    (hn : ∀ a j, eval (join (x a) (u a)) (q j) ≠ 0)
    (hi : Function.Injective (fun a => word q (join (x a) (u a)))) :
    Fintype.card I ≤ boostFactor (Fintype.card b) (Fintype.card f) (4*Fintype.card f+8*cost P) *
      (cost q+1)^Fintype.card b := by
  let p (a : I) (j : A) (v : Pt f) := eval (join (x a) v) (P j)
  let l (a : I) (j : A) := p a j (u a)
  have cp (a : I) (j : A) : Continuous (p a j) := (P j).continuous_eval.comp (continuous_join _)
  let V (a : I) := readings q (x a)
  have cv (a : I) : Continuous (V a) := continuous_pi fun j => (q j).continuous_eval.comp (continuous_join _)
  let S (a : I) : Set (Pt J) := {v | ∀ j, 0 < V a (u a) j * v j}
  have os (a : I) : IsOpen (S a) := by
    rw [show S a = ⋂ j, {v : Pt J | 0 < V a (u a) j * v j} by ext; simp [S]]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_const.mul (continuous_apply j))
  have memS (a : I) : V a (u a) ∈ S a := fun j => mul_self_pos.mpr (hn a j)
  choose r hr hcut hiso using fun a => isolate_output (hf (x a)) (os a) (memS a)
  let z (a : I) := univ.filter (fun j => l a j = 0)
  let n (a : I) := univ.filter (fun j => l a j ≠ 0)
  let d (t : I × A) := if l t.1 t.2 = 0 then 1 else |l t.1 t.2|
  obtain ⟨h,hpos,hsml⟩ := common_small d (fun t => by dsimp [d]; split <;> simp_all)
  have lh (a : I) (j : A) (hj : j ∈ n a) : h < |l a j| := by
    simpa [d,(mem_filter.mp hj).2] using hsml (a,j)
  let M : ℝ := 1+∑ a, ∑ i, |u a i|
  have hM (a : I) (i : f) : |u a i| < M := by
    have h1 := single_le_sum (f := fun j => |u a j|) (fun j _ => abs_nonneg _) (mem_univ i)
    have h2 := single_le_sum (f := fun c => ∑ j, |u c j|) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
    dsimp [M]; linarith only [h1,h2]
  let box : Set (Pt f) := Set.Icc (fun _ => -M) (fun _ => M)
  let openBox : Set (Pt f) := ⋂ i, {v | |v i| < M}
  have boxmem (v : Pt f) : v ∈ box ↔ ∀ i, |v i| ≤ M := by simp only [box,Set.mem_Icc,abs_le,forall_and]; rfl
  have openmem (v : Pt f) : v ∈ openBox ↔ ∀ i, |v i| < M := by simp [openBox]
  let B (a : I) := box ∩ ⋂ j ∈ n a, {v | h ≤ orient (l a j) (p a j v)}
  let O (a : I) := openBox ∩ ⋂ j ∈ n a, {v | h < orient (l a j) (p a j v)}
  have cB (a : I) : IsCompact (B a) := isCompact_Icc.inter_right (isClosed_biInter fun j _ =>
    isClosed_le continuous_const ((continuous_orient _).comp (cp a j)))
  have oO (a : I) : IsOpen (O a) := (isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const).inter
    ((n a).finite_toSet.isOpen_biInter fun j _ => isOpen_lt continuous_const ((continuous_orient _).comp (cp a j)))
  have omem (a : I) (v : Pt f) : v ∈ O a ↔ (∀ i, |v i| < M) ∧ ∀ j ∈ n a, h < orient (l a j) (p a j v) := by
    simp [O,openmem]
  have bmem (a : I) (v : Pt f) : v ∈ B a ↔ (∀ i, |v i| ≤ M) ∧ ∀ j ∈ n a, h ≤ orient (l a j) (p a j v) := by
    simp [B,boxmem]
  let E (a : I) := B a ∩ {v | dist (V a v) (V a (u a)) = r a}
  have cE (a : I) : IsCompact (E a) := (cB a).inter_right (isClosed_eq ((cv a).dist continuous_const) continuous_const)
  have eh (a : I) (v : Pt f) (hv : v ∈ E a) : ∃ j ∈ z a, p a j v ≠ 0 := by
    by_contra! allzero
    have ok : R (x a) v := hP _ _ _ (hs a) (fun j => by
      by_cases h0 : l a j = 0
      · have hv0 := allzero j (by simp [z,h0]); change agrees (l a j) (p a j v); simp [agrees,h0,hv0]
      · exact agrees_of_pos h0 (hpos.trans_le (((bmem a v).mp hv.1).2 j (by simp [n,h0]))))
    have he : dist (V a v) (V a (u a)) = r a := hv.2
    have eq := hiso a _ (mem_closedBall.mpr he.le) ⟨v,ok,rfl⟩
    change V a v = V a (u a) at eq; rw [eq,dist_self] at he; exact (hr a).ne' he.symm
  choose δ hδ hδ' using fun a => compact_margin (cE a) (p a) (cp a) (z a) (eh a)
  obtain ⟨e',he',hle'⟩ := common_small δ hδ
  let e := min e' (h/2)
  have he : 0 < e := lt_min he' (half_pos hpos)
  have heh : e < h := (min_le_right ..).trans_lt (half_lt_self hpos)
  have hed (a : I) : e < δ a := (min_le_left ..).trans_lt (hle' a)
  let K (a : I) := (B a ∩ ⋂ j ∈ z a, {v | |p a j v| ≤ e}) ∩ V a ⁻¹' closedBall (V a (u a)) (r a)
  let U (a : I) := (O a ∩ ⋂ j ∈ z a, {v | |p a j v| < e}) ∩ V a ⁻¹' ball (V a (u a)) (r a)
  have hK (a : I) : IsCompact (K a) := ((cB a).inter_right (isClosed_biInter fun j _ =>
    isClosed_le (cp a j).abs continuous_const)).inter_right (isClosed_closedBall.preimage (cv a))
  have hU (a : I) : IsOpen (U a) := ((oO a).inter ((z a).finite_toSet.isOpen_biInter fun j _ =>
    isOpen_lt (cp a j).abs continuous_const)).inter (isOpen_ball.preimage (cv a))
  have hmK (a : I) (v : Pt f) : v ∈ K a ↔ (v ∈ B a ∧ ∀ j ∈ z a, |p a j v| ≤ e) ∧ V a v ∈ closedBall (V a (u a)) (r a) := by simp [K]
  have hmU (a : I) (v : Pt f) : v ∈ U a ↔ (v ∈ O a ∧ ∀ j ∈ z a, |p a j v| < e) ∧ V a v ∈ ball (V a (u a)) (r a) := by simp [U]
  have sub (a : I) : U a ⊆ K a := by
    intro v hv; obtain ⟨⟨hb,hz⟩,hr'⟩ := (hmU ..).mp hv
    exact (hmK ..).mpr ⟨⟨(bmem ..).mpr ⟨fun i => (((omem ..).mp hb).1 i).le,fun j hj => (((omem ..).mp hb).2 j hj).le⟩,
      fun j hj => (hz j hj).le⟩,ball_subset_closedBall hr'⟩
  have uz (a : I) : u a ∈ U a := (hmU ..).mpr ⟨⟨(omem ..).mpr ⟨hM a,fun j hj => by change h < orient (l a j) (l a j); rw [orient_self]; exact lh a j hj⟩,
    fun j hj => by change |l a j| < e; simpa [(mem_filter.mp hj).2] using he⟩,mem_ball_self (hr a)⟩
  let H := tubePoly P M h e
  have cert (a : I) (v : Pt f) : eval (join (x a) v) H ≠ 0 ↔
      (∀ i, |v i| ≠ |M|) ∧ ∀ j, |p a j v| ≠ |h| ∧ |p a j v| ≠ |e| := by
    simp only [H,tubePoly,map_pow,map_mul,map_prod,map_sub,eval_C,eval_X,join,Sum.elim_inr,
      ne_eq,sq_eq_zero_iff,not_or,mul_eq_zero,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,not_exists,sub_eq_zero,sq_eq_sq_iff_abs_eq_abs]
    simp [p,join,ne_comm]
  have cpos (a : I) : 0 < eval (join (x a) (u a)) H := by
    apply lt_of_le_of_ne (by simp only [H,tubePoly,map_pow]; positivity)
    apply Ne.symm; rw [cert]
    refine ⟨fun i => ((hM a i).trans_le (le_abs_self _)).ne,fun j => ?_⟩
    change |l a j| ≠ |h| ∧ |l a j| ≠ |e|
    rw [abs_of_pos hpos,abs_of_pos he]
    by_cases h0 : l a j = 0
    · simpa only [h0,abs_zero] using And.intro hpos.ne he.ne
    · have h' := lh a j (by simp [n,h0]); exact ⟨h'.ne', (heh.trans h').ne'⟩
  have gap (a : I) (v : Pt f) (hv : v ∈ K a \ U a) : eval (join (x a) v) H < eval (join (x a) (u a)) H := by
    suffices hzero : eval (join (x a) v) H = 0 by rw [hzero]; exact cpos a
    by_contra hnz; obtain ⟨hb,hj⟩ := (cert ..).mp hnz
    obtain ⟨⟨hB,hz⟩,hc⟩ := (hmK ..).mp hv.1
    obtain ⟨h1,h2⟩ := (bmem ..).mp hB
    apply hv.2; apply (hmU ..).mpr
    refine ⟨⟨(omem ..).mpr ⟨fun i => lt_of_le_of_ne (h1 i) (fun H' => hb i (by rw [← H',abs_abs])),fun j hj' => ?_⟩,
      fun j hj' => lt_of_le_of_ne (hz j hj') (by simpa [abs_of_pos he] using (hj j).2)⟩,?_⟩
    · apply lt_of_le_of_ne (h2 j hj'); intro heq; exact (hj j).1 (by rw [← abs_orient (l a j),← heq])
    · apply lt_of_le_of_ne (mem_closedBall.mp hc); intro eq
      obtain ⟨j,hzj,hlarge⟩ := hδ' a v ⟨hB,eq⟩
      exact (hed a).not_ge (hlarge.trans (hz j hzj))
  have signs (a : I) (v : Pt f) (hv : v ∈ U a) := hcut a (ball_subset_closedBall ((hmU ..).mp hv).2)
  apply barrier_count q x u hi H (tube_degree ..) K U hK hU sub (fun a => sub a (uz a)) gap
  · intro a v hv; funext j; have h' := signs a v hv j
    rcases mul_pos_iff.mp h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact decide_eq_decide.mpr (iff_of_true h₂ h₁)
    · exact decide_eq_decide.mpr (iff_of_false (not_lt.mpr h₂.le) (not_lt.mpr h₁.le))
  · intro a v hv j; exact right_ne_zero_of_mul (signs a v hv j).ne'

end
end PacketBlock
