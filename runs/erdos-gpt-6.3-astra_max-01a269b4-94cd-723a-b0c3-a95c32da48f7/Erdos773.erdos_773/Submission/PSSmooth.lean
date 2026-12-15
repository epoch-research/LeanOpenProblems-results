import Submission.PSData
import Submission.RSDense
import Submission.Replace

/-! # Smoothing structured pairs for the plane Gram form -/
noncomputable section
namespace E773.GM
open Filter Finset

section
variable [Scale]

private theorem pair_sum_left (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ) (p : ℕ → ℕ → Fn)
    {f : Fam} (hf : ∀ᶠ i in U, f i = ∑ j ∈ s i, w i j • p i j) (d : Fam) :
    ∀ᶠ i in U, pair f d i = ∑ j ∈ s i,
      w i j * Minimize.inn (bs (N i)) (N i) (p i j) (d i) := by
  filter_upwards [hf] with i hi
  rw [pair, hi]
  simp_rw [← Minimize.inn_smul_left]
  unfold Minimize.inn
  simp only [Finset.sum_apply, sum_mul]
  rw [sum_comm, mul_sum]

/-- Test the sum of the smoothing errors against itself. Only the first slot
of the pairing needs to be expanded since the whole error has mild L² norm. -/
private theorem tiny_sum_error (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℂ) (p q : ℕ → ℕ → Fn)
    {f g : Fam} (hf : ∀ᶠ i in U, f i = ∑ j ∈ s i, w i j • p i j)
    (hg : ∀ᶠ i in U, g i = ∑ j ∈ s i, w i j • q i j)
    (hw : Mild (val fun i => ∑ j ∈ s i, ‖w i j‖)) (hd : Mild (sqH (f-g)))
    (h : ∀ j : ℕ → ℕ, (∀ᶠ i in U, j i ∈ s i) →
      Tiny (sqH ((fun i => p i (j i)) - fun i => q i (j i)))) :
    Tiny (sqH (f-g)) := by
  rw [← vc_pair_self, pair_sub_left]
  change Close (pair f (f-g)) (pair g (f-g))
  refine (Close.of_ev (pair_sum_left s w p hf (f-g))).trans ?_
  refine Close.trans ?_ (Close.of_ev (pair_sum_left s w q hg (f-g))).symm
  apply Close.weighted s w hw
  intro j hj
  have ht := tiny_pair_of_sqH (h j hj) hd
  rw [pair_sub_left] at ht
  exact ht

private def WaveSum (f : Fam) : Prop := ∃ (s : ℕ → Finset ℕ) (x : ℕ → ℕ → Wave)
    (w : ℕ → ℕ → ℂ),
  (∀ j : ℕ → ℕ, (∀ᶠ i in U, j i ∈ s i) → Smooth 510 (fun i => x i (j i))) ∧
  Mild (val fun i => ∑ j ∈ s i, ‖w i j‖) ∧
  ∀ᶠ i in U, f i = ∑ j ∈ s i, w i j • (x i j).fn (N i)

/-- Smooth every packet at its endpoints, retaining the same coefficients. -/
private theorem smooth_sum {f : Fam} (hf : Structured 500 f) :
    ∃ F : Fam, WaveSum F ∧ Bdd F ∧ Tiny (sqH (f-F)) := by
  have hb := hf.bdd
  obtain ⟨m,k,p,w,hm,hk,he⟩ := hf
  let s i := range (m i)
  have hw : Mild (val fun i => ∑ j ∈ s i, ‖w i j‖) := by
    refine (hm.mul hk).mono (val_nonneg fun _ => by positivity) ?_
    to_ev
    filter_upwards [he] with i hi
    calc
      _ ≤ ∑ _j ∈ s i, k i := sum_le_sum fun j hj => (hi.1 j hj).2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have : Nonempty Wave := ⟨⟨0,0,0⟩⟩
  have hs : ∀ᶠ i in U, ∃ x : ℕ → Wave, ∀ j ∈ s i,
      (x j).Ok (R i) 510 (k i * 2) ∧
      Minimize.normSq (bs (N i)) (N i) (p i j - (x j).fn (N i)) ≤
        2 * (k i)^2 * ((R i : ℝ)⁻¹ + (N i : ℝ)⁻¹) := by
    filter_upwards [he,R_pos,N_pos] with i hi hr hn
    choose! x hx using fun j hj => (hi.1 j hj).1.smooth hr hn
    exact ⟨x,hx⟩
  obtain ⟨x,hx⟩ := ev_ex.mp hs
  let q : ℕ → ℕ → Fn := fun i j => (x i j).fn (N i)
  let F : Fam := fun i => ∑ j ∈ s i, w i j • q i j
  have hF : Bdd F := by
    apply Structured.bdd (C := 510)
    refine ⟨m,fun i => k i * 2,q,w,hm,hk.mul (mild_num 2),?_⟩
    filter_upwards [he,hx,N_pos] with i hi hxi hn
    refine ⟨fun j hj => ⟨(hxi j hj).1.packet hn, (hi.1 j hj).2.trans ?_⟩, rfl⟩
    linarith [(hi.1 j hj).1.1]
  refine ⟨F,⟨s,x,w,?_,hw,.of_forall fun _ => rfl⟩,hF,?_⟩
  · intro j hj
    exact ⟨fun i => k i * 2, hk.mul (mild_num 2),
      (hx.and hj).mono fun _ hi => (hi.1 _ hi.2).1⟩
  · refine tiny_sum_error s w p q (he.mono fun _ hi => hi.2) (.of_forall fun _ => rfl)
      hw (hb.sub hF).ltwo.2 ?_
    intro j hj
    exact (((mild_num 2).mul (hk.pow 2)).mul_tiny (tiny_inv_rH.add tiny_inv_nH)).mono
      (sqH_nonneg _) (vle.mpr ((hx.and hj).mono fun _ hi => (hi.1 _ hi.2).2))

private theorem tensor_sum {g f : Fam} (hg : WaveSum g) (hf : WaveSum f) :
    Expansion (fun i => tensor (g i) (f i)) := by
  obtain ⟨s,x,w,hx,hw,hg⟩ := hg
  obtain ⟨t,y,v,hy,hv,hf⟩ := hf
  refine ⟨fun i => s i ×ˢ t i, fun i j => (x i j.1, y i j.2),
    fun i j => w i j.1 * v i j.2, ?_, ?_, ?_⟩
  · intro j hj
    exact ⟨hx (fun i => (j i).1) (hj.mono fun _ hi => (mem_product.mp hi).1),
      hy (fun i => (j i).2) (hj.mono fun _ hi => (mem_product.mp hi).2)⟩
  · convert hw.mul hv using 1
    to_ev
    exact .of_forall fun _ => by simp only [sum_product, norm_mul, sum_mul_sum]
  · filter_upwards [hg,hf] with i hgi hfi
    funext a
    simp only [hgi,hfi,duo,tensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_product,sum_mul_sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

omit [Scale] in
private theorem mean_tensor {n : ℕ} {g f : Fn} (hg : Supported n g) (hf : Supported n f) :
    avg n g * avg n f = lattice n (tensor g f) := by
  have h (u : Fn) (hu : Supported n u) : ∑ x ∈ bs n, u x = ∑ x ∈ bs (20*n), u x :=
    sum_subset (bs_mono (by omega)) fun x _ hx => hu x hx
  rw [avg, avg, h g hg, h f hf, lattice, box, sum_product, mul_mul_mul_comm,
    ← sq, inv_pow, sum_mul_sum]
  rfl

private theorem mean_close {f F : Fam} (hd : Tiny (sqH (f-F))) : Close (mean f) (mean F) := by
  have h := tiny_mean_of_sqH hd
  rw [mean_sub] at h
  exact h

/-- Symmetry of the weight lets us apply stability also in the first slot. -/
private theorem change_form {W : Weights} (hw : BddW W) (hs : ∀ᶠ i in U, SymWeight (W i))
    {g f G F : Fam} (hg : Bdd g) (hf : Bdd f) (hG : Bdd G) (hF : Bdd F)
    (dg : Tiny (sqH (g-G))) (df : Tiny (sqH (f-F))) :
    Close (L W g g f f) (L W G G F F) := by
  have hswap (a b : Fam) : Close (L W a b F F) (fun i => star (L W b a F F i)) :=
    Close.of_ev (hs.mono fun i hi => form4_swap12 _ _ _ hi (b i) (a i) (F i) (F i))
  have h0 : Tiny (sqH (F-F)) := by
    rw [sub_self]
    convert tiny_zero using 1
    to_ev; simp [Minimize.normSq]
  have h1 : Close (L W g g f f) (L W g G F F) :=
    L_packet_stability hw hs hg.ltwo hg hf hf hG hF hF dg df df
  have h2 : Close (L W G g F F) (L W G G F F) :=
    L_packet_stability hw hs hG.ltwo hg hF hF hG hF hF dg h0 h0
  exact h1.trans ((hswap g G).trans (h2.conj.trans (hswap G G).symm))

end

/-- The smoothed tensor product realizes both the original product of means
and the four-slot form up to tiny errors. -/
theorem smoothExpansion [Scale] {W : Weights} (hw : BddW W)
    (hs : ∀ᶠ i in U, SymWeight (W i)) : SmoothExpansion W := by
  intro g f hg hf
  obtain ⟨G,hGs,hG,dg⟩ := smooth_sum hg
  obtain ⟨F,hFs,hF,df⟩ := smooth_sum hf
  refine ⟨fun i => tensor (G i) (F i), tensor_sum hGs hFs, ?_, ?_⟩
  · refine ((mean_close dg).mul_right hf.bdd.ltwo.mean).trans ?_
    refine ((mean_close df).mul_left hG.ltwo.mean).trans (Close.of_ev ?_)
    exact (hG.1.and hF.1).mono fun _ hi => mean_tensor hi.1 hi.2
  · have hfull : Close (L W G G F F) (LF W G G F F) := L_to_full hw hG hG hF hF.ltwo
    exact (change_form hw hs hg.bdd hf.bdd hG hF dg df).trans
      (hfull.trans (Close.of_ev (bil_tensor W hG.1 hG.1 hF.1 hF.1)).symm)

end E773.GM
