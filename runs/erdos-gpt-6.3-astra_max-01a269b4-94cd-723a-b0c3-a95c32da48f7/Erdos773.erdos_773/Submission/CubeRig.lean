import Submission.Lists
import Submission.CubeRigAlg
import Submission.CubeRigQuot

/-! # Small list for the difference of the two flat functions

Use the same six-direction identity twice. Four auxiliary directions are short;
the distinguished pair are either both short or both long. This avoids a separate
elimination with one long direction. Only the two missing factors have to be paid
for in each row, so the precision after elimination is `Q²/N`.
-/

noncomputable section
open Filter Finset
open scoped Pointwise
namespace E773
namespace CubeRig

private theorem vz_mul (a b : Z) : vz (a*b) = vz a * vz b := by to_ev; simp

variable [Scale]

private theorem mild_scalar (n : ℕ) : Mild (vz (n : Z)) := by
  have hn : vz (n : Z) = (n : H) := by to_ev; simp
  rw [hn]
  exact mild_nat n

variable {E : H} {L G : Z →+ V} {k a b c d x : Z}

private theorem diff_list {f : Z → V} (h : Edge a (fun t => InList E (f t)) x) :
    InList E (delta a f x) := (h true).sub (h false)

private theorem row_list
    (h : Edge a (Edge b (Edge c (Edge d (fun t => InList E (expression L G k t))))) x) :
    InList E (row (L-G) a b c d) := by
  have h4 : InList E (delta a (delta b (delta c (delta d (expression L G k)))) x) := by
    apply diff_list
    intro i
    apply diff_list
    intro j
    apply diff_list
    intro l
    exact diff_list (h i j l)
  rw [delta_four] at h4
  exact h4.cancel (.of_forall fun _ => by change (0:ℤ) < 4; decide) (mild_scalar 4)

variable {l m : Bool}

private theorem Size.prod_bounds (ha : Size l a) (hb : Size m b) :
    ∀ᶠ i in U, 0 < (a*b) i ∧ (a*b) i ≤ (Q i : ℤ) := by
  filter_upwards [ha.bounds,hb.bounds] with i hi hj
  rw [Pi.mul_apply, Q, Nat.cast_pow, sq]
  exact ⟨mul_pos hi.1 hj.1,mul_le_mul hi.2 hj.2 hj.1.le (Int.natCast_nonneg _)⟩

private theorem Size.prod_le (ha : Size l a) (hb : Size m b) : vz (a*b) ≪ₛ qH := by
  apply SLe.of_le
  · to_ev
    filter_upwards [ha.prod_bounds hb] with i hi
    exact_mod_cast hi.1.le
  · to_ev
    filter_upwards [ha.prod_bounds hb] with i hi
    exact_mod_cast hi.2

set_option maxHeartbeats 1400000 in
private theorem get_pair (long : Bool) (ht : Thick (fun t => InList E (expression L G k t))) :
    ∃ p q : Z, Size long p ∧ Size long q ∧ InList (qH*E) ((L-G) (p*q)) := by
  obtain ⟨d,hd,h⟩ := ht.edge false
  obtain ⟨c,hc,h⟩ := h.edge false
  obtain ⟨b,hb,h⟩ := h.edge false
  obtain ⟨a,ha,h⟩ := h.edge false
  obtain ⟨q,hq,h⟩ := h.edge long
  obtain ⟨p,hp,h⟩ := h.edge long
  obtain ⟨x,h⟩ := h.some
  have term {i j : Bool} {u v r s t w : Z} (hu : Size i u) (hv : Size j v)
      (g : Edge r (Edge s (Edge t (Edge w (fun z => InList E (expression L G k z))))) x) :
      InList (qH*E) ((u*v) • row (L-G) r s t w) :=
    (row_list g).smul (hu.prod_le hv)
  refine ⟨p,q,hp,hq,InList.cancel (k := 6*a*b*c*d) ?_ ?_ ?_⟩
  · rw [← isolate]
    apply InList.add
    · apply InList.sub
      · repeat' apply InList.add
        · exact term hc hd fun i j u v => h i j u v false false
        · exact term hb hd fun i j u v => h i j u false v false
        · exact term hb hc fun i j u v => h i j u false false v
        · exact term ha hd fun i j u v => h i j false u v false
        · exact term ha hc fun i j u v => h i j false u false v
        · exact term ha hb fun i j u v => h i j false false u v
      · repeat' apply InList.add
        · exact term hq hd fun i j u v => h i false j u v false
        · exact term hq hc fun i j u v => h i false j u false v
        · exact term hq hb fun i j u v => h i false j false u v
        · exact term hq ha fun i j u v => h i false false j u v
        · exact term hp hd fun i j u v => h false i j u v false
        · exact term hp hc fun i j u v => h false i j u false v
        · exact term hp hb fun i j u v => h false i j false u v
        · exact term hp ha fun i j u v => h false i false j u v
    · apply InList.smul_mild _ (mild_scalar 3)
      exact term hp hq (h false false)
  · filter_upwards [ha.bounds,hb.bounds,hc.bounds,hd.bounds] with i ai bi ci di
    change (0:ℤ) < 6*a i*b i*c i*d i
    exact mul_pos (mul_pos (mul_pos (mul_pos (by decide) ai.1) bi.1) ci.1) di.1
  · simp only [vz_mul]
    exact ((((mild_scalar 6).mul (ha.small rfl)).mul (hb.small rfl)).mul
      (hc.small rfl)).mul (hd.small rfl)

private theorem pair_lists {F J : TF} (h : TRel F J) (hf : Flat F) (hj : Flat J) (long : Bool) :
    ∃ p q : Z, Size long p ∧ Size long q ∧
      Listed (qH*(qH/nH)) bM (dil (F-J) (p*q)) := by
  obtain ⟨z,s,hs,hs',hz⟩ := dense_input h
  have ht : Thick (fun t => InList (qH/nH) (expression (coeff hf) (coeff hj) (z^2) t)) := by
    refine ⟨s,hs,hs',?_⟩
    intro t hmem
    rw [expression_apply, coeff_apply, coeff_apply, ← map_smul, ← map_smul, ← map_sub]
    exact inList_iff.mpr (hz t hmem)
  obtain ⟨p,q,hp,hq,he⟩ := get_pair long ht
  rw [coeff_sub] at he
  exact ⟨p,q,hp,hq,inList_iff.mp he⟩

variable {F : TF}

/-- Combining the quotient list and the remainder list by flatness. The quotient
lies in `bM` even at the negative endpoint, since the radius is a multiple of `k`. -/
private theorem with_remainders (hf : Flat F) (hk : ∀ᶠ i in U, 0 < k i)
    (h : Listed E bM (dil F k)) (hr : Listed E (fun i => bs (k i).natAbs) F) :
    Listed E (fun i => bs ((k i).natAbs * M i)) F := by
  have him := Listed.image (F := F) (x := fun i t => k i * t) h
  apply (him.add_set hr hf).subset
  filter_upwards [hk] with i hi x hx
  rw [mem_bs_bounds, Nat.cast_mul, Int.natCast_natAbs, abs_of_pos hi] at hx
  refine mem_add.mpr ⟨_, mem_image.mpr ⟨x / k i, ?_, rfl⟩, x % k i, ?_,
    Int.mul_ediv_add_emod _ _⟩
  · apply mem_bs_bounds.mpr
    rw [Int.le_ediv_iff_mul_le hi, Int.ediv_le_iff_le_mul hi, neg_mul, mul_comm (M i : ℤ)]
    exact ⟨hx.1, hx.2.trans_lt (lt_add_of_pos_right _ hi)⟩
  · apply mem_bs_bounds.mpr
    have := Int.emod_lt x hi.ne'
    have := Int.emod_nonneg x hi.ne'
    omega

omit [Scale] in
private theorem abs_val (hk : ∀ᶠ i in U, 0 < k i) :
    vn (fun i => (k i).natAbs) = vz k := by
  to_ev
  filter_upwards [hk] with i hi
  rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hi]

private theorem short_list (hf : Flat F) (hk : ∀ᶠ i in U, 0 < k i) (hm : Mild (vz k))
    (h : Listed E bM (dil F k)) : Listed E bM F := by
  have hs : Mild (sz fun i => bs (k i).natAbs) := by
    have he : (sz fun i => bs (k i).natAbs) = 2 * vn (fun i => (k i).natAbs) + 1 := by
      to_ev
      simp
    rw [he, abs_val hk]
    exact ((mild_num 2).mul hm).add mild_one
  apply (with_remainders hf hk h (Listed.of_mild hs)).subset
  filter_upwards [hk] with i hi
  exact bs_mono <| Nat.le_mul_of_pos_left _ (by omega : 0 < (k i).natAbs)

private theorem long_list (hf : Flat F) (hk : ∀ᶠ i in U, 0 < k i ∧ k i ≤ Q i)
    (hbig : qH ≪ₛ vz k) (h : Listed E bM (dil F k)) (hs : Listed E bM F) :
    Listed E bN F := by
  have hpos := hk.mono fun _ hi => hi.1
  have hb : ∀ᶠ i in U, (k i).natAbs ≤ Q i := hk.mono fun _ hi => by omega
  have hr : Listed E (fun i => bs (k i).natAbs) F := by
    apply hs.subset
    filter_upwards [hb,Q_pos] with i hbi hqi
    apply bs_mono (hbi.trans _)
    have hD : 1 ≤ D-1 := by have := D_big; omega
    simpa [M] using Nat.pow_le_pow_right hqi hD
  apply (with_remainders hf hpos h hr).expand (b := fun i => 2*N i) hf
  · filter_upwards [hb] with i hi
    apply bs_mono
    rw [N_eq]
    exact (Nat.mul_le_mul_right _ hi).trans (Nat.le_mul_of_pos_left _ (by decide))
  · have hd : nH ≪ₛ vn (fun i => (k i).natAbs * M i) := by
      rw [nH_mul, vn_mul, abs_val hpos]
      exact hbig.mul_right _
    have hn : vn (fun i => 2*N i) = 2*nH := by to_ev; simp
    rw [hn]
    apply (SLe.smul (mild_num 2) hd).trans
    apply SLe.of_le (vn_nonneg _)
    apply vn_le.mpr
    filter_upwards with i
    rw [card_bs]
    omega

end CubeRig

open CubeRig in
/-- The dense rotation relation forces the two flat functions to agree modulo
a small list on the full interval. -/
theorem TRel.list_sub [Scale] {F G : TF} (h : TRel F G) (hf : Flat F) (hg : Flat G) :
    Listed (rH^8/nH) bN (F-G) := by
  obtain ⟨a,b,ha,hb,hs⟩ := pair_lists h hf hg false
  obtain ⟨p,q,hp,hq,hl⟩ := pair_lists h hf hg true
  have hm : Mild (vz (a*b)) := by
    rw [vz_mul]
    exact (ha.small rfl).mul (hb.small rfl)
  have hbig : qH ≪ₛ vz (p*q) := by
    rw [vz_mul,qH_eq,sq]
    exact (hp.large rfl).mul (hq.large rfl)
  have hM := short_list (hf.sub hg) ((ha.prod_bounds hb).mono fun _ hi => hi.1) hm hs
  apply (long_list (hf.sub hg) (hp.prod_bounds hq) hbig hl hM).mono
  rw [qH_eq, ← mul_div_assoc, ← pow_add]
  exact (SLe.of_le (pow_nonneg rH_pos.le _)
    (pow_le_pow_right₀ rH_gt_one.le (by decide))).div_right _

end E773
