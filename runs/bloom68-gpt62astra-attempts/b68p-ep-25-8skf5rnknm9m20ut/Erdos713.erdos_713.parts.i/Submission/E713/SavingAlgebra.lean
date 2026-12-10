import Submission.E713.SavingLog
import Submission.E713.SavingTransfer

/-! # Quantitative exponent consequences of the finite link estimates -/
namespace E713.SavingProof
open MildProof
noncomputable section

variable {n D k K M Q r b s : ℕ} {e a : ℝ}

lemma coarse_exponents (sc : Scale n e) (h : Transfer n D (levels (n^2)) k K M Q r b s)
    (hD : lg n D ≤ 1/2 + e) (hk : lg n k ≤ a + e) (ha : a ≤ 1/2 + e)
    (hsep : 100*e < a) (hq : 2+a-10*e ≤ lg n Q) :
    2+a-12*e ≤ lg n s ∧ 2-32*e ≤ lg n K + lg n M := by
  logged ht := sc; h.retained
  logged hs := sc; h.coarse
  rw [lg_pow] at hs; norm_num only [Nat.cast_ofNat] at hs ht
  have hslo : 2+a-12*e ≤ lg n s := by
    simp only [max_def] at ht; split_ifs at ht <;> linarith only [sc.pos,hD,hq,ht,hsep]
  refine ⟨hslo,?_⟩
  rw [max_def] at hs; split_ifs at hs <;> linarith only [sc.pos,hs,hk,ha,hslo,hsep]

lemma Scale.weaken (sc : Scale n e) {u : ℝ} (he : e ≤ u) : Scale n u :=
  ⟨sc.hn,sc.pos.trans_le he,fun m hm ↦ (sc.small m hm).trans he,sc.logB.trans he⟩

lemma initial_inc {T : ℕ} (sc : Scale n e) (hk : e < lg n k) (hT : 2-e ≤ lg n T)
    (hTp : 0 < T) (ho : k*T ≤ T + levels n * Q) : 2+lg n k-3*e ≤ lg n Q := by
  logged h := sc; ho
  rw [lg_times (pos_of_lg (sc.pos.trans hk)) hTp,max_def] at h
  split_ifs at h <;> linarith only [sc.pos,h,hk,hT]

/-- The full opposite band must have nearly maximal first mass, even though the
mixed-link estimates were applied only to `M` members of it. -/
lemma transferred_mass {T : ℕ} (sc : Scale n e) (h : Transfer n D (levels (n^2)) k K M Q r b s)
    (hD : lg n D ≤ 1/2 + e) (hk : lg n k ≤ a + e) (ha : a ≤ 1/2 + e)
    (hsep : 100*e < a) (hq : 2+a-10*e ≤ lg n Q)
    (cap : Q ≤ M*(2*K)^2) (slots : K*M ≤ T) (hp : 0 < K) :
    2-32*e ≤ lg n T ∧ 2-32*e ≤ lg n K + lg n M := by
  have hh := (coarse_exponents sc h hD hk ha hsep hq).2
  have hQ := pos_of_lg (by linarith only [sc.pos,hsep,hq] : 0 < lg n Q)
  have hm : 0 < M := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at cap; omega
  exact ⟨hh.trans ((lg_times hp hm).ge.trans (lg_mono sc.hn slots)),hh⟩

/-- From the first capped transfer to an incidence-rich reverse subfamily at
large common degree. The widths `e ≤ u` are intentionally independent: the
first cap is obtained by invoking maximality at resolution `u`. -/
theorem reverse_exponents {w c Q' : ℕ} {u : ℝ} (sc : Scale n e)
    (h : Transfer n D (levels (n^2)) k K M Q r b s) (hk : lg n k = a)
    (hD : lg n D ≤ 1/2 + e) (ha : a ≤ 1/2 + e) (eu : e ≤ u) (hu : 2000*u < a)
    (hK : lg n K ≤ a+u) (hkp : 0 < K) (hq : 2+a-10*e ≤ lg n Q)
    (cap : Q ≤ M*(2*K)^2) (slots : K*M ≤ n*D^2)
    (hmom : r^2 ≤ M^2*(r + D^2*w))
    (sel : w ≤ levels n * (2*c) * levels n * Q') (cap' : Q' ≤ M*(2*K)^2)
    (hcp : 0 < c) (degree : 0 < Q' → k*c ≤ D^2) :
    2+a-130*u ≤ lg n Q' ∧ 1-a-150*u ≤ lg n c := by
  have hp := sc.pos
  have hlo := (coarse_exponents sc h hD (by linarith) ha (by linarith) hq).1
  have hs : 0 < s := pos_of_lg (by linarith)
  have hQ : 0 < Q := pos_of_lg (by linarith)
  have hm : 0 < M := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at cap; omega
  logged hslot := sc; slots
  rw [lg_times hkp hm] at hslot
  logged hcap := sc; cap
  norm_num only [Nat.cast_ofNat] at hslot hcap
  have mhi : lg n M ≤ 2-a+16*e := by linarith only [hslot,hD,hq,hcap]
  logged hsup := sc; h.support
  have blo : 1-14*e-u ≤ lg n b := by linarith only [hlo,hsup,hK]
  logged hrf := sc; h.refined
  rw [lg_times h.bpos (by positivity),lg_pow,hk,max_def] at hrf
  norm_num only [Nat.cast_ofNat] at hrf
  have rlo : 4-a-44*u ≤ lg n r := by
    split_ifs at hrf <;> linarith only [hrf,hlo,blo,hK,hD,eu,ha,hu,hp]
  logged hmo := sc; hmom
  rw [lg_pow,max_def] at hmo
  norm_num only [Nat.cast_ofNat] at hmo
  have wlo : 3-123*u ≤ lg n w := by
    split_ifs at hmo <;> linarith only [hmo,rlo,mhi,hD,hu,eu,hp]
  logged sel' := sc; sel
  have hw : 0 < w := pos_of_lg (by linarith only [wlo,ha,eu,hu,hp])
  have hq' : 0 < Q' := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at sel; omega
  logged hdc := sc; degree hq'
  rw [lg_times (pos_of_lg (by linarith only [hk,hp,eu,hu])) hcp,hk] at hdc
  logged hc' := sc; cap'
  norm_num only [Nat.cast_ofNat] at hc' hdc
  constructor <;> linarith only [sel',hc',hdc,hD,wlo,mhi,hK,eu,hp]

/-- Once both caps are known, the dense suborder contradicts the hereditary
bound. `C` is independent of the order, charged to the log error. -/
theorem dense_exponents {I M' K' c z i d p A C : ℕ} {u v : ℝ} (sc : Scale n e)
    (hk : lg n k = a) (hD : lg n D ≤ 1/2+e) (ha : a ≤ 1/2+e)
    (heu : e ≤ u) (huv : u ≤ v) (hv : 100000*v < a)
    (hc : 1-a-150*u ≤ lg n c) (hm : 2-640*u ≤ lg n K' + lg n M')
    (hK : lg n K' ≤ a+v) (hM : 0 < M') (hI : k*I ≤ n*D^2)
    (hcycle : M'*c^2 ≤ I*i) (hz : k*z ≤ 2*D^2)
    (hd : 0 < d) (hmain : k*i ≤ levels n*(2*d)*A)
    (hpa : d*p ≤ A) (hza : A ≤ z*D) (hDa : A ≤ p*D)
    (hC : lg n C ≤ e) (hspot : A^2 ≤ C*(p+z)^3) : False := by
  have he := sc.pos
  have km : 0 < k := pos_of_lg (by linarith only [hk,hv,huv,heu,he])
  have cm : 0 < c := pos_of_lg (by linarith only [ha,hc,hv,huv,heu,he])
  have hi : 0 < I*i := (Nat.mul_pos hM (Nat.pow_pos cm)).trans_le hcycle
  have ip : 0 < I := Nat.pos_of_mul_pos_right hi
  have im : 0 < i := Nat.pos_of_mul_pos_left hi
  have hA : 0 < A := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hmain; omega
  have zpos : 0 < z := Nat.pos_of_mul_pos_right (hA.trans_le hza)
  have ppos : 0 < p := Nat.pos_of_mul_pos_right (hA.trans_le hDa)
  have hdd : d ≤ D := Nat.le_of_mul_le_mul_right ((hpa.trans hDa).trans_eq (Nat.mul_comm ..)) ppos
  logged h1 := sc; hI
  logged h2 := sc; hcycle
  logged h3 := sc; hz
  logged h4 := sc; hmain
  logged h5 := sc; hpa
  logged h6 := sc; hza
  logged h7 := sc; hspot
  rw [lg_times km ip,hk] at h1; rw [lg_times hM (by positivity),lg_pow] at h2
  rw [lg_times km zpos,hk] at h3; rw [lg_times km im,hk] at h4; rw [lg_times hd ppos] at h5
  rw [lg_pow,max_def] at h7
  norm_num only [Nat.cast_ofNat] at h1 h2 h3 h4 h5 h6 h7
  have ilo : 2-2*a-1000*v ≤ lg n i := by linarith only [h1,h2,hD,hK,hm,hc,heu,huv,he]
  have dhi := (lg_mono sc.hn hdd).trans hD
  split_ifs at h7 <;> linarith only [h3,h4,h5,h6,h7,ilo,hC,dhi,hD,hv,huv,heu,he]

end
end E713.SavingProof
