import Submission.Proof.MateGateTrace
import Submission.Proof.MateGateProper
import Submission.Proof.SeedAmplifyCharts

/-! Uniform raw charts. Three auxiliary inputs here are the RATIONAL numbers
(4-dᵢ)/dᵢ, not chord roots. The next module substitutes and clears them.
The index A is a subset of eight bits. If a sign s fails the unit equations,
the s-factor of the mask evaluated on s flips back to the genuine completion
and vanishes. At the genuine completion every factor is nonzero. -/
namespace MateGate.Mask
noncomputable section
open SeedAmplify MateGate.Solve MateGate.Rad Finset MvPolynomial
open scoped Classical
abbrev Vars := Input ⊕ Fin 3
abbrev P := MvPolynomial Vars ℚ
def d (i : Fin 3) : P := X (.inr i)
abbrev Alg := Tower d
def point (k : Fin 6) (b : Bool) : Alg := base d (X (.inl (k,b)))
def half : Alg := base d (C (1/2))
def station (a : Sign) (i : Fin 3) := chord half (point (first i)) (point (second i)) (Rad.flip (bit a i) (roots d i))

def mask (A : Finset Sign) := avoid point (station idSign) * ∏ a ∈ A, defect (station a)
def mass (A : Finset Sign) := (den (station idSign) * mask A)^2
def moment (A : Finset Sign) (b : Bool) := num (station idSign) b * den (station idSign) * (mask A)^2
/-- `re.re.re` (times 8) gives actual base POLYNOMIAL coefficients. -/
def raw (A : Finset Sign) (b : Bool) : P × P := (trace8 d (moment A b),trace8 d (mass A))

def args (v : Fin 6 → ℂ) : Vars → ℝ := Sum.elim (fun j => xy (v j.1) j.2)
  (fun i => radicand (xy (v (first i))) (xy (v (second i))))
abbrev ev (v : Fin 6 → ℂ) := Expr.readPoly (args v)

variable {v : Fin 6 → ℂ} {p : ℂ} {c : Fin 3 → ℂ}
private theorem specialize (H : Frame v p c) (unique : ∀ q, Completes v q → q=p) :
    ∃ A : Finset Sign, ∀ b, ev v (raw A b).2 ≠ 0 ∧ ev v (raw A b).1 = xy p b * ev v (raw A b).2 := by
  choose t ht hc using fun i => actual_chord (H.pairs i) (H.bars i).1 (H.bars i).2
  have hd (i) : t i^2 = ev v (d i) := by simpa only [d,ev,Expr.readPoly,eval₂Hom_X',args,Sum.elim_inr] using ht i
  let rd := read d (ev v) t hd
  let realC (s : Sign) (i : Fin 3) := cx (chord (1/2) (xy (v (first i))) (xy (v (second i))) (Rad.flip (bit s i) (t i)))
  have good : realC idSign = c := by funext i; simp only [realC,bit_id,Rad.flip,Bool.false_eq_true,if_false,hc,cx_xy]
  have rp (s : Sign) : post (rd s) point = xy6 v := by
    funext i b; change read d (ev v) t hd s (base d (X (.inl (i,b)))) = _
    rw [read_base]; simp [ev,Expr.readPoly,args,xy6]
  have rh (s : Sign) : rd s half = 1/2 := by unfold half rd; rw [read_base]; norm_num [ev,Expr.readPoly]
  have rr (a s : Sign) (i : Fin 3) (b : Bool) : rd s (station a i b) =
      chord (1/2) (xy (v (first i))) (xy (v (second i))) (Rad.flip (bit a i) (Rad.flip (bit s i) (t i))) b := by
    have pt (k : Fin 6) : rd s ∘ point k = xy (v k) := congrFun (rp s) k
    have rt : rd s (Rad.flip (bit a i) (roots d i)) = Rad.flip (bit a i) (Rad.flip (bit s i) (t i)) := by
      cases bit a i <;> simp [rd,Rad.flip]
    simp only [station,map_chord,rh,pt,rt]
  have zero (s : Sign) : post (rd s) (station idSign) = xy3 (realC s) := by
    funext i b; simp only [post,rr,bit_id,Rad.flip,Bool.false_eq_true,if_false,xy3,realC,xy_cx]
  have start (s : Sign) : post (rd idSign) (station s) = xy3 (realC s) := by
    funext i b; simp only [post,rr,bit_id,Rad.flip,Bool.false_eq_true,if_false,xy3,realC,xy_cx]
  have double (s : Sign) : post (rd s) (station s) = xy3 c := by
    funext i b; simp only [post,rr,flip_twice,hc]
  let A := univ.filter fun s => defect (xy3 (realC s)) ≠ 0
  obtain ⟨nz,ok,proper⟩ := frame_tests H
  have live : rd idSign (mask A) ≠ 0 := by
    simp only [mask,map_mul,map_avoid,rp,zero,good,map_prod,map_defect,start]
    exact mul_ne_zero proper (prod_ne_zero_iff.mpr fun a ha => (mem_filter.mp ha).2)
  have pass (s : Sign) (hm : rd s (mask A) ≠ 0) : defect (xy3 (realC s))=0 := by
    by_contra fail; have mem : s ∈ A := mem_filter.mpr ⟨mem_univ _,fail⟩
    have allGood := (mul_ne_zero_iff.mp (by simpa only [mask,map_mul,map_prod,map_defect] using hm)).2
    exact (prod_ne_zero_iff.mp allGood s mem) (by rw [double,ok])
  have avoids (s : Sign) (hm : rd s (mask A) ≠ 0) : avoid (xy6 v) (xy3 (realC s)) ≠ 0 :=
    (mul_ne_zero_iff.mp (by simpa only [mask,map_mul,map_avoid,rp,zero] using hm)).1
  have readout (s : Sign) (b : Bool) : rd s (moment A b) = xy p b * rd s (mass A) := by
    simp only [moment,mass,map_mul,map_pow,map_num,map_den,zero]
    by_cases hs : rd s (mask A)=0
    · simp [hs]
    by_cases hz : den (xy3 (realC s))=0
    · simp [hz]
    have bars (i : Fin 3) := chord_unit (H.pairs i) (t := Rad.flip (bit s i) (t i)) (by cases bit s i <;> simp [Rad.flip,ht])
    have he := unique _ (tests_complete H.pairs bars hz (pass s hs) (avoids s hs))
    rw [decoded_num hz b,he]; ring
  have pos : 0 < ev v (trace8 d (mass A)) := by
    rw [read_trace d (ev v) t hd]; change 0 < ∑ s, rd s (mass A)
    simp only [mass,map_pow,map_mul,map_den,zero]
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨idSign,mem_univ _,sq_pos_of_ne_zero (mul_ne_zero (good ▸ nz) live)⟩
  refine ⟨A,fun b => ⟨pos.ne',?_⟩⟩
  change ev v (trace8 d (moment A b)) = xy p b * ev v (trace8 d (mass A))
  rw [read_trace d (ev v) t hd,read_trace d (ev v) t hd,mul_sum]
  exact sum_congr rfl (fun s _ => readout s b)

theorem raw_applies (unique : ∀ q, Completes v q ↔ q=p) : ∃ A : Finset Sign, ∀ b,
    ev v (raw A b).2 ≠ 0 ∧ ev v (raw A b).1 = xy p b * ev v (raw A b).2 := by
  obtain ⟨c,H⟩ := frame_iff.mp ((unique p).mpr rfl); exact specialize H (fun q => (unique q).mp)
end
end MateGate.Mask
