import Mathlib

/-! Geometric split kernel for two complex clusters of abscissas. -/
namespace Erdos101.ComplexSplit
noncomputable section
open Finset
open scoped Classical

/-- Four directions suffice; no complex-angle partition is needed. -/
def proj : Fin 4 → ℂ →ₗ[ℝ] ℝ := ![Complex.reLm, -Complex.reLm, Complex.imLm, -Complex.imLm]
lemma proj_le (a : Fin 4) (z : ℂ) : |proj a z| ≤ ‖z‖ := by
  fin_cases a <;> first | exact Complex.abs_re_le_norm _ | exact Complex.abs_im_le_norm _ | simpa [proj] using Complex.abs_re_le_norm z | simpa [proj] using Complex.abs_im_le_norm z
lemma proj_some (z : ℂ) : ∃ a : Fin 4, ‖z‖ ≤ 2*proj a z := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  have hh : ‖z‖≤2*|z.re| ∨ ‖z‖≤2*|z.im| := by by_contra! hh; linarith [hh.1,hh.2]
  rcases hh with h|h
  · rcases le_total 0 z.re with p|p
    · exact ⟨0,by simpa [proj,abs_of_nonneg p] using h⟩
    · exact ⟨1,by simpa [proj,abs_of_nonpos p] using h⟩
  · rcases le_total 0 z.im with p|p
    · exact ⟨2,by simpa [proj,abs_of_nonneg p] using h⟩
    · exact ⟨3,by simpa [proj,abs_of_nonpos p] using h⟩

private lemma proj_pos {z s : ℂ} {a : Fin 4} (hz : z≠0) (h : ‖z‖ ≤ 2*proj a z) (h1 : ‖s-1‖≤1/8) :
    0 < proj a ((s-1/2)*z) := by
  have hp := (proj_le a ((s-1)*z)).trans_eq (norm_mul ..)
  have hp' := (abs_le.mp (hp.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg z)))).1
  rw [show (s-1/2)*z=(s-1)*z+(1/2:ℝ) • z by simp [Complex.real_smul]; ring, map_add,map_smul,smul_eq_mul]
  linarith [norm_pos_iff.mpr hz]
private lemma proj_neg {z s : ℂ} {a : Fin 4} (hz : z≠0) (h : ‖z‖ ≤ 2*proj a z) (h1 : ‖s‖≤1/8) :
    proj a ((s-1/2)*z) < 0 := by
  have hp := (proj_le a (s*z)).trans_eq (norm_mul ..)
  have hp' := (abs_le.mp (hp.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg z)))).2
  rw [show (s-1/2)*z=s*z-(1/2:ℝ) • z by simp [Complex.real_smul]; ring, map_sub,map_smul,smul_eq_mul]
  linarith [norm_pos_iff.mpr hz]

structure System (V E : Type*) where
  side : V → Bool
  x : V → ℂ
  y : V → ℂ
  pt : E → Bool → Bool → V
  m : E → ℂ
  b : E → ℂ
  side_pt : ∀ e k j, side (pt e k j)=k
  mark : ∀ e k j, y (pt e k j)=m e*x (pt e k j)+b e

namespace System
variable {V E : Type*} (S : System V E)

def sameGraph : SimpleGraph V where
  Adj u v := u≠v ∧ ∃ e k j j', S.pt e k j=u ∧ S.pt e k j'=v
  symm := ⟨fun u v ⟨hne,e,k,j,j',hu,hv⟩ => ⟨hne.symm,e,k,j',j,hv,hu⟩⟩
lemma same_component (e : E) (k j j' : Bool) :
    S.sameGraph.connectedComponentMk (S.pt e k j) = S.sameGraph.connectedComponentMk (S.pt e k j') := by
  by_cases h : S.pt e k j=S.pt e k j'
  · rw [h]
  exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ⟨h,e,k,j,j',rfl,rfl⟩

/-- Select the residual baseline through *two labels*: no averaging slope or width
ratio between the two monochrome internal ranges is needed. -/
lemma normalize [Fintype V] {g : ℝ} (hg : 0<g)
    (hsep : ∀ u v, S.side u≠S.side v → g≤‖S.x u-S.x v‖)
    (base : Bool→V) (hbase : ∀ k, S.side (base k)=k)
    (nh : ¬∃ m b : ℂ, ∀ u, S.y u=m*S.x u+b) :
    ∃ (q : V) (W : V→ℂ) (s : E→ℂ), W q=1 ∧ (∀u, ‖W u‖≤1) ∧ (∀k, W (base k)=0) ∧
      ∀ e u v i j, W (S.pt e u i)-W (S.pt e v j)=s e*(S.x (S.pt e u i)-S.x (S.pt e v j)) := by
  have hin : S.x (base true)-S.x (base false)≠0 := by
    intro h
    have hz := hsep (base true) (base false) (by simp [hbase]); rw [h,norm_zero] at hz; linarith
  let m := (S.y (base true)-S.y (base false))/(S.x (base true)-S.x (base false))
  let b := S.y (base false) - m*S.x (base false)
  let w := fun u => S.y u - m*S.x u-b
  have h0 (k : Bool) : w (base k)=0 := by
    cases k
    · dsimp [w,b]; ring
    · dsimp [w,b,m]; field_simp [hin]; ring
  have : Nonempty V := ⟨base false⟩
  obtain ⟨q,_,hm⟩ := exists_max_image univ (fun v => ‖w v‖) univ_nonempty
  have hn : w q ≠ 0 := by
    intro h; apply nh; refine ⟨m,b,fun u => ?_⟩
    have hu := hm u (mem_univ _); rw [h,norm_zero,norm_le_zero_iff] at hu; dsimp [w] at hu; linear_combination hu
  refine ⟨q,fun v => w v/w q,fun e => (S.m e-m)/w q,div_self hn,fun u => ?_,fun k => by simp [h0],?_⟩
  · rw [norm_div,div_le_one (norm_pos_iff.mpr hn)]; exact hm u (mem_univ _)
  · intro e u v i j; dsimp [w]; rw [S.mark,S.mark]; ring

lemma walk_bound {G : SimpleGraph V} {W : V→ℂ} {B : ℝ}
    (h : ∀ u v, G.Adj u v → ‖W u-W v‖≤B) {u v : V} (p : G.Walk u v) : ‖W u-W v‖ ≤ (p.length:ℝ)*B := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    calc ‖W u-W v‖ ≤ ‖W u-W w‖+‖W w-W v‖ := norm_sub_le_norm_sub_add_norm_sub ..
       _ ≤ B+(p.length:ℝ)*B := add_le_add (h u w e) ih
       _ = _ := by simp [add_mul, add_comm]

/-- Signs from clustered residual slopes. `width` controls only the diameter of each
of the two same-color abscissa sets; `g` is any positive lower bound on the cross
color distance. `D` is any real bound on the same-color graph distance. -/
theorem split [Fintype V] {g width D : ℝ} (hg : 0<g) (hw : 0≤width) (hd : 0≤D)
    (hsep : ∀u v, S.side u≠S.side v → g ≤ ‖S.x u-S.x v‖)
    (hclose : ∀u v, S.side u=S.side v → ‖S.x u-S.x v‖≤width)
    (hdiam : ∀u v, S.sameGraph.Reachable u v → (S.sameGraph.dist u v:ℝ) ≤ D)
    (hsmall : 128*(D+1)*width ≤ g)
    (base : Bool→V) (hbase : ∀ k, S.side (base k)=k) (nh : ¬∃ m b : ℂ, ∀u, S.y u=m*S.x u+b)
    (axis : Bool→Fin 4) (hdx : ∀e k, S.x (S.pt e k true)-S.x (S.pt e k false)≠0)
    (pinned : ∀e k, let dx := S.x (S.pt e k true)-S.x (S.pt e k false); ‖dx‖ ≤ 2*proj (axis k) dx) :
    let comp := S.sameGraph.connectedComponentMk
    ∃ (k : Bool) (q lo a : V) (score : V→ℝ), S.side q=k ∧ S.side lo=k ∧ S.side a= !k ∧ comp q≠comp lo ∧
      ∀e, comp (S.pt e (!k) false)=comp a →
        (comp (S.pt e k false)=comp q → score (S.pt e (!k) false)<score (S.pt e (!k) true)) ∧
        (comp (S.pt e k false)=comp lo → score (S.pt e (!k) true)<score (S.pt e (!k) false)) := by
  intro comp
  obtain ⟨q,W,s,hq,hW,hbase0,hinc⟩ := S.normalize hg hsep base hbase nh
  have hbound (e : E) : ‖s e‖≤2/g := by
    rw [le_div_iff₀ hg]; let u := S.pt e true false; let v := S.pt e false false
    have h := hinc e true false false false
    have hz : g≤‖S.x u-S.x v‖ := hsep _ _ (by simp [u,v,S.side_pt]); have heq := congrArg norm h
    change ‖W u-W v‖=‖s e*(S.x u-S.x v)‖ at heq; rw [norm_mul] at heq
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans (heq.symm.le.trans ((norm_sub_le _ _).trans (by linarith [hW u,hW v])))
  have hstep (u v : V) (ha : S.sameGraph.Adj u v) : ‖W u-W v‖ ≤ (2/g)*width := by
    obtain ⟨_,e,k,i,j,rfl,rfl⟩ := ha
    rw [hinc,norm_mul]; exact mul_le_mul (hbound _) (hclose _ _ (by simp [S.side_pt])) (norm_nonneg _) (by positivity)
  have hdiff {u v : V} (huv : comp u = comp v) : ‖W u-W v‖ ≤ 1/32 := by
    have hr := SimpleGraph.ConnectedComponent.exact huv
    obtain ⟨p,hp⟩ := hr.exists_walk_length_eq_dist
    have h := walk_bound hstep p
    rw [hp] at h
    suffices hh : (S.sameGraph.dist u v:ℝ)*(2/g*width) ≤ 1/32 by exact h.trans hh
    apply (mul_le_mul_of_nonneg_right (hdiam _ _ hr) (by positivity : 0≤2/g*width)).trans
    apply (le_div_iff₀ (by norm_num : 0<(32:ℝ))).mpr
    field_simp; nlinarith only [hsmall,mul_nonneg hd hw,hw]
  let k := S.side q
  let a := base (!k); let lo := base k; let d := S.x lo-S.x a
  have hl : comp q ≠ comp lo := by
    intro he; have h := hdiff he; rw [hq,hbase0] at h; norm_num at h
  let score (u : V) := proj (axis (!k)) (d*W u - S.x u/2)
  refine ⟨k,q,lo,a,score,rfl,hbase _,hbase _,hl,fun e he => ?_⟩
  let v := S.pt e k false; let u := S.pt e (!k) false; let u' := S.pt e (!k) true
  have hu : ‖W u‖≤1/32 := by simpa only [u,a,hbase0,sub_zero] using hdiff he
  have hwk : ‖d-(S.x v-S.x u)‖ ≤ 2*width := by
    rw [show d-(S.x v-S.x u)=(S.x lo-S.x v)-(S.x a-S.x u) by dsimp [d]; ring]
    apply (norm_sub_le ..).trans
    have h1 := hclose lo v (by simp [lo,v,hbase,S.side_pt]); have h2 := hclose a u (by simp [a,u,hbase,S.side_pt]); linarith
  have hdrift : ‖d*s e-(W v-W u)‖ ≤ 1/32 := by
    rw [hinc,show d*s e-s e*(S.x v-S.x u) = (d-(S.x v-S.x u))*s e by ring,norm_mul]
    apply (mul_le_mul hwk (hbound e) (norm_nonneg _) (by positivity)).trans
    rw [←mul_div_assoc,div_le_iff₀ hg]; nlinarith only [hsmall,mul_nonneg hd hw]
  let dx := S.x u'-S.x u
  have hs : score u'-score u = proj (axis (!k)) ((d*s e-1/2)*dx) := by
    rw [show score u'-score u = proj (axis (!k)) (d*(W u'-W u) - dx/2) by dsimp [score,dx]; rw [←map_sub]; ring_nf]
    rw [hinc]; dsimp [dx]; congr 1; ring
  have hz (a : ℂ) (ha : ‖W v-a‖≤1/32) : ‖d*s e-a‖≤1/8 := by
    rw [show d*s e-a=(d*s e-(W v-W u))+(W v-a)-W u by ring]
    apply (norm_sub_le ..).trans
    have h := norm_add_le (d*s e-(W v-W u)) (W v-a); linarith only [h,hdrift,hu,ha]
  constructor
  · intro hh
    have hh' : ‖W v-1‖ ≤ 1/32 := by simpa only [hq] using hdiff hh
    have h := proj_pos (hdx e (!k)) (pinned e (!k)) (hz _ hh'); rw [←hs] at h; exact sub_pos.mp h
  · intro hh
    have hh' : ‖W v-0‖ ≤ 1/32 := by simpa only [v,lo,hbase0] using hdiff hh
    have h := proj_neg (hdx e (!k)) (pinned e (!k)) (by simpa only [sub_zero] using hz _ hh'); rw [←hs] at h; exact sub_neg.mp h

/-- Pin one compass projection on each color, retaining a sixteenth of arbitrary
marked edges. The displacement may have arbitrarily small length. -/
lemma pin (A : Finset E) : ∃ axis : Bool→Fin 4, ∃ B : Finset E, B⊆A ∧ A.card ≤ 16*B.card ∧
    ∀ e ∈ B, ∀ k, let dx := S.x (S.pt e k true)-S.x (S.pt e k false); ‖dx‖ ≤ 2*proj (axis k) dx := by
  let dx := fun e k => S.x (S.pt e k true)-S.x (S.pt e k false)
  let f := fun e k => (proj_some (dx e k)).choose
  have hz : Fintype.card (Bool→Fin 4)=16 := by decide
  obtain ⟨axis,_,ha⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (f:=f) (s:=A)
    (t:=univ) (b:=(A.card:ℝ)/16) (fun _ _ => mem_univ _) univ_nonempty (by simp [hz];ring_nf; rfl)
  refine ⟨axis,A.filter (f · = axis),filter_subset ..,?_,?_⟩
  · exact_mod_cast (show (A.card:ℝ)≤16*(A.filter (f · = axis)).card by linarith)
  · intro e he k; rw [← (mem_filter.mp he).2]; exact (proj_some (dx e k)).choose_spec

end System
end
end Erdos101.ComplexSplit

