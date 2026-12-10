import Submission.Proof.Work.DualSRankFaces10
import Submission.Proof.Work.DualSCutNet10
import Submission.Proof.Work.DualSShatter10

/-! # A cutting by original straddler tests, including degenerate families and repetitions

No approximation or perturbation of the test forms occurs in the straddler bounds. A
uniform but intentionally nonoptimal fanout suffices here. Carriers are closed hulls of
vertex tuples of length `d+1`. The data points need not lie in general position.
-/
namespace Erdos1083.DualSimplex10.Upstream.Cut20
open Function Set Module SignType
open scoped Finset
noncomputable section

variable {d : ℕ} {ι α : Type*}


def strictStraddlers [Fintype ι] (F : ι → Form d) (b : Fin (d+1) → E d) : Finset ι :=
  Finset.univ.filter (fun i => @decide (FormStraddles (F i) b) (Classical.propDecidable _))

@[simp] theorem mem_strictStraddlers [Fintype ι] {F : ι → Form d} {b : Fin (d+1) → E d} {i : ι} :
    i ∈ strictStraddlers F b ↔ FormStraddles (F i) b := by classical simp [strictStraddlers]


def originalFanout (d t : ℕ) : ℕ :=
  ((32*(4^((d+1)^2)+(d+1)^2+2)^2*t*(t.log2+1))+(d+1))^(d*(d+1))

private theorem choose_orig_net [Fintype ι] (F : ι → Form d) (t : ℕ) (ht : 0<t) :
    ∃ H : Finset ι, H.card ≤ 32*(4^((d+1)^2)+(d+1)^2+2)^2*t*(t.log2+1) ∧
    ∀ b : Fin (d+1) → E d, (∀ i ∈ H, ¬ FormStraddles (F i) b) → t*(strictStraddlers F b).card ≤ Fintype.card ι := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨∅,by simp,fun b _ => by simp [strictStraddlers]⟩
  | inr h =>
    let p (j : ι × Bool) := F j.1
    obtain ⟨H,_,hH,hh⟩ := CutNet.exists_hittingSet_indexed Finset.univ
      (straddlerRange (κ:=Fin (d+1)) p) Finset.univ_nonempty ht (fun S _ => card_simplexStraddlerTraces_le p S)
    refine ⟨H,hH,fun b hno => ?_⟩
    by_contra! hh'
    have he : CutNet.rangeOn Finset.univ (straddlerRange p b) = strictStraddlers F b := by
      ext i; simp only [CutNet.mem_rangeOn,Finset.mem_univ,true_and, mem_strictStraddlers]; change (∃ _ : Bool, FormStraddles (F i) b) ↔ _; simp
    obtain ⟨i,hi,⟨k,hk⟩⟩ := hh b (by rw [he,Finset.card_univ]; exact hh'.le)
    exact hno i hi hk



theorem rank_vertex_hull [Fintype ι] (F : ι → Form d) (n : ℕ) (x : E d)
    (hn : d ≤ faceRank F x + n) (hb : Bornology.IsBounded (faceRegion F (code F x))) :
    ∃ v : Fin (n+1) → E d, (∀ j, v j ∈ rankVertices F ∧ Subface (code F (v j)) (code F x)) ∧
    x ∈ convexHull ℝ (range v) := by
  classical
  by_cases he : faceRank F x = d
  · exact ⟨fun _ => x, fun _ => ⟨(mem_rankVertices F x).mpr he,Subface.refl _⟩,subset_convexHull ℝ _ ⟨0,rfl⟩⟩
  · cases n with
    | zero => exact (he (Nat.le_antisymm (faceRank_le F x) (by simpa using hn))).elim
    | succ n =>
      obtain ⟨a,ha,has⟩ := exists_incident_rank_vertex F x hb
      have hne : x≠a := fun eq => he (eq ▸ ha)
      have hker : ∀ i ∈ act F x, dotProduct (F i).1 (x-a) = 0 := by
        intro i hi
        have hx := mem_act.mp hi; have hay := mem_act.mp (act_subset has hi)
        rw [dotProduct_sub]; unfold eval at hx hay; linarith
      obtain ⟨t,ht,hs,hr⟩ := face_step_rank F x (x-a) hb (sub_ne_zero.mpr hne) hker
      let y := x+t • (x-a)
      obtain ⟨v,hv,hy⟩ := rank_vertex_hull F n y (by dsimp [y]; omega) (hb.subset (fun _ hz => (show Subface _ (code F y) from hz).trans hs))
      let w : Fin (n+2) → E d := Fin.cons a v
      refine ⟨w,Fin.cases ⟨(mem_rankVertices F _).mpr ha,has⟩ (fun j => ⟨(hv j).1,(hv j).2.trans hs⟩), ?_⟩
      have hsub : range v ⊆ range w := by rintro _ ⟨j,rfl⟩; exact ⟨j.succ,rfl⟩
      have hx : x ∈ segment ℝ a y := by
        refine ⟨t/(1+t),1/(1+t),by positivity,by positivity,by field_simp; ring, ?_⟩
        funext j; change (t/(1+t))*a j + (1/(1+t))*(x j+t*(x j-a j))=x j; field_simp; ring
      exact (convex_convexHull ℝ (range w)).segment_subset (subset_convexHull ℝ _ ⟨0,rfl⟩) (convexHull_mono hsub hy) hx
termination_by n



theorem exists_original_straddler_cut [Fintype ι] (X : Finset (E d)) (F : ι → Form d) (t : ℕ) (ht : 0<t) :
    ∃ B : Finset (Fin (d+1) → E d), B.card ≤ originalFanout d t ∧
    (∀ x ∈ X, ∃ b ∈ B, x ∈ convexHull ℝ (range b)) ∧
    ∀ b ∈ B, t*(strictStraddlers F b).card ≤ Fintype.card ι := by
  classical
  obtain ⟨H,hH,htest⟩ := choose_orig_net F t ht
  obtain ⟨_,c,_,_,_,hc,_⟩ := exists_pair_perturbation_with_simplex X (fun j : Empty => (j.elim : Form d)) (show (0:ℝ)<1 by norm_num)
  let J := H ⊕ Wall d
  let p : J → Form d := Sum.elim (fun j : H => F j.val) (simplexForm c)
  let candidates := Fintype.piFinset (fun _ : Fin (d+1) => rankVertices p)
  let B := candidates.filter (fun b => ∀ i ∈ H, ¬ FormStraddles (F i) b)
  have hJ : Fintype.card J = H.card+(d+1) := by simp only [J,Wall,Fintype.card_sum,Fintype.card_coe,Fintype.card_option,Fintype.card_fin]
  refine ⟨B,?_,?_,fun b hb => htest b (Finset.mem_filter.mp hb).2⟩
  · calc B.card ≤ candidates.card := Finset.card_filter_le ..
         _ = (rankVertices p).card^(d+1) := Fintype.card_piFinset_const ..
         _ ≤ ((Fintype.card J)^d)^(d+1) := Nat.pow_le_pow_left ((card_rankVertices p).trans (Nat.choose_le_pow ..)) _
         _ ≤ originalFanout d t := by rw [hJ,←pow_mul]; exact Nat.pow_le_pow_left (Nat.add_le_add_right hH _) _
  · intro x hx
    have hb : Bornology.IsBounded (faceRegion p (code p x)) := by
      apply (isBounded_closedSimplex c).subset
      intro z hz j
      have hs := hz (Sum.inr j)
      change sign (eval (simplexForm c j) z)=0 ∨ sign (eval (simplexForm c j) z)=sign (eval (simplexForm c j) x) at hs
      rw [sign_pos (hc hx j)] at hs
      exact hs.elim (fun h => le_of_eq (sign_eq_zero_iff.mp h).symm) (fun h => (sign_eq_one_iff.mp h).le)
    obtain ⟨b,hb,hbx⟩ := rank_vertex_hull p d x (by omega) hb
    refine ⟨b,Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun j => (hb j).1),?_⟩,hbx⟩
    intro i hi; rintro ⟨⟨j,hj⟩,⟨l,hl⟩⟩
    let u : J := Sum.inl ⟨i,hi⟩
    have hpos : code p (b j) u = 1 := sign_pos hj
    have hneg : code p (b l) u = -1 := sign_neg hl
    have hj' := (hb j).2 u; have hl' := (hb l).2 u
    rw [hpos] at hj'; rw [hneg] at hl'
    exact (by decide : (1 : SignType) ≠ -1) ((hj'.resolve_left (by decide)).trans (hl'.resolve_left (by decide)).symm)

end
end Erdos1083.DualSimplex10.Upstream.Cut20
