import Submission.J.Affine
import Submission.J.Diff
import Submission.J.Smooth
import Submission.J.Clash
import Submission.J.Integrate
noncomputable section
namespace Erdos104.J
open Erdos104 D A M L I Filter Topology
open scoped ContDiff
variable {ι : Type} [Fintype ι] {S : Set (TrioV ι)} {m o : ι}
variable {s k r c : ℝ} {f : FieldV ι} {t : Tune} {u v : Vec ι}

private lemma preserve (s : ℝ) (t : Tune) (j : R) (m : ℝ) (p q : Pt) (d : ℝ) :
    3*centralDiff s t j m (p-q) d - 3*centralDiff s t j m (p-(2:ℝ)•q) d +
    centralDiff s t j m (p-(3:ℝ)•q) d = centralDiff s t j m p d := by
  have he (c : ℝ) : raw s (p-c•q) = raw s p - c*raw s q := by
    simp only [raw,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  have h1 := he 1
  rw [one_smul,one_mul] at h1
  simp only [centralDiff,second,he,h1];ring

private lemma chord_smooth (hr : 0 < r) (hf : Continuous f) (hc : Chord s t k m S r f) :
    ∃ g : ℕ → FieldV ι, (∀ n, ContDiff ℝ 2 (g n)) ∧ (∀ p, Tendsto (fun n => g n p) atTop (𝓝 (f p))) ∧
      ∀ n, Chord s t k m S (r/2) (g n) := by
  obtain ⟨g,hg,hlim,he⟩ := smooth (by positivity : 0 < r/6) hf
  refine ⟨g,hg,hlim,?_⟩
  intro n x hx j hj p hp u ha hb
  apply he; intro w hw
  let v := u • dir (x j m)
  have hq (q : Pt) (hq : ‖q‖ ≤ 3*‖w‖) :
      (f (p+v-q) - (2:ℝ) • f (p-q) + f (p-v-q)) ⬝ᵥ x j = k*centralDiff s t j (x j m) (p-q) u := by
    rw [add_sub_right_comm, sub_right_comm p v q]
    have h (y : Pt) (hy : ‖y‖ < r/2) : ‖y-q‖ < r := (norm_sub_le _ _).trans_lt (by linarith)
    apply hc x hx j hj (p-q) (h _ hp)
    · rw [← add_sub_right_comm];exact h _ ha
    · rw [← sub_right_comm];exact h _ hb
  have h₁ := hq w (by linarith [norm_nonneg w])
  have h₂ := hq ((2:ℝ)•w) (by rw [norm_smul];norm_num;linarith [norm_nonneg w])
  have h₃ := hq ((3:ℝ)•w) (by rw [norm_smul];norm_num)
  change (retro f (p+v) w - (2:ℝ) • retro f p w + retro f (p-v) w) ⬝ᵥ x j = _
  simp only [retro,add_dotProduct,sub_dotProduct,smul_dotProduct,smul_eq_mul] at h₁ h₂ h₃ ⊢
  linear_combination 3*h₁-3*h₂+h₃+k*preserve s t j (x j m) p w u

lemma rigid_smooth (hp : Pencils m o S) (hr : 0 < r) (hs : 0 < s) (ha : Allowed s m S t)
    (hf : ContDiff ℝ 2 f) (hc : Chord s t k m S r f) :
    k = 0 ∧ ∃ A : Params ι, Free m S A ∧ ∀ p, ‖p‖ < r → f p = poly A p := by
  obtain ⟨c,hk,hc'⟩ := force_symbol (k := k) hp hs ha
  have hid (p) (h : ‖p‖ < r) := hc' p _ (symbol hf hc p h)
  have seg {x : TrioV ι} (hx : x ∈ S) {u v : Vec ι} (hu : Forms m x u v) : Segment s c r u v f :=
    integrate hf (fun p h => hid p h x hx _ _ hu)
  obtain ⟨x,hx⟩ := hp.nz
  obtain ⟨u,v,hu⟩ := forms hp hx
  obtain rfl := clash (seg hx hu) hr
  obtain ⟨A,hA,hA'⟩ := second_poly f
  have h₀ : ‖(0:Pt)‖ < r := by simpa
  have hzero (x) (hx : x ∈ S) (u v) (hu : Forms m x u v) (w : Pt) :
      DD f 0 w w ⬝ᵥ pencil u v w = 0 := by simpa using hid 0 h₀ _ hx _ _ hu w
  refine ⟨hk rfl,A,?_,?_⟩
  · intro y hy j
    obtain ⟨u,v,hu⟩ := forms hp hy
    have hh := hzero y hy u v hu (dir (y j m))
    rw [←hu j] at hh
    rw [hA',hh,mul_zero]
  intro p hb
  rw [hA]
  apply sub_eq_zero.mp
  apply hp.span
  intro y hy j
  obtain ⟨u,v,hu⟩ := forms hp hy
  have he := remainder hf hr (seg hy hu) (hzero y hy _ _ hu) p hb (dir (y j m))
  rw [←hu j] at he
  simpa only [Taylor,sub_zero,sub_add_eq_sub_sub] using he

/-- A compatible bending of a ruled set of pencils must be an infinitesimal
reprojection. In particular no nonzero prescribed bend is possible. -/
theorem rigid (hp : Pencils m o S) (hr : 0 < r) (hs : 0 < s) (ha : Allowed s m S t)
    (hf : Continuous f) (hc : Chord s t k m S r f) :
    k = 0 ∧ ∃ A : Params ι, Free m S A ∧ ∀ p, ‖p‖ < r/2 → f p = poly A p := by
  obtain ⟨g,hg,hlim,he⟩ := chord_smooth hr hf hc
  have ht (n) := rigid_smooth hp (half_pos hr) hs ha (hg n) (he n)
  exact ⟨(ht 0).1,poly_closed (half_pos hr) (fun p _ => hlim p) (fun n => (ht n).2)⟩

end Erdos104.J
