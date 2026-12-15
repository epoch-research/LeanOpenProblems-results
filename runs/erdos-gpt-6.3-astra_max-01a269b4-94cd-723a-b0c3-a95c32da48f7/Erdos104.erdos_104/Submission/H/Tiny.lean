import Submission.H.Base

noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame}

namespace TinyAux

open D.Linear

def error (u : Triple ℝ) : ℝ := u.1 + u.2.1 - u.2.2

def Controls (E : System) (p : Edge) (L : ℝ) : Prop :=
  ∀ A B C : ℕ → ℝ, paint A B C p = 0 → ∀ δ : ℝ, 0 ≤ δ →
    (∀ e ∈ E, |error (paint A B C e)| ≤ δ) → ∀ e ∈ E, ‖paint A B C e‖ ≤ L * δ

/-- The edgewise additive defect detects every based label on a nonsplitting system. -/
lemma based_bound {E : System} (hs : ¬splits E) (p : E) :
    ∃ L : ℝ, 0 < L ∧ Controls E p L := by
  let F : based ℝ p →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun d e => error (d.val e)
      map_add' := by intro u w; funext e; simp [error]; ring
      map_smul' := by intro r u; funext e; simp [error]; ring }
  have hinj : F.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun d hd => ?_
    obtain ⟨h0,A,B,C,heq⟩ := d.property
    have hl : labels A B C E := by
      intro e he
      have h : error (d.val ⟨e,he⟩) = 0 := congrFun hd ⟨e,he⟩
      rw [heq] at h
      exact sub_eq_zero.mp h
    have hc : (E.image (tag A B C)).card ≤ 1 :=
      le_of_not_gt fun h => hs ⟨A,B,C,hl,h⟩
    apply Subtype.ext
    funext e
    have h := Finset.card_le_one.mp hc _ (Finset.mem_image_of_mem _ e.property)
      _ (Finset.mem_image_of_mem _ p.property)
    exact (heq e).trans (h.trans ((heq p).symm.trans h0))
  obtain ⟨L,hL,hF⟩ := F.exists_antilipschitzWith hinj
  refine ⟨L,hL,fun A B C h0 δ hδ herr e he => ?_⟩
  let d : based ℝ p := ⟨fun f => paint A B C f, h0, A,B,C, fun _ => rfl⟩
  have hb : ‖F d‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).mpr fun f => by
    rw [Real.norm_eq_abs]
    exact herr _ f.property
  calc
    ‖paint A B C e‖ ≤ ‖d.val‖ := norm_le_pi_norm d.val ⟨e,he⟩
    _ ≤ (L : ℝ) * ‖F d‖ := hF.le_mul_norm (map_zero F) d
    _ ≤ (L : ℝ) * δ := mul_le_mul_of_nonneg_left hb L.coe_nonneg

lemma system_bound (E : System) :
    ∃ L : ℝ, 0 < L ∧ (¬splits E → ∀ p ∈ E, Controls E p L) := by
  by_cases hs : splits E
  · exact ⟨1,one_pos,fun h => (h hs).elim⟩
  by_cases he : E.Nonempty
  · have : Nonempty E := he.to_subtype
    choose L hL h using based_bound hs
    obtain ⟨q,_,hq⟩ := Finset.univ.exists_max_image L Finset.univ_nonempty
    refine ⟨L q,hL q,fun _ p hp A B C h0 δ hδ herr e hE => ?_⟩
    exact (h ⟨p,hp⟩ A B C h0 δ hδ herr e hE).trans
      (mul_le_mul_of_nonneg_right (hq _ (Finset.mem_univ _)) hδ)
  exact ⟨1,one_pos,fun _ p hp => (he ⟨p,hp⟩).elim⟩

/-- Compression makes the inverse bound uniform in the vertex names. -/
lemma uniform_bound (M : ℕ) : ∃ L : ℝ, 0 < L ∧
    ∀ {E : System}, N E ≤ M → ¬splits E → ∀ p ∈ E, Controls E p L := by
  choose L hL h using system_bound
  obtain ⟨G,_,hg⟩ := (box M).powerset.exists_max_image L (Finset.powerset_nonempty _)
  refine ⟨L G,hL G,?_⟩
  intro E hN hs p hp A B C h0 δ hδ herr e he
  obtain ⟨r,hr,X,Y,Z,hpaint⟩ := compress hN A B C
  have hu := h _ (mt (pullback r) hs) _ (Finset.mem_image_of_mem _ hp)
    X Y Z ((hpaint p hp).trans h0) δ hδ
  rw [← hpaint e he]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hg _ (Finset.mem_powerset.mpr hr)) hδ)
  refine hu ?_ _ (Finset.mem_image_of_mem _ he)
  intro f hf
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
  rw [hpaint x hx]
  exact herr x hx

/-- Choose one incident value per vertex, using the base edge when possible. -/
lemma representatives {E : System} {p : Edge} (hp : p ∈ E) (i : R) (u : Edge → ℝ)
    {r : ℝ} (h0 : u p = 0)
    (h : ∀ e ∈ E, ∀ f ∈ E, v e i = v f i → |u e - u f| ≤ r) :
    ∃ A : ℕ → ℝ, A (idx p i) = 0 ∧ ∀ e ∈ E, |A (idx e i) - u e| ≤ r := by
  have hrep (n : ℕ) : ∃ t : ℝ, (idx p i = n → t = 0) ∧
      ∀ e ∈ E, idx e i = n → |t - u e| ≤ r := by
    by_cases hn : idx p i = n
    · exact ⟨u p, fun _ => h0, fun e he h' => h _ hp _ he (Prod.ext rfl (hn.trans h'.symm))⟩
    by_cases hd : ∃ f ∈ E, idx f i = n
    · obtain ⟨f,hf,hfn⟩ := hd
      exact ⟨u f, fun hx => (hn hx).elim,
        fun e he h' => h _ hf _ he (Prod.ext rfl (hfn.trans h'.symm))⟩
    exact ⟨0,fun _ => rfl,fun e he h' => (hd ⟨e,he,h'⟩).elim⟩
  choose A hA hA' using hrep
  exact ⟨A,hA _ rfl,fun e he => hA' _ e he rfl⟩

lemma chord_error {x y m s ε d : ℝ} (hε : 0 ≤ ε) (hx : |x| ≤ d+d)
    (hc : |y - m*x| ≤ ε * |x|) (hm : |m-s| ≤ ε+ε) : |y - s*x| ≤ 6*ε*d := by
  have h := abs_sub_le y (m*x) (s*x)
  rw [← sub_mul, abs_mul] at h
  linarith only [h,hc,mul_le_mul_of_nonneg_right hm (abs_nonneg x),
    mul_le_mul_of_nonneg_left hx hε]

lemma defect {A B C x y s t u r : ℝ} (ha : |A - (t-u)*(y-s*x)| ≤ r)
    (hb : |B - (u-s)*(y-t*x)| ≤ r) (hc : |C - (t-s)*(y-u*x)| ≤ r) :
    |A+B-C| ≤ 3*r := by
  rw [abs_le] at *
  constructor <;> linarith

lemma unweight {K w x A t r : ℝ} (hk : 0 ≤ K) (hw : 1 ≤ K*|w|)
    (ha : |A| ≤ t) (he : |A - w*x| ≤ r) : |x| ≤ K*(t+r) := by
  calc
    |x| ≤ K*|w| * |x| := le_mul_of_one_le_left (abs_nonneg _) hw
    _ = K*|w*x| := by rw [abs_mul,mul_assoc]
    _ ≤ K*(t+r) := by
      apply mul_le_mul_of_nonneg_left _ hk
      rw [abs_sub_comm] at he
      linarith only [ha,(abs_sub_abs_le_abs_sub _ _).trans he]

/-- Two small intercepts for separated slopes force both coordinates to be small. -/
lemma position {K x y s t r : ℝ} (hk : 1 ≤ K) (hs : 1 ≤ K*|s-t|) (hb : |s| ≤ K)
    (hu : |y-s*x| ≤ r) (hv : |y-t*x| ≤ r) : max |x| |y| ≤ 3*K*K*r := by
  have hk' := zero_le_one.trans hk
  have hr := (abs_nonneg _).trans hu
  have hx : |x| ≤ K*(r+r) := by
    calc
      |x| ≤ K*|s-t| * |x| := le_mul_of_one_le_left (abs_nonneg _) hs
      _ = K*|s*x-t*x| := by rw [← sub_mul,abs_mul,mul_assoc]
      _ ≤ K*(r+r) := by
        rw [abs_sub_comm] at hu
        exact mul_le_mul_of_nonneg_left ((abs_sub_le _ _ _).trans (add_le_add hu hv)) hk'
  have hy := (abs_sub_abs_le_abs_sub _ _).trans hu
  rw [abs_mul] at hy
  have h₁ := le_mul_of_one_le_left hr hk
  have h₂ := le_mul_of_one_le_left (mul_nonneg hk' hr) hk
  exact max_le (by linarith only [hx,hr,h₁,h₂])
    (by linarith only [hy,h₁,h₂,mul_le_mul hb hx (abs_nonneg x) hk'])

end TinyAux

open TinyAux in
theorem constant_slopes (a : Frame) (M : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (b : Scene a) (S : System) (_ : S ⊆ b.E) (_ : b.ε ≤ ε) (_ : S.card ≤ M) (m : R → ℝ),
      (∀ e ∈ S, ∀ j : R, |b.m (v e j) - m j| ≤ ε) → hereditary S := by
  obtain ⟨L,_,hL⟩ := uniform_bound M
  obtain ⟨ε,hε,hsmall⟩ := exists_pos_mul_lt (show (0:ℝ) < 1 from one_pos)
    (36*a.K^4*(3*L+1))
  refine ⟨ε,hε,?_⟩
  intro b S hS hεb hM m hm E hES hcard
  by_contra hs
  have hN := (D.Labels.N_le_card E).trans ((Finset.card_le_card hES).trans hM)
  have hE := hES.trans hS
  have hk : 0 ≤ a.K := zero_le_one.trans a.hk
  obtain ⟨p,hp,p',hp',hne⟩ := Finset.one_lt_card.mp hcard
  -- Use the full displacement norm, including for a vertical configuration.
  let X (e : Edge) := (b.p e).1 - (b.p p).1
  let Y (e : Edge) := (b.p e).2 - (b.p p).2
  obtain ⟨q,hq,hmax⟩ := E.exists_max_image (fun e => ‖b.p e - b.p p‖) ⟨p,hp⟩
  let d := ‖b.p q - b.p p‖
  have hne' : b.p p' ≠ b.p p := fun heq =>
    hne (W.LayAux.chart_inj b (hE hp) (hE hp') heq.symm)
  have hd : 0 < d := (norm_sub_pos_iff.mpr hne').trans_le (hmax p' hp')
  have hx (e : Edge) (he : e ∈ E) : |X e| ≤ d := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le (b.p e - b.p p)).trans (hmax e he)
  let s (i : R) := b.m (v p i)
  have hb (i : R) : |s i| ≤ a.K := b.bd _ (vertex (hE hp) i)
  have hsep (i j : R) (hij : i ≠ j) : 1 ≤ a.K * |s i - s j| :=
    b.sep _ (vertex (hE hp) i) _ (vertex (hE hp) j) hij
  -- The intercept for a frozen slope varies little on an incident vertex.
  have hv (i : R) (e : Edge) (he : e ∈ E) (f : Edge) (hf : f ∈ E) (h : v e i = v f i) :
      |Y e - s i * X e - (Y f - s i * X f)| ≤ 6*ε*d := by
    rw [sub_sub_sub_comm, ← mul_sub]
    apply chord_error (m := b.m (v e i)) hε.le
      ((abs_sub _ _).trans (add_le_add (hx e he) (hx f hf)))
    · dsimp only [Y,X]
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      exact (b.chord i e (hE he) f (hE hf) h).trans
        (mul_le_mul_of_nonneg_right hεb (abs_nonneg _))
    · exact (abs_sub_le _ (m i) _).trans (add_le_add (hm _ (hES he) i)
        ((abs_sub_comm _ _).le.trans (hm _ (hES hp) i)))
  -- Weight by the opposite slope gaps so the three ideal labels cancel.
  let r := (a.K+a.K)*(6*ε*d)
  have hrep (i j k : R) : ∃ A : ℕ → ℝ, A (idx p i) = 0 ∧
      ∀ e ∈ E, |A (idx e i) - (s j - s k)*(Y e - s i * X e)| ≤ r := by
    apply representatives hp i (fun e => (s j - s k)*(Y e - s i * X e))
    · simp [X,Y]
    intro e he f hf hef
    rw [← mul_sub, abs_mul]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (hb j) (hb k)))
      (hv i e he f hf hef) (abs_nonneg _) (add_nonneg hk hk)
  obtain ⟨A,ha,hA⟩ := hrep 0 1 2
  obtain ⟨B,hb',hB⟩ := hrep 1 2 0
  obtain ⟨C,hc,hC⟩ := hrep 2 1 0
  have h0 : paint A B C p = 0 := Prod.ext ha (Prod.ext hb' hc)
  have herr (e : Edge) (he : e ∈ E) : |error (paint A B C e)| ≤ 3*r :=
    defect (hA e he) (hB e he) (hC e he)
  have hl := hL hN hs p hp A B C h0 (3*r) (by unfold r; positivity) herr q hq
  simp only [paint,Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hl
  have hu := unweight hk (hsep 1 2 (by decide)) hl.1 (hA q hq)
  have hw := unweight hk (hsep 2 0 (by decide)) hl.2.1 (hB q hq)
  have hdq : d = max |X q| |Y q| := by
    simp only [d,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,X,Y]
  have hc' := hdq.le.trans (position a.hk (hsep 0 1 (by decide)) (hb 0) hu hw)
  unfold r at hc'
  linarith only [hc',mul_lt_mul_of_pos_right hsmall hd]

end Erdos104.H
