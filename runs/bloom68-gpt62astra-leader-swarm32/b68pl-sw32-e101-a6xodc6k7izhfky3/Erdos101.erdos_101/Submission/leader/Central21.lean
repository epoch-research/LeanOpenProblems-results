import Submission.FreqPatch21
import Submission.ExhaustBase21

/-! Exhaustive-window input: for each fixed retained label, obtain linearly
many events at which ALL four rows lie in both frequency catalogs. They need
not be monotone in the radius. Restricting to a row-saturated component of
marks does not spoil the estimate. -/
namespace Erdos101.Seed.Ordinal.Web
open Filter
open scoped Classical Topology
noncomputable section
variable {L E : Type*} (W : Web L E) (P : W.Params)

/-- At a good mark in the interior, no line is lost (rather than just two
inward partners in an annulus). -/
lemma all_inside {R : ℝ} {e : E} (hr : 0 ≤ R) (hlarge : 2 ≤ P.σ*R)
    (he : ‖W.pos e‖ ≤ (1-P.η)*R) (hg : W.Good P.ε R e) : W.rows e ⊆ W.catalog P.σ R := by
  intro a ha; apply (W.mem_catalog (show 0 < P.σ*R by linarith)).mpr
  exact W.rich_of_clock hr P.σle P.room hlarge ha hg (P.max_speed _) (t:=0)
    (by simp; linarith) (by simpa using he)

private lemma dilate {a : ℝ} (ha : 0 < a) : Tendsto (fun R : ℝ => a*R) atTop atTop := by
  apply tendsto_atTop.mpr; intro b; filter_upwards [eventually_ge_atTop (b/a)] with R hr; linarith [(div_le_iff₀ ha).mp hr]

def marked (R : ℝ) (l : L) : Finset E :=
  (W.nodes R l).filter (fun e => W.Good P.ε (2*R) e ∧ W.Good P.ε (4*R) e)

lemma many_marked (T : W.Tails P.ε) (l : L) : ∀ᶠ R : ℝ in atTop,
    P.σ*R/4 ≤ ((W.marked P R l).card:ℝ) := by
  let d := P.σ/32
  have hd : 0 < d := by dsimp [d]; positivity [P.σpos]
  have hl := W.local_bad P T l hd
  filter_upwards [W.eventually_catalog P T l, (dilate (by norm_num : (0:ℝ)<2)).eventually hl,
    (dilate (by norm_num : (0:ℝ)<4)).eventually hl,eventually_gt_atTop (0:ℝ)] with R hl h₂ h₄ hR
  let S := W.nodes R l
  let A := W.marked P R l
  have hs := (W.mem_catalog (mul_pos P.σpos hR)).mp hl
  have sub : S ⊆ A ∪ (W.spoiled P (2*R) l ∪ W.spoiled P (4*R) l) := by
    intro e he; obtain ⟨hp,hrow⟩ := W.mem_nodes.mp he
    have aux (a : ℝ) (ha : 1 ≤ a) (hg : ¬W.Good P.ε (a*R) e) : e ∈ W.spoiled P (a*R) l := by
      apply (W.mem_spoiled P).mpr ⟨(W.mem_bad P).mpr ⟨?_,hg⟩,hrow⟩
      calc ‖W.pos e‖ ≤ R := hp
        _ ≤ a*R := by simpa using mul_le_mul_of_nonneg_right ha hR.le
        _ ≤ (1+P.η)*(a*R) := by nlinarith only [mul_nonneg P.ηpos.le (mul_nonneg (by linarith : 0 ≤ a) hR.le)]
    by_cases h : W.Good P.ε (2*R) e
    · by_cases k : W.Good P.ε (4*R) e
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,h,k⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (aux 4 (by norm_num) k))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (aux 2 (by norm_num) h))
  have count : (S.card:ℝ) ≤ A.card+(((W.spoiled P (2*R) l).card:ℝ)+(W.spoiled P (4*R) l).card) := by
    exact_mod_cast (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_union_le ..) _))
  change (P.σ*R/2) ≤ (S.card:ℝ) at hs
  dsimp only [d] at h₂ h₄
  change P.σ*R/4 ≤ (A.card:ℝ)
  nlinarith only [count,hs,h₂,h₄,mul_nonneg P.σpos.le hR.le]

def Supported (Q : Set E) (l : L) : Prop := ∃ e ∈ Q, l ∈ W.rows e

def Saturated (Q : Set E) : Prop := ∀ {l e f}, e ∈ Q → l ∈ W.rows e → l ∈ W.rows f → f ∈ Q

/-- The unfiltered count table and the actual finite input family are in
B_(2R); the latter uses the common outer O(R)-label catalog in B_(4R). -/
def raw (Q : Set E) (R : ℝ) := (W.inside (2*R)).filter (·∈Q)

def outer (R : ℝ) := W.catalog P.σ (4*R)

def host (Q : Set E) (R : ℝ) := (W.raw Q R).filter (fun e => W.rows e ⊆ W.outer P R)

def freqIn (F : Finset E) (l : L) : ℕ := (F.filter (fun e => l ∈ W.rows e)).card

def central (Q : Set E) (R : ℝ) (l : L) : Finset E := (W.host P Q R).filter (fun e =>
  l ∈ W.rows e ∧ ∀ a ∈ W.rows e, P.σ*R ≤ (W.freqIn (W.raw Q R) a:ℝ))

lemma freq_eq (Q : Set E) (hq : W.Saturated Q) {l : L} (hl : W.Supported Q l) (R : ℝ) :
    W.freqIn (W.raw Q R) l = (W.nodes (2*R) l).card := by
  obtain ⟨e,he,hr⟩ := hl
  apply congrArg Finset.card; ext f
  simp only [raw, nodes, Finset.mem_filter, and_assoc]
  exact and_congr_right (fun _ => ⟨And.right,fun h => ⟨hq he hr h,h⟩⟩)

/-- Every fixed retained label in the selected component eventually carries
linearly many true host marks, and every partner of each such mark has high
frequency in the RAW selected-component disk of radius 2R. -/
theorem many_central (T : W.Tails P.ε) (Q : Set E) (hq : W.Saturated Q) {l : L} (hl : W.Supported Q l) :
    ∀ᶠ R : ℝ in atTop, P.σ*R/4 ≤ ((W.central P Q R l).card:ℝ) := by
  filter_upwards [W.many_marked P T l,eventually_ge_atTop (2/P.σ)] with R hm hR
  have hs := P.σpos; have hR' := (div_le_iff₀ hs).mp hR
  have hpR : 0 < R := (div_pos (by norm_num) hs).trans_le hR
  apply le_trans hm (Nat.cast_le.mpr (Finset.card_le_card ?_)); intro e he
  obtain ⟨hr,h2,h4⟩ := Finset.mem_filter.mp he; obtain ⟨hpos,hin⟩ := W.mem_nodes.mp hr
  obtain ⟨f,hf,hf'⟩ := hl; have hq' := hq hf hf' hin
  have pos := mul_le_mul_of_nonneg_right P.ηle hpR.le
  have inner := W.all_inside P (by positivity : 0 ≤ 2*R) (by linarith : 2 ≤ P.σ*(2*R))
    (by nlinarith only [hpos,pos,hpR] : ‖W.pos e‖ ≤ (1-P.η)*(2*R)) h2
  have out := W.all_inside P (by positivity : 0 ≤ 4*R) (by linarith : 2 ≤ P.σ*(4*R))
    (by nlinarith only [hpos,pos,hpR] : ‖W.pos e‖ ≤ (1-P.η)*(4*R)) h4
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(W.mem_inside ..).mpr (by linarith),hq'⟩,out⟩,hin,?_⟩
  intro a ha; rw [W.freq_eq Q hq ⟨e,hq',ha⟩]
  have h := (W.mem_catalog (show 0 < P.σ*(2*R) by positivity)).mp (inner ha); linarith

/-- Site and IDs for a selected component. Unlike a mere mask on all original
labels, EVERY member of the new label type occurs on the piece. -/
def pieceRows (Q : Set E) (e : E) := (W.rows e).subtype (W.Supported Q)

def pieceOuter (Q : Set E) (R : ℝ) := (W.outer P R).subtype (W.Supported Q)

lemma piece_cover {Q : Set E} {R : ℝ} (e : E) (hh : W.rows e ⊆ W.outer P R) :
    W.pieceRows Q e ⊆ W.pieceOuter P Q R := fun _ h => Finset.mem_subtype.mpr (hh (Finset.mem_subtype.mp h))

lemma small_loss (T : W.Tails P.ε) (Q : Set E) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, (((W.raw Q R) \ ((W.raw Q R).filter (fun e => W.pieceRows Q e ⊆ W.pieceOuter P Q R))).card:ℝ) ≤ δ*R^2 := by
  have H := (dilate (by norm_num : (0:ℝ)<4)).eventually (W.global_bad P T (δ:=δ/16) (by positivity))
  filter_upwards [H,eventually_ge_atTop (2/P.σ)] with R hG hR
  have hp := P.σpos; have hR' := (div_le_iff₀ hp).mp hR
  have hr : 0 < R := (div_pos (by norm_num) hp).trans_le hR
  have hg : 0 < 4*R := by positivity
  have sub : (W.raw Q R) \ ((W.raw Q R).filter (fun e => W.pieceRows Q e ⊆ W.pieceOuter P Q R)) ⊆ W.bad P (4*R) := by
    intro e he; obtain ⟨he,hm⟩ := Finset.mem_sdiff.mp he
    have hpos := (W.mem_inside ..).mp (Finset.mem_filter.mp he).1
    apply (W.mem_bad P).mpr ⟨?_,?_⟩
    · nlinarith only [hpos,mul_nonneg P.ηpos.le hg.le,hr]
    · intro hg'; apply hm
      refine Finset.mem_filter.mpr ⟨he,W.piece_cover P _ ?_⟩
      apply W.all_inside P hg.le (by linarith) _ hg'
      nlinarith only [hpos,mul_le_mul_of_nonneg_right P.ηle hr.le,hr]
  exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (hG.trans_eq (by ring))

lemma small_outer {D : ℝ} (hD : ∀ᶠ R : ℝ in atTop, ((W.inside R).card:ℝ) ≤ D*R^2) (Q : Set E) :
    ∀ᶠ R : ℝ in atTop, ((W.pieceOuter P Q R).card:ℝ) ≤ (32*D/P.σ)*R := by
  have H := (dilate (by norm_num : (0:ℝ)<4)).eventually (W.eventually_linear P hD)
  filter_upwards [H] with R h
  have hi : ((W.pieceOuter P Q R).card:ℝ) ≤ (W.catalog P.σ (4*R)).card := by
    exact_mod_cast (show (W.pieceOuter P Q R).card ≤ (W.outer P R).card by rw [pieceOuter,Finset.card_subtype]; apply Finset.card_filter_le)
  exact hi.trans (h.trans_eq (by ring))

set_option maxHeartbeats 1000000 in
/-- Literal `Exhaust12.scale` input on any row-saturated set Q, with degree
in the WHOLE raw disk of the selected piece. Once f466 is imported the
result yields one bounded-linear-size min-degree exhaustion containing every
fixed piece label eventually. -/
theorem scale_inputs (T : W.Tails P.ε) {D : ℝ} (hDpos : 0 < D)
    (hD : ∀ᶠ R : ℝ in atTop, ((W.inside R).card:ℝ) ≤ D*R^2) (pair : PairLinear (fun l e => l∈W.rows e))
    (Q : Set E) (hq : W.Saturated Q) :
    ScaleInputs (W.pieceRows Q) (W.raw Q) (W.pieceOuter P Q) P.σ (P.σ/4) (32*D/P.σ) 4 := by
  have hσ := P.σpos
  refine ⟨hσ,by positivity,by positivity,W.small_outer P hD Q,?_,?_,?_,?_⟩
  · intro δ hd; filter_upwards [W.small_loss P T Q hd] with R h
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) h
    intro e he; simpa only [Finset.mem_sdiff,Finset.mem_filter] using he
  · intro e; rw [pieceRows,Finset.card_subtype,←W.card_rows e]; apply Finset.card_filter_le
  · intro e f l p h hl hp ha hb
    apply pair (fun (he : p.val = l.val) => h (Subtype.ext he)) (Finset.mem_subtype.mp hp) (Finset.mem_subtype.mp hl) (Finset.mem_subtype.mp hb) (Finset.mem_subtype.mp ha)
  · intro l
    have supp := W.many_central P T Q hq l.property
    have hf := (dilate (by norm_num : (0:ℝ)<4)).eventually (W.eventually_catalog P T l.val)
    filter_upwards [supp,hf] with R hR hF
    refine ⟨Finset.mem_subtype.mpr hF, W.central P Q R l.val, ?_, by linarith only [hR], ?_,?_⟩
    · intro e he; exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    · intro e he; exact Finset.mem_subtype.mpr (Finset.mem_filter.mp he).2.1
    · intro e he p hp
      have h := (Finset.mem_filter.mp he).2.2 p.val (Finset.mem_subtype.mp hp)
      refine h.trans (Nat.cast_le.mpr (Finset.card_le_card ?_)); intro u hu
      change u ∈ (W.raw Q R).filter (fun v => p.val ∈ W.rows v) at hu; simp only [Finset.mem_filter] at hu ⊢; exact ⟨hu.1,Finset.mem_subtype.mpr hu.2⟩

end
end Erdos101.Seed.Ordinal.Web
