import Submission.Proof.Work.WCutFold14
import Submission.Proof.Work.WCutMatrix14
import Submission.Proof.Work.WittFrame5

/-!
# Folding all witness-space cuts of a bare polynomial matrix frame

An original-mask `WittFrame5.MatrixMask` is affordable given the strict-leaf bill,
the usual complete original rectangle bill, and a single affordable native *proper-endpoint*
class. No incidence estimate is assumed on any active witness stratum. The matrix, endpoint
readout and chosen witnesses are unchanged on native walls (the count of active coordinate
projections decreases even when their maximum dimension does not).
-/

noncomputable section
namespace Erdos1083.WittWitness14

open Finset RQE PolarForest32 PolarClaims5 FoldedForest WittFrame5
open WitnessCut14.Forest WitnessCut14.Forest.Matrix14 WitnessCut14.Gate
open scoped Classical

variable {a b : ℕ} {F : Family a b} {i : F.ι} {d h : ℕ} {ε : ℝ}

/-- A real sign-format of both the coefficient and wall degree budget. `C` and `w`
are parent data and pass unchanged to the filtered child; the degree of `C` need not
be the full new window format. -/
def Window (F : Family a b) (h : ℕ) : Mask F := fun d i E ↦
  ∃ (m : ℕ) (_hm : m ≤ d) (C : Frame F i m) (W : Set (Site a b)),
    HasFormat (RingHom.id ℝ) W d ∧ (RealRank.active W).card ≤ h ∧
    ∃ w : F.Pair i → Site a b, ∀ e ∈ E, w e ∈ W ∧ RedAt C e.1 (w e) ∧ BlueAt C e.2 (w e)

/-- The external incidence input concerns only actual full rectangles in the given
admissible flag family, independent of the matrix and the support. -/
abbrev Rectangle (F : Family a b) (ε C : ℝ) : Prop :=
  ∀ i (Xc : Finset (F.Left i)) (Yc : Finset (F.Right i)), Xc ⊆ F.X i → Yc ⊆ F.Y i →
    Xc ×ˢ Yc ⊆ F.flags i → ((Xc ×ˢ Yc).card:ℝ) ≤ C*price a b (F.R i) ε

private theorem fmt_mono {σ : Type*} {S : Set (σ → ℝ)} {d d' : ℕ}
    (hS : HasFormat (RingHom.id ℝ) S d) (hd : d ≤ d') : HasFormat (RingHom.id ℝ) S d' := by
  obtain ⟨T,hT⟩ := hS
  exact ⟨T,hT.card_le.trans hd,fun p hp ↦ (hT.degree_le p hp).trans hd,hT.controls⟩

/-- Add one new equation to an existing bounded sign dictionary. -/
private theorem fmt_inter {σ : Type*} {S : Set (σ → ℝ)} {d : ℕ}
    (hS : HasFormat (RingHom.id ℝ) S d) (P : MvPolynomial σ ℝ) :
    HasFormat (RingHom.id ℝ) (S ∩ {w | MvPolynomial.eval w P = 0}) (max (d+1) P.totalDegree) := by
  obtain ⟨T,hT⟩ := hS
  refine ⟨insert P T, (card_insert_le ..).trans ((Nat.succ_le_succ hT.card_le).trans (le_max_left ..)), ?_, ?_⟩
  · intro q hq; rcases mem_insert.mp hq with rfl|hq
    · exact le_max_right ..
    · exact (hT.degree_le q hq).trans ((Nat.le_succ d).trans (le_max_left ..))
  · intro x y hm
    refine and_congr (hT.controls x y (fun p hp ↦ hm p (mem_insert_of_mem hp))) ?_
    have h := hm P (mem_insert_self ..)
    change SignType.sign (MvPolynomial.eval x P) = SignType.sign (MvPolynomial.eval y P) at h
    change MvPolynomial.eval x P = 0 ↔ MvPolynomial.eval y P = 0
    exact ⟨fun hx ↦ sign_eq_zero_iff.mp (h.symm.trans (hx ▸ sign_zero)),
      fun hy ↦ sign_eq_zero_iff.mp (h.trans (hy ▸ sign_zero))⟩

/-- Joint matrix-wall QE for *all* real supports of bounded format, by the universal
integer coding family, not by choosing a separate degree for each real wall. -/
private theorem uniform_windows (a b d : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ t : ℕ, ∀ M : PMat a b, (∀ i j, (M i j).totalDegree ≤ d) →
      (∀ w, LinearIndependent ℝ (fun j i ↦ MvPolynomial.eval w (M i j))) →
      ∀ W : Set (Site a b), HasFormat (RingHom.id ℝ) W d →
        ∃ L, Screen a b M W (RealRank.dim W) L t := by
  let σ := Fin ((a+b+1)-2)
  obtain ⟨t,screen⟩ := uniform_screen (κ := Fin (a+b+1)) (α := Fin a) (Int.castRingHom ℝ) d
    (semialgebraic_universal σ d) (by simp : Fintype.card (Fin (a+b+1)) = a+b+1)
    (Fintype.card_fin _) ha hb
  refine ⟨t,fun M hM hi W hW ↦ ?_⟩
  obtain ⟨u,hu⟩ := (hasFormat_iff_exists_code (RingHom.id ℝ) W d).mp hW
  have he : fiberSet (universal σ d) u = W := hu
  have hw : RealRank.dim W ≤ height a b := by
    apply (dim_le_width W).trans
    simp only [Fintype.card_fin, height]; omega
  have hsc := screen M hM u (fun w _ ↦ hi w) (RealRank.dim W) (he ▸ le_rfl) hw
  exact ⟨_,he ▸ hsc⟩

/-- Complete original-side rectangle law holds on the row/col populations at one
chosen witness even if other witnesses have collided or still remain active. -/
private theorem fixed_bill {E : Finset (F.Pair i)} {m : ℕ} (C : Frame F i m)
    (he : E ⊆ F.flags i) (w : F.Pair i → Site a b)
    (hw : ∀ e∈E, RedAt C e.1 (w e) ∧ BlueAt C e.2 (w e))
    {c : ℝ} (rect : Rectangle F ε c) (u : Site a b) :
    ((E.filter fun e ↦ w e=u).card:ℝ) ≤ c*price a b (F.R i) ε := by
  let X := (F.X i).filter fun x ↦ RedAt C x u
  let Y := (F.Y i).filter fun y ↦ BlueAt C y u
  have hcross : X ×ˢ Y ⊆ F.flags i := by
    intro e h; obtain ⟨hx,hy⟩ := mem_product.mp h
    exact C.sound (mem_filter.mp hx).1 (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have sub : (E.filter fun e ↦ w e=u) ⊆ X ×ˢ Y := by
    intro e hz; obtain ⟨hE,hu⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp (F.flags_sub i (he hE))
    obtain ⟨hr,hb⟩ := hw e hE
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hx,hu ▸ hr⟩, mem_filter.mpr ⟨hy,hu ▸ hb⟩⟩
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (rect i X Y (filter_subset ..) (filter_subset ..) hcross)

private def scene {m : ℕ} (C : Frame F i m) (W : Set (Site a b)) (E : Finset (F.Pair i))
    (he : E ⊆ F.flags i) (w : F.Pair i → Site a b)
    (hit : ∀ e∈E, w e∈W ∧ RedAt C e.1 (w e) ∧ BlueAt C e.2 (w e)) : Scene F i (Fin ((a+b+1)-2)) where
  E := E
  eligible := he
  W := W
  w := w
  Sx x := fiberSet (MatrixQE5.redTest C.M W) (C.x x)
  Sy y := fiberSet (MatrixQE5.blueTest C.M W) (C.y y)
  valid e hz := by
    obtain ⟨hw,hx,hy⟩ := hit e hz
    exact ⟨hw,(MatrixQE5.mem_redTest_fiber ..).mpr ⟨hw,hx⟩,(MatrixQE5.mem_blueTest_fiber ..).mpr ⟨hw,hy⟩⟩

/-- One uniform `Captures` for each allowed active count. All geometric outputs are
constructed on the original C,w,W,E. The outer recurrence coefficient does not enter
any choice of an endpoint locus, dyadic refinement, or format. -/
theorem captures (ha : 1 ≤ a) (hb : 1 ≤ b) (hε : 0 < ε) {c : ℝ} (hc : 0 ≤ c)
    (rect : Rectangle F ε c) (h : ℕ) :
    Captures F ε (Window F h) (Prior (Window F) (NativeHigh F) h) := by
  intro d τ hτ
  obtain ⟨t,prep⟩ := uniform_windows a b d ha hb
  obtain ⟨B,run⟩ := menu a b t ha hb hε (mul_pos (by norm_num : 0<(3/4:ℝ)) hτ)
  let n := (a+b+1)-2
  let d' := max t (max (d+1) B.degree)
  let Z := (t^n:ℕ)
  let q : Limits := ⟨B.ratio,B.fan,3,d',B.Rmin,3/4,by norm_num,(Z:ℝ)*c, by positivity⟩
  refine ⟨q,?_⟩
  intro i hi E he win
  obtain ⟨m,hm,C,W,hW,hactive,w,hit⟩ := win
  let A := scene C W E he w hit
  let z := RealRank.dim W
  obtain ⟨L,S⟩ := prep C.M (fun i j ↦ (C.degree i j).trans hm) C.independent W hW
  have hw0 : (0:ℝ) ≤ price a b (F.R i) ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h₁ : t ≤ q.nextFmt := le_max_left ..
  have h₂ : d+1 ≤ q.nextFmt := (le_max_left ..).trans (le_max_right ..)
  have h₃ : B.degree ≤ q.nextFmt := (le_max_right ..).trans (le_max_right ..)
  by_cases hz : z=0
  · obtain ⟨K,hr⟩ := S.wall
    have grid := WitnessCut14.Terminal.cover_of_relations
      (WitnessCut14.Terminal.relations_of_rank_zero (K := K) hz hr)
    have total : (E.card:ℝ) ≤ (Z:ℝ)*(c*price a b (F.R i) ε) :=
      A.finite_bill (mul_nonneg hc hw0) (by
        change ∃ T : Finset (Site a b), W ⊆ ↑T ∧ T.card ≤ t^(a+b+1-2)
        simpa only [Fintype.card_fin] using grid) (fun v _ ↦ fixed_bill C he w (fun e he' ↦ (hit e he').2) rect v)
    apply Nonempty.intro (debitCapture q hτ.le ?_)
    change (3/4:ℝ)*E.card ≤ Z*c*price a b (F.R i) ε
    linarith only [total,Nat.cast_nonneg (α:=ℝ) E.card]
  let xh := fun x ↦ C.x x ∈ redHigh a b C.M W z
  let yh := fun y ↦ C.y y ∈ blueHigh a b C.M W z
  let ex := E.filter fun e ↦ xh e.1
  let ey := E.filter fun e ↦ yh e.2
  let low := A.low xh yh
  have hlo : low ⊆ E := filter_subset ..
  obtain ⟨J,hJ,hcard⟩ := WitnessCut14.Gate.exists_max_active (Nat.pos_of_ne_zero hz)
  change J.card = z at hcard
  have hS : z ≤ height a b := (dim_le_width W).trans (by simp only [Fintype.card_fin,height]; omega)
  have menu' := run z (Nat.pos_of_ne_zero hz) hS
  have laws := A.low_wallDeps xh yh J
    (jx := redOrder a b z) (jy := blueOrder a b z) (Dx := t) (Dy := t)
  obtain ⟨lx,ly⟩ := laws (by
      intro u hu hl; obtain ⟨e,hE,rfl⟩ := mem_image.mp hu
      exact S.red_low _ (C.x_norm _ (mem_product.mp (F.flags_sub _ (he hE))).1) hl)
    (by
      intro v hv hl; obtain ⟨e,hE,rfl⟩ := mem_image.mp hv
      exact S.blue_low _ (C.y_norm _ (mem_product.mp (F.flags_sub _ (he hE))).2) hl)
  let loc := π J ∘ w
  have menuJ : Available a b J.card (redOrder a b z) (blueOrder a b z) t t ε ((3/4:ℝ)*τ) B :=
    hcard ▸ menu'
  obtain ⟨P⟩ := menuJ F i hi low loc (hlo.trans he) lx ly
  let g := ambient J P.g
  let V := W ∩ {v | MvPolynomial.eval v g = 0}
  have hV : (RealRank.active V).card < (RealRank.active W).card := by
    simpa only [WitnessCut14.Gate.child_eq_ambient] using WitnessCut14.Gate.progress hJ P.nz
  have hfmt : HasFormat (RingHom.id ℝ) V q.nextFmt :=
    fmt_mono (fmt_inter hW g) (max_le h₂ (((WitnessCut14.Gate.ambient_degree_le ..).trans P.deg).trans h₃))
  have gw : Window F (RealRank.active V).card q.nextFmt i (zeroMask low loc P.g) := by
    refine ⟨m,hm.trans ((Nat.le_succ d).trans h₂),C,V,hfmt,le_rfl,w,?_⟩
    intro e hh; obtain ⟨hl,hp⟩ := mem_filter.mp hh
    obtain ⟨hw,hx,hy⟩ := hit e (hlo hl)
    exact ⟨⟨hw, (WitnessCut14.Gate.eval_ambient ..).trans hp⟩,hx,hy⟩
  have Xout : NativeHigh F q.nextFmt i ex :=
    ⟨C.toNames, _, fmt_mono S.red_format.dictionary h₁, Or.inl ⟨S.red_dim, fun _ he' ↦ (mem_filter.mp he').2⟩⟩
  have Yout : NativeHigh F q.nextFmt i ey :=
    ⟨C.toNames, _, fmt_mono S.blue_format.dictionary h₁, Or.inr ⟨S.blue_dim, fun _ he' ↦ (mem_filter.mp he').2⟩⟩
  apply Nonempty.intro (P.capture3 q le_rfl le_rfl le_rfl ex ey ((filter_subset ..).trans he) ((filter_subset ..).trans he)
    (hlo.trans he) (Prior.high Xout) (Prior.high Yout) (Prior.native (hV.trans_le hactive) gw) ?_ le_rfl)
  apply retain_of_three (q := q) (hq := le_rfl)
  intro e hE
  by_cases hx : xh e.1
  · exact Or.inl (mem_filter.mpr ⟨hE,hx⟩)
  by_cases hy : yh e.2
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨hE,hy⟩))
  exact Or.inr (Or.inr (mem_filter.mpr ⟨hE,hx,hy⟩))

/-- A single native-high endpoint affordability input handles every matrix path,
with no appeal to the desired full-family bound or to a rich or cap-good strict child. -/
theorem affordable (ha : 1 ≤ a) (hb : 1 ≤ b) (hε : 0 < ε) (bill : DirtyBill F ε)
    {C : ℝ} (hC : 0 ≤ C) (rect : Rectangle F ε C) (high : Affordable F ε (NativeHigh F)) :
    Affordable F ε (MatrixMask F) := by
  let n := a+b+1-2
  have win := affordable_of_ranked high bill (captures ha hb hε hC rect)
  apply (win (2^n)).of_subsets
  intro d
  refine ⟨d,?_⟩
  rintro i E he ⟨C,w,hw⟩
  refine ⟨E,Subset.rfl,he,d,le_rfl,C,Set.univ,?_,(RealRank.depth_bound _).trans_eq (by simp [n]),
    w,fun e he' ↦ ⟨Set.mem_univ _,hw e he'⟩⟩
  exact ⟨∅,by simp, by simp, fun _ _ _ ↦ Iff.rfl⟩

end Erdos1083.WittWitness14
