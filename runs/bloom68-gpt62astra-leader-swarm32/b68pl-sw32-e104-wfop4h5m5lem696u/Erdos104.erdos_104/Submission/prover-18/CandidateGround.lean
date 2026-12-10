import Submission.StaticCandidate
import Submission.StaticSeedInput
import Submission.StaticRowQuota

/-! The finite three-case catalog yields a recurrent ground-field translated
quartic configuration on a subset of the ORIGINAL, not the selected-subtype,
row marks. All incidences, room thresholds, and roster sizes come from the
actual static row. -/
noncomputable section
namespace Erdos104.CandidateGround
open Filter SplitGerms StaticFront StaticSeedInput RawCubeBranch PairedSupport
open scoped Erdos104.StaticFront Erdos104.SplitGerms

/-- The input to the terminal on the genuine retained sample arrays. -/
abbrev Catalog {P : Sequence} (S : Sample P) := StaticCatalog.Candidate (Scale P)
    (fun m => (S.A m).1) (fun n => MarkRows.slot (S.sel.H n) (P.row n).b)
    (fun n => MarkRows.slot (S.sel.H n) (P.row n).c) (fun i => (S.B i).1)
    (fun i => (S.C i).1) (fun m => (S.Q m).1) kPlane.sigma LPlane.sigma

/-- Three unshifted sites, the static one explicitly diagonal, on original IDs. -/
abbrev z (R : Row) : Fin 3 → R.E → LC := roles (fun e => (R.split.fixed (R.a e)).choose)
  R.b R.c (fun i => R.split.z ⟨0,i⟩) (fun j => R.split.z ⟨1,j⟩)

private def perm : Fin 3 → Fin 3 := ![2,0,1]

private theorem z_true (R : Row) (r : Fin 3) (e : R.E) :
    z R r e = R.split.z ⟨perm r, R.flag e (perm r)⟩ := by
  fin_cases r
  · exact (R.split.fixed (R.a e)).choose_spec.1.symm
  · rfl
  · rfl

private theorem actual (R : Row) (H : Finset R.E) (T : Finset ↥H) {J : ℕ}
    (hT : R.width^2 ≤ J*T.card) :
    Actual T (fun r e => z R r e.val) (fun e => R.split.Z e.val) LPlane.sigma R.width J := by
  classical
  refine ⟨?_,hT,((R.split.inj_Z.comp Subtype.val_injective).injOn),?_,?_⟩
  · intro r
    let f (s : R.Sites (perm r)) := R.split.z ⟨perm r,s⟩
    apply (Finset.card_le_card (t:=Finset.univ.image f) ?_).trans
      (Finset.card_image_le.trans (by simpa using R.sites_le (perm r)))
    intro t ht
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ (R.flag e.val (perm r)), (z_true R r e.val).symm⟩
  · intro e he i j hij
    change z R i e.val = z R j e.val at hij
    rw [z_true, z_true] at hij
    exact (by decide : Function.Injective perm) (congrArg Sigma.fst (R.split.inj_z hij))
  · intro e he r
    rw [z_true]
    change (_ - _) * LPlane.conj (_ - _) = 1
    rw [map_sub, R.split.conjSite, R.split.conjCenter]
    linear_combination R.split.hit e.val (perm r)

private theorem push_pair {I J : Type*} (i : I ↪ J) (W : Finset I) (d : Fin 4 → LC)
    {a b : J → LC} (h : PairOn W LPlane.sigma d (a ∘ i) (b ∘ i)) :
    PairOn (W.map i) LPlane.sigma d a b := by
  intro j hj
  obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hj
  exact h e he

private theorem push_support {I J : Type*} (i : I ↪ J) (W : Finset I) {a b c : J → LC}
    (h : Supported W LPlane.sigma (a ∘ i) (b ∘ i) (c ∘ i)) :
    Supported (W.map i) LPlane.sigma a b c := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd, h.imp (push_pair i W d) (Or.imp (push_pair i W d) (push_pair i W d))⟩

/-- Authentic positive return. The table degree budget is uniform in `n`, but
its coefficients and the midpoint may vary with the row. -/
theorem frequent (cap : ∀ m, ∃ N, PairFrame.Law.{0,0} m N) (P : Sequence) (S : Sample P)
    (h : Catalog S) : ∃ D J : ℕ, ∃ᶠ n : ℕ in atTop, ∃ W : Finset (P.row n).E,
      (P.row n).width^2 ≤ J*W.card ∧ ∃ s : LC,
        Ground (k:=kC) W LPlane.sigma s (z (P.row n) 0) (z (P.row n) 1) (z (P.row n) 2) D ∧
          Lifted W (z (P.row n)) (P.row n).split.Z LPlane.sigma s := by
  classical
  obtain ⟨D,hD,J,hJ,hh⟩ := h
  obtain ⟨N,ban⟩ := Row.no_support_static cap (512*J^4)
  refine ⟨D,512*J^4, ?_⟩
  apply (hh.and_eventually (tendsto_atTop.mp P.atTop_width (max N (1024*J^4*D^2+1)))).mono
  rintro n ⟨⟨T,mass,tests⟩,room⟩
  let R := P.row n
  let H := S.sel.H n
  let i : H ↪ R.E := Function.Embedding.subtype _
  let A := fun e : H => (S.A ⟨n,e⟩).1
  let b := MarkRows.slot H R.b
  let c := MarkRows.slot H R.c
  let x := fun t : MarkRows.Active H R.b => (S.B ⟨n,t⟩).1
  let y := fun t : MarkRows.Active H R.c => (S.C ⟨n,t⟩).1
  let q := fun e : H => (S.Q ⟨n,e⟩).1
  let p := roles A b c x y
  have p_eq (r : Fin 3) (e : H) : p r e = z R r e.val := by fin_cases r <;> rfl
  have act : Actual T p q LPlane.sigma R.width J := by
    rw [show p = fun r e => z R r e.val from funext fun r => funext (p_eq r)]
    exact actual R H T mass
  have hx : Function.Injective x := (RowData.inj_z R 0).comp Subtype.val_injective
  have hy : Function.Injective y := (RowData.inj_z R 1).comp Subtype.val_injective
  obtain ⟨W,hW,mW,hcases⟩ := alternatives T A b c x y q kPlane.sigma kPlane.involutive
    LPlane.sigma LPlane.involutive (fun _ => rfl) act tests hx.injOn hy.injOn hJ hD (by dsimp [R]; omega)
  have den : R.width^2 ≤ 512*J^4*(W.map i).card := by simpa only [Finset.card_map] using mW
  refine ⟨W.map i,den,?_⟩
  rcases hcases with hs|⟨s,hG,hL⟩
  · exact False.elim (ban R (by dsimp [R]; omega) (W.map i) den (push_support i W hs))
  · obtain ⟨h0,he,U,hU,hr⟩ := hG
    refine ⟨s,⟨h0,he,U,hU,?_⟩,?_⟩
    · intro j hj
      obtain ⟨e,hE,rfl⟩ := Finset.mem_map.mp hj
      exact hr e hE
    · intro j hj
      obtain ⟨e,hE,rfl⟩ := Finset.mem_map.mp hj
      have hL' : Lifted W p q LPlane.sigma s := hL
      rw [show p = fun r e => z R r (i e) from funext fun r => funext (p_eq r)] at hL'
      exact hL' e hE

end Erdos104.CandidateGround
