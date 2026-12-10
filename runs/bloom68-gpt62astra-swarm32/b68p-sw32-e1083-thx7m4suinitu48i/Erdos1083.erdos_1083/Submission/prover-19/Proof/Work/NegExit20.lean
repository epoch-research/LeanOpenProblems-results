import Submission.Proof.Work.NegRootExit13
import Submission.Proof.Work.ZoneScene22

/-! .                                                                         -/

noncomputable section
namespace Erdos1083.NegExit20
open PolarClaims5 PolarForest32 NegMixed20 WittChart20 RealRank MvPolynomial MixedRank22
open NegInstance3 (Safe SceneMask Fmt)
open QuadraticMap

variable {A B : ℕ}

private theorem fmt_zero {n d D : ℕ} (p : WittChart20.Poly n) (hp : p.totalDegree ≤ d)
    (hd : d ≤ D) (hD : 1 ≤ D) : Fmt {w | eval w p = 0} D := by
  have h := NegInstance3.fmt_inter_eq (ZoneScene22.fmt_all (σ:=Fin n) 0) p hp
  exact NegInstance3.fmt_mono (by simpa using h) (by omega)

private theorem dim_zero {n : ℕ} (p : WittChart20.Poly n) (hp : p ≠ 0) :
    dim {w | eval w p = 0} ≤ n-1 := by
  have h := ThinImage22.dim_poly_image hp (fun i : Fin n => (X i : WittChart20.Poly n))
  simpa only [eval_X, Set.image_id', Fintype.card_fin] using h

/-- .                                                                                 
                                                                                -/
theorem red_safe (ha : 2 ≤ A) (hab : A ≤ B) (D : ℕ) (hD : 1 ≤ D) (i : Input A B)
    (Z : Data i) (l : Dual i.A.V) (hl : l ≠ 0) (E : Finset ((Fam A B).Pair i))
    (hE : E ⊆ (Fam A B).flags i) (hz : ∀ e ∈ E, l (Z.x e.1) = 0) :
    Safe (Fam A B) ((A+B-1)+1) (A+B-1) D i E := by
  let M := ZoneScene22.nativeTerm i ha hab Z.x Z.y Z.grade Z.frame
  let p := gradePull Z.frame l
  have dp := gradePull_degree Z.frame l
  have pn := gradePull_ne_zero Z.frame (Data.symm (i:=i)) hl
  have dx := dim_zero p pn
  refine ⟨M, {r | eval r p = 0}, Set.univ, fmt_zero p dp hD hD, ZoneScene22.fmt_all _,
    dx.trans (by omega), ZoneScene22.slots_dim _ _, Or.inl (dx.trans (by omega)), ?_⟩
  intro e he
  refine ⟨?_, Set.mem_univ _⟩
  change eval (Z.frame.gradeRead (Data.symm (i:=i)) (Z.x e.1)) (gradePull Z.frame l) = 0
  rw [gradePull_eval, Z.frame.gradeLift_gradeRead _ (Z.grade.red_grade ⟨e.1, (mem_flags.mp (hE he)).1⟩)]
  exact hz e he

/-- .                                                                            -/
theorem blue_safe (ha : 2 ≤ A) (hab : A ≤ B) {D : ℕ} (hD : 1 ≤ D) (i : Input A B)
    (Z : Data i) (p : WittChart20.Poly (A+B-1)) (hp : p ≠ 0) (dp : p.totalDegree ≤ D)
    (E : Finset ((Fam A B).Pair i)) (hz : ∀ e ∈ E, eval (Z.loc e.2) p = 0) :
    Safe (Fam A B) ((A+B-1)+1) (A+B-1) D i E := by
  let M := ZoneScene22.nativeTerm i ha hab Z.x Z.y Z.grade Z.frame
  have dy := dim_zero p hp
  exact ⟨M, Set.univ, {w | eval w p = 0}, ZoneScene22.fmt_all _, fmt_zero p dp le_rfl hD,
    (ZoneScene22.slots_dim _ _).trans (by omega), dy.trans (by omega), Or.inr (dy.trans (by omega)),
    fun e he => ⟨Set.mem_univ _, hz e he⟩⟩

/-- .                                                                                     
                                                            -/
theorem route (ha : 2 ≤ A) (hab : A ≤ B) : ∀ d : ℕ, ∃ D : ℕ, ∀ (i : Input A B)
    (E : Finset ((Fam A B).Pair i)), E ⊆ (Fam A B).flags i → NegRootExit13.Exit ha hab d i E →
    (Safe (Fam A B) ((A+B-1)+1) (A+B-1) D i E ∨
      SceneMask (Fam A B) ha hab ((A+B-1)+1) (A+B-1) (2^(A+B-1)) D i E) := by
  intro d
  refine ⟨max 1 d, ?_⟩
  intro i E hE h
  cases h with
  | red Z z zeros =>
    apply Or.inl <| red_safe ha hab _ (le_max_left ..) i Z _ ?_ E hE zeros
    intro hzero
    have he := DFunLike.congr_fun hzero Z.G.e
    change associated i.A.Q (Z.frame.gradeLift z) Z.G.e = 0 at he
    rw [(Data.symm (i:=i)).eq, Z.frame.e_gradeLift] at he
    exact one_ne_zero he
  | blue Z P hp hdeg hz =>
    exact Or.inl (blue_safe ha hab (le_max_left ..) i Z P hp (hdeg.trans (le_max_right ..)) E hz)
  | scene Z T hT R key =>
    exact Or.inr (ZoneScene22.sceneTerm i ha hab Z.x Z.y Z.grade Z.frame T hT R key _)

end Erdos1083.NegExit20
