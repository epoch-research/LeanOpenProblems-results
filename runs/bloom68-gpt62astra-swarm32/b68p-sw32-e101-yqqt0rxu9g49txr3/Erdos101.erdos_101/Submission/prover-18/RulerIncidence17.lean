import Submission.RulerTree17
import Submission.ProjectionDeriv17
import Submission.Scratch.SeedIFT12
/-!
# From straightedge generation and global infinitesimal rigidity to finite projective replay
-/
namespace Erdos101.RulerIncidence

open Set Filter
open scoped Topology ContDiff
noncomputable section

abbrev Plane := ℝ × ℝ

section Calculus
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

def res (line site : B → Plane) (u : B) : ℝ :=
  (line u).1 * (site u).1 + (line u).2 - (site u).2

lemma res_contDiffAt {n : ℕ∞ω} {line site : B → Plane} {x : B}
    (hl : ContDiffAt ℝ n line x) (hs : ContDiffAt ℝ n site x) :
    ContDiffAt ℝ n (res line site) x :=
  ((hl.fst.mul hs.fst).add hl.snd).sub hs.snd

lemma res_fderiv {line site : B → Plane} {x : B}
    (hl : DifferentiableAt ℝ line x) (hs : DifferentiableAt ℝ site x) (v : B) :
    fderiv ℝ (res line site) x v =
      (line x).1 * (fderiv ℝ site x v).1 + (site x).1 * (fderiv ℝ line x v).1 +
        (fderiv ℝ line x v).2 - (fderiv ℝ site x v).2 := by
  let L := fderiv ℝ line x
  let S := fderiv ℝ site x
  have hL : HasFDerivAt line L x := hl.hasFDerivAt
  have hS : HasFDerivAt site S x := hs.hasFDerivAt
  have h := (((hL.fst.fun_mul hS.fst).add hL.snd).sub hS.snd).fderiv
  unfold res
  simpa [res, Pi.sub_def, Pi.add_def, L, S] using congrArg (fun F : B →L[ℝ] ℝ => F v) h

end Calculus

variable {I J A d : Type*} [Fintype A] [Fintype d]

abbrev Test (J A : Type*) := (J × Fin 4) ⊕ (A × Bool)

variable {edge : J → Fin 4 → I} {s : A → I} {p : I → Plane}
variable (tree : (i : I) → Ruler.Built edge s p i)

def site (e : J) (w : A → Plane) : Plane :=
  Ruler.crossPoint ((tree (edge e 0)).Eval w) ((tree (edge e 1)).Eval w)

def test : Test J A → (A → Plane) → ℝ
  | .inl (e,k) => res (tree (edge e k)).Eval (site tree e)
  | .inr (a,false) => fun w => ((tree (s a)).Eval w).1 - (w a).1
  | .inr (a,true) => fun w => ((tree (s a)).Eval w).2 - (w a).2

def Sep (edge : J → Fin 4 → I) (p : I → Plane) := ∀ e, (p (edge e 0)).1 ≠ (p (edge e 1)).1

lemma site_contDiffAt {n : ℕ∞ω} (hsep : Sep edge p) (e : J) :
    ContDiffAt ℝ n (site tree e) (p ∘ s) := by
  apply Ruler.contDiffAt_crossPoint (tree _).contDiffAt_Eval (tree _).contDiffAt_Eval
  simpa only [Ruler.Built.Eval_nominal] using hsep e

lemma test_contDiffAt (hsep : Sep edge p) {n : ℕ∞ω} (j : Test J A) :
    ContDiffAt ℝ n (test tree j) (p ∘ s) := by
  rcases j with ⟨e,k⟩ | ⟨a,_|_⟩
  · exact res_contDiffAt (tree _).contDiffAt_Eval (site_contDiffAt tree hsep e)
  · exact (tree _).contDiffAt_Eval.fst.sub ((contDiffAt_apply ℝ Plane a _).fst)
  · exact (tree _).contDiffAt_Eval.snd.sub ((contDiffAt_apply ℝ Plane a _).snd)

def IsVelocity (edge : J → Fin 4 → I) (p V : I → Plane) :=
  ∀ e, ∃ dx dy : ℝ, ∀ k,
    (V (edge e k)).2 + (Ruler.crossPoint (p (edge e 0)) (p (edge e 1))).1 * (V (edge e k)).1 =
      dy - (p (edge e k)).1 * dx

theorem velocity_of_mem_kernel (hsep : Sep edge p) (v : A → Plane)
    (hv : ∀ j, fderiv ℝ (test tree j) (p ∘ s) v = 0) :
    IsVelocity edge p (fun i => fderiv ℝ (tree i).Eval (p ∘ s) v) ∧
    ∀ a, fderiv ℝ (tree (s a)).Eval (p ∘ s) v = v a := by
  have hL (i : I) := ((tree i).contDiffAt_Eval (n := 1)).differentiableAt one_ne_zero
  constructor
  · intro e
    let S := fderiv ℝ (site tree e) (p ∘ s) v
    refine ⟨S.1, S.2, fun k => ?_⟩
    have h := hv (.inl (e,k))
    rw [test, res_fderiv (hL _) ((site_contDiffAt tree hsep (n := 1) e).differentiableAt one_ne_zero)] at h
    simp only [site, Ruler.Built.Eval_nominal] at h
    dsimp only [S, site]
    linarith
  · intro a
    apply Prod.ext
    · have h := hv (.inr (a,false))
      change DFunLike.coe (fderiv ℝ (fun w => ((tree (s a)).Eval w).1 - (w a).1) (p ∘ s)) v = 0 at h
      have hder := ((hL (s a)).hasFDerivAt.fst.sub (hasFDerivAt_apply (𝕜 := ℝ) a (p ∘ s)).fst).fderiv
      change fderiv ℝ (fun w => ((tree (s a)).Eval w).1 - (w a).1) (p ∘ s) = _ at hder
      simpa [hder, sub_eq_zero] using h
    · have h := hv (.inr (a,true))
      change DFunLike.coe (fderiv ℝ (fun w => ((tree (s a)).Eval w).2 - (w a).2) (p ∘ s)) v = 0 at h
      have hder := ((hL (s a)).hasFDerivAt.snd.sub (hasFDerivAt_apply (𝕜 := ℝ) a (p ∘ s)).snd).fderiv
      change fderiv ℝ (fun w => ((tree (s a)).Eval w).2 - (w a).2) (p ∘ s) = _ at hder
      simpa [hder, sub_eq_zero] using h


structure Model (edge : J → Fin 4 → I) (p : I → Plane) (q : I → ProjectJet.Vec d)
    (a : ProjectJet.P d) : Prop where
  hzero : ∀ i, ProjectJet.dot (a 0) (q i) = 1
  hx : ∀ i, ProjectJet.dot (a 1) (q i) = (p i).1
  hy : ∀ i, ProjectJet.dot (a 2) (q i) = (p i).2
  sep : Sep edge p
  pencil : ∀ e, ∃ U V, ProjectJet.InPencil (q ∘ edge e) U V

variable {q : I → ProjectJet.Vec d} {a : ProjectJet.P d}

lemma Model.base (h : Model edge p q a) (i : I) : ProjectJet.Φ q a i = p i := by
  rw [ProjectJet.Φ, ProjectJet.proj_of_unit (h.hzero i), h.hx, h.hy]

omit [Fintype A] in
lemma Model.base_seed (h : Model edge p q a) (s : A → I) : ProjectJet.Φ (q ∘ s) a = p ∘ s :=
  funext fun j => h.base (s j)

lemma Model.tendsto_line (h : Model edge p q a) (i : I) :
    Tendsto (fun t => ProjectJet.Φ q t i) (𝓝 a) (𝓝 (p i)) := by
  rw [← h.base i]
  exact (ProjectJet.contDiffAt_proj (n := 1) ((h.hzero i).trans_ne one_ne_zero)).continuousAt

lemma Model.germ_conc (h : Model edge p q a) (e : J) :
    ∀ᶠ t in 𝓝 a, Ruler.conc edge (ProjectJet.Φ q t) e := by
  obtain ⟨U,V,hp⟩ := h.pencil e
  have hm : (ProjectJet.Φ (q ∘ edge e) a 0).1 ≠ (ProjectJet.Φ (q ∘ edge e) a 1).1 := by
    simpa only [show ProjectJet.Φ (q ∘ edge e) a = (ProjectJet.Φ q a) ∘ edge e from rfl,
      Function.comp_apply, h.base] using h.sep e
  have hev := ProjectJet.eventually_dual_concurrent hp (p := a) (fun k =>
    (h.hzero (edge e k)).trans_ne one_ne_zero) hm
  filter_upwards [hev] with t ht
  obtain ⟨x,y,hxy⟩ := ht
  exact ⟨x,y,fun k => (add_comm _ _).trans ((congrArg _ (mul_comm _ _)).trans (hxy k))⟩

lemma Model.eval_germ (h : Model edge p q a) (i : I) :
    ∀ᶠ t in 𝓝 a, (tree i).Eval (ProjectJet.Φ (q ∘ s) t) = ProjectJet.Φ q t i :=
  (tree i).replay_of_tendsto (fun j _ => h.tendsto_line j) (fun e _ => h.germ_conc e)

lemma Model.test_germ (h : Model edge p q a) (j : Test J A) :
    ∀ᶠ t in 𝓝 a, test tree j (ProjectJet.Φ (q ∘ s) t) = 0 := by
  rcases j with ⟨e,k⟩ | ⟨i,_|_⟩
  · have hne : ∀ᶠ t in 𝓝 a, (ProjectJet.Φ q t (edge e 0)).1 ≠ (ProjectJet.Φ q t (edge e 1)).1 :=
      by
      let l (k : Fin 4) : ProjectJet.P d → Plane := fun t => ProjectJet.Φ q t (edge e k)
      have hC (k : Fin 4) : ContinuousAt (l k) a :=
        (ProjectJet.contDiffAt_proj (n := 1) ((h.hzero (edge e k)).trans_ne one_ne_zero)).continuousAt
      exact ((hC 0).fst.ne_iff_eventually_ne (hC 1).fst).mp (by
        change (ProjectJet.Φ q a _).1 ≠ (ProjectJet.Φ q a _).1
        simpa only [h.base] using h.sep e)
    filter_upwards [h.eval_germ tree (edge e 0), h.eval_germ tree (edge e 1), h.eval_germ tree (edge e k), h.germ_conc e,hne] with t h0 h1 hk he hne
    obtain ⟨x,y,hxy⟩ := he
    simp only [test, res, site, h0, h1, hk]
    rw [Ruler.crossPoint_eq (q := (x,y)) hne (hxy 0) (hxy 1)]
    exact sub_eq_zero.mpr (hxy k)
  · filter_upwards [h.eval_germ tree (s i)] with t hi
    simp only [test, hi, sub_self, ProjectJet.Φ, Function.comp_apply]
  · filter_upwards [h.eval_germ tree (s i)] with t hi
    simp only [test, hi, sub_self, ProjectJet.Φ, Function.comp_apply]

def AllProjective (edge : J → Fin 4 → I) (p : I → Plane) (q : I → ProjectJet.Vec d) :=
  ∀ V : I → Plane, IsVelocity edge p V → ∃ Δ : ProjectJet.P d, ∀ i,
    V i = (ProjectJet.dot (Δ 1) (q i) - (p i).1 * ProjectJet.dot (Δ 0) (q i),
      ProjectJet.dot (Δ 2) (q i) - (p i).2 * ProjectJet.dot (Δ 0) (q i))

theorem exists_finset_seed_cover (h : Model edge p q a) (hc : AllProjective edge p q) :
    ∃ D : Finset (Test J A), ∀ U ∈ 𝓝 a, ∀ᶠ x in 𝓝 (p ∘ s),
      (∀ j ∈ D, test tree j x = 0) → ∃ t ∈ U, ProjectJet.Φ (q ∘ s) t = x := by
  have hΦ := ProjectJet.contDiffAt_Φ (n := 1) (q := q ∘ s) (fun j => (h.hzero (s j)).trans_ne one_ne_zero)
  have hF (j : Test J A) : ContDiffAt ℝ 1 (test tree j) (ProjectJet.Φ (q ∘ s) a) :=
    h.base_seed s ▸ test_contDiffAt tree h.sep j
  have hVel (v : A → Plane)
      (hv : ∀ j, fderiv ℝ (test tree j) (ProjectJet.Φ (q ∘ s) a) v = 0) :
      ∃ Δ, fderiv ℝ (ProjectJet.Φ (q ∘ s)) a Δ = v := by
    rw [h.base_seed s] at hv
    obtain ⟨hvel,hseed⟩ := velocity_of_mem_kernel tree h.sep v hv
    obtain ⟨Δ,hΔ⟩ := hc _ hvel
    refine ⟨Δ, funext fun i => ?_⟩
    rw [ProjectJet.fderiv_Φ_apply (q := q ∘ s) (fun j => h.hzero (s j)) Δ, Function.comp_apply, h.hx, h.hy]
    exact (hΔ (s i)).symm.trans (hseed i)
  obtain ⟨D, _, hcover⟩ := SeedIFT.exists_finset_lift_of_contDiffAt hF hΦ hVel (h.test_germ tree)
  exact ⟨D, h.base_seed s ▸ hcover⟩
def testEvents : Test J A → Finset J
  | .inl (e,_) => by classical exact insert e (Finset.univ.biUnion fun k => (tree (edge e k)).events)
  | .inr (j,_) => (tree (s j)).events

lemma test_zero_of_replay (hs : Sep edge p) (j : Test J A) :
    ∀ᶠ x in 𝓝 (p ∘ s), ∀ z : I → Plane, z ∘ s = x →
      (∀ e ∈ testEvents tree j, Ruler.conc edge z e) → test tree j x = 0 := by
  classical
  rcases j with ⟨e,k⟩ | ⟨j,_|_⟩
  · have he (k : Fin 4) := (tree (edge e k)).eventually_seed_replay
    have hne := (((tree (edge e 0)).contDiffAt_Eval (n := 1)).fst.continuousAt.ne_iff_eventually_ne
      ((tree (edge e 1)).contDiffAt_Eval (n := 1)).fst.continuousAt).mp (by
        simpa only [Ruler.Built.Eval_nominal] using hs e)
    filter_upwards [eventually_all.mpr he, hne] with x hre hxne
    intro z hz hev
    have hr (k : Fin 4) : (tree (edge e k)).Eval x = z (edge e k) :=
      hre k z (fun a _ => (congrFun hz a).symm) fun g hg =>
        hev g (by simp [testEvents]; exact Or.inr ⟨k,hg⟩)
    obtain ⟨xx,yy,hxy⟩ := hev e (by simp [testEvents])
    simp only [test, res, site, hr]
    have hm : (z (edge e 0)).1 ≠ (z (edge e 1)).1 := by simpa only [hr] using hxne
    rw [Ruler.crossPoint_eq (q := (xx,yy)) hm (hxy 0) (hxy 1)]
    exact sub_eq_zero.mpr (hxy k)
  · filter_upwards [(tree (s j)).eventually_seed_replay] with x hre
    intro z hz hev
    have h := hre z (fun a _ => (congrFun hz a).symm) hev
    exact sub_eq_zero.mpr ((congrArg Prod.fst h).trans (congrArg Prod.fst (congrFun hz j)))
  · filter_upwards [(tree (s j)).eventually_seed_replay] with x hre
    intro z hz hev
    have h := hre z (fun a _ => (congrFun hz a).symm) hev
    exact sub_eq_zero.mpr ((congrArg Prod.snd h).trans (congrArg Prod.snd (congrFun hz j)))

include tree

theorem exists_finset_camera_replay (h : Model edge p q a) (hc : AllProjective edge p q)
    (T : Finset I) :
    ∃ E : Finset J, ∀ U ∈ 𝓝 a, ∀ᶠ x in 𝓝 (p ∘ s), ∀ z : I → Plane,
      z ∘ s = x → (∀ e ∈ E, Ruler.conc edge z e) →
      ∃ t ∈ U, ProjectJet.Φ (q ∘ s) t = x ∧ ∀ i ∈ T, ProjectJet.Φ q t i = z i := by
  classical
  obtain ⟨D,hD⟩ := exists_finset_seed_cover tree h hc
  let E := (D.biUnion (testEvents tree)) ∪ T.biUnion (fun i => (tree i).events)
  refine ⟨E, fun U hU => ?_⟩
  let W := U ∩ {t : ProjectJet.P d | ∀ i ∈ T, (tree i).Eval (ProjectJet.Φ (q ∘ s) t) = ProjectJet.Φ q t i}
  have hW : W ∈ 𝓝 a := inter_mem hU (T.eventually_all.mpr (fun i _ => h.eval_germ tree i))
  filter_upwards [hD W hW, D.eventually_all.mpr (fun j _ => test_zero_of_replay tree h.sep j),
    T.eventually_all.mpr (fun i _ => (tree i).eventually_seed_replay)] with x hcover htests hre
  intro z hz he
  obtain ⟨t,htW,hte⟩ := hcover fun j hj => htests j hj z hz fun e he' =>
    he e (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,he'⟩))
  refine ⟨t,htW.1,hte,fun i hi => (htW.2 i hi).symm.trans ?_⟩
  rw [hte]
  exact hre i hi z (fun a _ => (congrFun hz a).symm) fun e he' =>
    he e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,he'⟩))

theorem exists_camera_replay_radius (h : Model edge p q a) (hc : AllProjective edge p q)
    (T : Finset I) :
    ∃ E : Finset J, ∀ U ∈ 𝓝 a, ∃ δ > (0 : ℝ), ∀ z : I → Plane,
      dist (z ∘ s) (p ∘ s) < δ → (∀ e ∈ E, Ruler.conc edge z e) →
      ∃ t ∈ U, ∀ i ∈ T, ProjectJet.Φ q t i = z i := by
  obtain ⟨E,hE⟩ := exists_finset_camera_replay tree h hc T
  refine ⟨E, fun U hu => ?_⟩
  obtain ⟨δ,hδ,h'⟩ := Metric.eventually_nhds_iff.mp (hE U hu)
  exact ⟨δ,hδ, fun z hz hze => (h' hz z rfl hze).imp fun t ht => ⟨ht.1,ht.2.2⟩⟩
def FiniteApproxFive (edge : J → Fin 4 → I) (p : I → Plane) (s : A → I) : Prop :=
  ∀ f : Fin 5 ↪ I, ∀ E : Finset J, ∀ δ > (0 : ℝ), ∃ z : I → Plane,
    dist (z ∘ s) (p ∘ s) < δ ∧ (∀ e ∈ E, Ruler.conc edge z e) ∧
      ¬ Collinear ℝ (range (z ∘ f))

theorem universal_no_five (h : Model edge p q a) (hc : AllProjective edge p q)
    (hap : FiniteApproxFive edge p s) (f : Fin 5 ↪ I) : ¬ Collinear ℝ (range (q ∘ f)) := by
  classical
  intro hcol
  let T := Finset.univ.image f
  obtain ⟨E,hE⟩ := exists_camera_replay_radius tree h hc T
  let U := {t : ProjectJet.P d | ∀ k : Fin 5, ProjectJet.dot (t 0) (q (f k)) ≠ 0}
  have hU : U ∈ 𝓝 a := (ProjectJet.isOpen_seedChart (q ∘ f)).mem_nhds (fun i =>
    (h.hzero (f i)).trans_ne one_ne_zero)
  obtain ⟨δ,hδ,h'⟩ := hE U hU
  obtain ⟨z,hz,hze,hzcol⟩ := hap f E δ hδ
  obtain ⟨t,ht,hmatch⟩ := h' z hz hze
  apply hzcol
  have hf : z ∘ f = (fun k : Fin 5 => ProjectJet.Φ q t (f k)) :=
    funext fun k => (hmatch _ (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩)).symm
  rw [hf]
  exact ProjectJet.collinear_five f hcol ht

theorem universal_injective (h : Model edge p q a) (hc : AllProjective edge p q)
    (hap : ∀ i j : I, i ≠ j → ∀ E : Finset J, ∀ δ > (0 : ℝ), ∃ z : I → Plane,
      dist (z ∘ s) (p ∘ s) < δ ∧ (∀ e ∈ E, Ruler.conc edge z e) ∧ z i ≠ z j) :
    Function.Injective q := by
  classical
  intro i j heq
  by_contra hne
  obtain ⟨E,hE⟩ := exists_camera_replay_radius tree h hc {i,j}
  obtain ⟨δ,hδ,h'⟩ := hE Set.univ Filter.univ_mem
  obtain ⟨z,hz,hze,hzij⟩ := hap i j hne E δ hδ
  obtain ⟨t,_,hmatch⟩ := h' z hz hze
  exact hzij <| calc
    z i = ProjectJet.Φ q t i := (hmatch i (by simp)).symm
    _ = ProjectJet.Φ q t j := congrArg (ProjectJet.proj t) heq
    _ = z j := hmatch j (by simp)

end
end Erdos101.RulerIncidence
