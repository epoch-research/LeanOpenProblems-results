import Submission.E101.Bridge.DirectionLab
import Submission.E101.Bridge.RunLabGeometry
import Submission.E101.Bridge.RunBanks

/-! # Address the calibrated terminal on the actual permuted slots

Use the original `Run.Banks` representatives, including their lookups in
finite patch lifts. Only the addressing of the assigned row is permuted;
we do **not** permute the velocity-ordered ports of a valid code.
-/
namespace E101.Bridge.Direction.Assigned
open Process Terminal.Packet Run Finset Function Submodule
open scoped Classical
noncomputable section
variable {x : Code} {S : Finset Cell} {gap t : ℝ}

abbrev N := Run.Banks.N

def index : Terminal.Pivot.Role → Role
  | .A => 0 | .B => 1 | .C => 2 | .D => 3

abbrev name (x : Code) (σ : Equiv.Perm Role) {S : Finset Cell} (p : S) (j : Role) := Banks.slot x p (σ j)

def pair (x : Code) (σ : Equiv.Perm Role) {S : Finset Cell} (p : S) := (name x σ p 0,name x σ p 1)

def labels (x : Code) (S : Finset Cell) (s : Role → Flag → ℝˣ) : Drawing (fun _ => N x S) := fun r i =>
  Lab.vec (s (index r) i) (x.vel i) (x.off i)

theorem labels_inj (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ S, x.live p = true)
    (s : Role → Flag → ℝˣ) (r) : Injective (labels x S s r) := by
  have rep (i : N x S) : isRep x i := by
    obtain ⟨p,j,e⟩ := Banks.used i; rw [←e]; exact valid.nameLaw.isRep_repOf (live _ p.property)
  intro i j eqn
  have scaled : (1:ℝ) • Lab.vec (s (index r) i) (x.vel i) (x.off i) = Lab.vec (s (index r) j) (x.vel j) (x.off j) := (one_smul ℝ _).trans eqn
  exact Subtype.ext (valid.nameLaw.eq_of_isRep_same (rep i) (rep j) ((valid.same_iff_vel_off hg (rep i).1 (rep j).1).mpr (Lab.data_of_scaled scaled)))

private theorem pair_inj (valid : Valid gap x) (live : ∀ p ∈ S, x.live p = true) (lift : PatchLiftable x) (σ : Equiv.Perm Role) :
    Injective (pair x σ (S := S)) := by
  intro p q h; apply Subtype.ext
  apply Camera.Breadth.eq_of_two lift (live _ p.property) (live _ q.property) (σ.injective.ne (by decide : (0:Role) ≠ 1))
  · exact (valid.nameLaw.same_iff_repOf_eq (live _ p.property) (live _ q.property)).mpr (congrArg Subtype.val (congrArg Prod.fst h))
  · exact (valid.nameLaw.same_iff_repOf_eq (live _ p.property) (live _ q.property)).mpr (congrArg Subtype.val (congrArg Prod.snd h))

private theorem rep_data (valid : Valid gap x) (live : ∀ p ∈ S, x.live p = true) (p : S) (j : Role) :
    x.vel (p,j) = x.vel (Banks.slot x p j) ∧ x.off (p,j) = x.off (Banks.slot x p j) :=
  (valid.same_data (valid.nameLaw.same_repOf (i := (p,j)) (live _ p.property))).2.2

private theorem diff_speed (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ S, x.live p = true)
    (σ : Equiv.Perm Role) (p : S) : x.vel (name x σ p 0) ≠ x.vel (name x σ p 1) := by
  intro e; have eqn := (rep_data valid live p (σ 0)).1.trans (e.trans (rep_data valid live p (σ 1)).1.symm)
  exact (by decide : (0:Role) ≠ 1) (σ.injective (valid.role_of_vel_eq hg (live _ p.property) (live _ p.property) eqn))

private theorem at_site (valid : Valid gap x) (live : ∀ p ∈ S, x.live p = true) (σ : Equiv.Perm Role) (p : S) (j : Role) :
    x.vel (name x σ p j)*(x.pos p).1+x.off (name x σ p j) = (x.pos p).2 := by
  obtain ⟨v,h⟩ := rep_data valid live p (σ j)
  rw [←v,←h]; unfold Code.off; ring

/-- A common **physical** two-plane implies the same site, even when the
real camera on the entire name space is singular. -/
private theorem pencils (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ S, x.live p = true)
    (σ : Equiv.Perm Role) (s : Role → Flag → ℝˣ) {p q : S}
    (same : plane (lab x s σ p 0) (lab x s σ p 1) = plane (lab x s σ q 0) (lab x s σ q 1)) : p = q := by
  have ker : plane (lab x s σ q 0) (lab x s σ q 1) ≤ (Lab.test (x.pos q)).ker := Lab.plane_le
    (Lab.mem_ker.mpr (at_site valid live σ q 0)) (Lab.mem_ker.mpr (at_site valid live σ q 1))
  rw [←same] at ker
  have ha := @Lab.mem_ker (x.pos q) (s 0 (name x σ p 0)) (x.vel (name x σ p 0)) (x.off (name x σ p 0)) |>.mp
    (ker (subset_span ⟨0,rfl⟩ : lab x s σ p 0 ∈ plane (lab x s σ p 0) (lab x s σ p 1)))
  have hb := @Lab.mem_ker (x.pos q) (s 1 (name x σ p 1)) (x.vel (name x σ p 1)) (x.off (name x σ p 1)) |>.mp
    (ker (subset_span ⟨1,rfl⟩ : lab x s σ p 1 ∈ plane (lab x s σ p 0) (lab x s σ p 1)))
  have pa := at_site valid live σ p 0; have pb := at_site valid live σ p 1
  have e : (x.vel (name x σ p 0)-x.vel (name x σ p 1))*((x.pos p).1-(x.pos q).1) = 0 := by linear_combination pa-pb-ha+hb
  have fst := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (diff_speed valid hg live σ p)))
  have pos : x.pos p = x.pos q := Prod.ext fst (by rwa [←pa,fst])
  apply Subtype.ext; by_contra ne; have sep := valid.separated (live _ p.property) (live _ q.property) ne
  rw [pos,dist_self] at sep; norm_num at sep

def Covered (σ : Equiv.Perm Role) {K n : ℕ} (T : Named (fun _ => N x S) t K n) : Prop :=
  ∀ ab ∈ T.pairs, ∃ p : S, ab = pair x σ p ∧ T.sumKey ab = name x σ p 2 ∧ T.mixKey ab = name x σ p 3

/-- `Named` on the actual wire identities and the same calibrated ordered
input pair. The coverage witness is retained for one simultaneous redraw. -/
theorem named (valid : Valid gap x) (hg : 0 < gap) (live : ∀ p ∈ S, x.live p = true) (σ : Equiv.Perm Role)
    (lift : PatchLiftable x) {K n : ℕ} (p₀ : S) (size : (Run.names x S).card ≤ n) (mass : n*n ≤ K*S.card)
    (cal : Calibrated x S σ t) : ∃ (s : Role → Flag → ℝˣ) (T : Named (fun _ => N x S) t K n),
      source T = labels x S s ∧ Covered σ T := by
  obtain ⟨s,law⟩ := cal
  let f := pair x σ (S := S)
  have inj : Injective f := pair_inj valid live lift σ
  let atPair (w) : S := if h : ∃ p, f p = w then h.choose else p₀
  have back (p) : atPair (f p) = p := by
    have h : ∃ a, f a = f p := ⟨p,rfl⟩; simp only [atPair,dif_pos h]; exact inj h.choose_spec
  have many : (univ.image f).card = S.card := (card_image_of_injective _ inj).trans (by simp)
  have fit : Fintype.card (N x S) ≤ n := by simpa [N,Banks.N] using size
  let T : Named (fun _ => N x S) t K n := {
    a := labels x S s .A, b := labels x S s .B, c := labels x S s .C, d := labels x S s .D
    pairs := univ.image f, sumKey := fun ab => name x σ (atPair ab) 2, mixKey := fun ab => name x σ (atPair ab) 3
    size := ⟨fit,fit,fit,fit⟩, mass := many.symm ▸ mass
    laws := by intro w hw; obtain ⟨p,_,rfl⟩ := mem_image.mp hw; rw [back]; exact law p p.property
    two := by intro w hw; obtain ⟨p,_,rfl⟩ := mem_image.mp hw; exact Lab.independent (diff_speed valid hg live σ p)
    distinct := by intro w hw w' hw' eqn; obtain ⟨p,_,rfl⟩ := mem_image.mp hw; obtain ⟨q,_,rfl⟩ := mem_image.mp hw'
                   exact congrArg f (pencils valid hg live σ s (p := p) (q := q) eqn) }
  refine ⟨s,T,funext (fun r => by cases r <;> rfl),?_⟩
  intro ab hab; obtain ⟨p,_,rfl⟩ := mem_image.mp hab
  exact ⟨p,rfl,congrArg (fun u => name x σ u 2) (back p),congrArg (fun u => name x σ u 3) (back p)⟩

end
end E101.Bridge.Direction.Assigned
