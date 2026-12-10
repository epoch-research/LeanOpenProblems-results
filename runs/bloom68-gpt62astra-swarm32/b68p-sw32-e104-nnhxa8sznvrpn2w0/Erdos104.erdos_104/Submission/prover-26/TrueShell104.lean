import Submission.RadiusGeom104
import Submission.ShellSeed104

/-!
# From deterministic rank-clock shells to finite algebraic repair patches

A true primary can occur on several different two-sided rank trajectories. We
choose one minimizing trajectory for every true primary. The old and fresh sets
in the arithmetic induction consist of *true* primaries, not the trajectory labels.
The selected marks are actual, located times on that one trajectory; all co-pupils
are earlier in the true-label sense. No finite bound on the number of trajectories
representing one primary is assumed.
-/
noncomputable section

namespace Erdos104.RadiusGeom
namespace Clocks
open Filter Asymptotics Finset RealLens ShellSeed
open scoped Topology

variable {C V K : Type*} {a : ℝ} (G : Clocks C a)

/-- Finite ball cover for all original time tokens. `mark` need not hold on each token. -/
def FiniteBalls : Prop := ∀ R : ℝ, {s : C × ℤ | ‖G.X s.1 s.2‖ ≤ R}.Finite

/-- An exact finite list of all original rank-clock visits to `B_R`. -/
noncomputable def ballTimes (hb : G.FiniteBalls) (R : ℝ) : Finset (C×ℤ) := (hb R).toFinset

@[simp] lemma mem_ballTimes (hb : G.FiniteBalls) (R : ℝ) (s : C×ℤ) :
    s ∈ G.ballTimes hb R ↔ ‖G.X s.1 s.2‖ ≤ R := Set.Finite.mem_toFinset _

noncomputable def ballStrands (hb : G.FiniteBalls) (R : ℝ) : Finset C := by
  classical exact (G.ballTimes hb R).image Prod.fst

@[simp] lemma mem_ballStrands (hb : G.FiniteBalls) (R : ℝ) (c : C) :
    c ∈ G.ballStrands hb R ↔ G.radius c ≤ R := by
  classical
  constructor
  · rintro h
    obtain ⟨⟨d,k⟩,hd,rfl⟩ := mem_image.mp h
    exact (G.is_min d k).trans ((G.mem_ballTimes hb R (d,k)).mp hd)
  · intro hc
    exact mem_image.mpr ⟨(c,G.minIndex c),(G.mem_ballTimes hb R (c,G.minIndex c)).mpr hc,rfl⟩

/-- Retained true labels on a clock realization over the ordered coordinate field.
The physical unit-center map `q` is indexed by time tokens; it may agree on the
other two incidences of the same true site. `id` names primaries, not components. -/
structure Drawing (V K : Type*) [Field K] where
  id : C → V
  onto : Function.Surjective id
  p : V → Pt K
  pinj : Function.Injective p
  q : (C × ℤ) → Pt K
  qinj : ∀ c, Set.InjOn (fun t => q (c,t)) {t | G.mark c t}
  left : C × ℤ → C × ℤ
  right : C × ℤ → C × ℤ
  left_mem : ∀ t, G.mark t.1 t.2 → left t ∈ G.sib t.1 t.2
  right_mem : ∀ t, G.mark t.1 t.2 → right t ∈ G.sib t.1 t.2
  distinct : ∀ t, G.mark t.1 t.2 → id (left t).1 ≠ id (right t).1
  occ : ∀ t, G.mark t.1 t.2 → Inc (q t) (p (id t.1))
  locc : ∀ t, G.mark t.1 t.2 → Inc (q t) (p (id (left t).1))
  rocc : ∀ t, G.mark t.1 t.2 → Inc (q t) (p (id (right t).1))
  /-- The designated triple at a given true site is independent of the choice of
  root incidence. This is needed for *global* marked-site injectivity across hubs. -/
  star : ∀ t s, G.mark t.1 t.2 → G.mark s.1 s.2 → q t = q s →
    id s.1 = id t.1 ∨ id s.1 = id (left t).1 ∨ id s.1 = id (right t).1

variable {G} [Field K] (D : G.Drawing V K) (hb : G.FiniteBalls)

include hb in
/-- A minimizing component representative always exists by local finiteness, even
when the full fiber of `id` is infinite. -/
lemma Drawing.exists_min_rep (v : V) : ∃ c : C, D.id c = v ∧ ∀ d : C, D.id d = v → G.radius c ≤ G.radius d := by
  classical
  obtain ⟨c,hcv⟩ := D.onto v
  let W := (G.ballStrands hb (G.radius c)).filter (fun d => D.id d = v)
  have hc : c ∈ W := mem_filter.mpr ⟨(G.mem_ballStrands ..).mpr le_rfl, hcv⟩
  obtain ⟨d,hd,hmin⟩ := W.exists_min_image G.radius ⟨_,hc⟩
  refine ⟨d,(mem_filter.mp hd).2,fun i hi => ?_⟩
  by_cases h : G.radius i ≤ G.radius c
  · exact hmin i (mem_filter.mpr ⟨(G.mem_ballStrands ..).mpr h, hi⟩)
  · exact (hmin c hc).trans (le_of_not_ge h)

noncomputable def Drawing.rep (v : V) : C := Classical.choose (D.exists_min_rep hb v)

@[simp] lemma Drawing.rep_id (v : V) : D.id (D.rep hb v) = v := (D.exists_min_rep hb v).choose_spec.1

lemma Drawing.rep_injective : Function.Injective (D.rep hb) := Function.LeftInverse.injective (D.rep_id hb)

lemma Drawing.rep_min (c : C) : G.radius (D.rep hb (D.id c)) ≤ G.radius c :=
  (D.exists_min_rep hb _).choose_spec.2 c rfl

/-- Set of true labels visited in the closed rank ball. -/
noncomputable def Drawing.trueBall (R : ℝ) : Finset V := by
  classical exact (G.ballStrands hb R).image D.id

@[simp] lemma Drawing.mem_trueBall (R : ℝ) (v : V) :
    v ∈ D.trueBall hb R ↔ G.radius (D.rep hb v) ≤ R := by
  classical constructor
            · rintro h; obtain ⟨c,hc,rfl⟩ := mem_image.mp h
              exact (D.rep_min hb c).trans ((G.mem_ballStrands ..).mp hc)
            · intro h; exact mem_image.mpr ⟨D.rep hb v,(G.mem_ballStrands ..).mpr h,D.rep_id ..⟩

variable (G)

/-- The geometric mark predicate is finite per component; its entire subtype within
one shell is retained as the witness list. All terms are original clock indices. -/
noncomputable def predecessors (b : Budget a) (R : ℝ) (c : C) : Finset (C × ℤ) := by
  classical exact (G.ballTimes hb (4*R)).filter fun s => s.1 = c ∧ G.Precedes b R c s.2

@[simp] lemma mem_predecessors {b : Budget a} {R : ℝ} {c : C} {s : C×ℤ} :
    s ∈ G.predecessors hb b R c ↔ s.1 = c ∧ G.Precedes b R c s.2 := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun ⟨hc,hp⟩ => mem_filter.mpr ⟨?_,hc,hp⟩⟩
  rw [G.mem_ballTimes,hc]; exact hp.2.1

lemma card_le_predecessors {b : Budget a} {R : ℝ} {c : C} (T : Finset ℤ)
    (hT : ∀ t∈T, G.Precedes b R c t) : T.card ≤ (G.predecessors hb b R c).card := by
  classical
  exact card_le_card_of_injOn (Prod.mk c) (fun _ ht => (G.mem_predecessors hb).mpr ⟨rfl,hT _ ht⟩)
    (Prod.mk_right_injective c).injOn

variable {G}

def ratio (b : Budget a) : ℝ := 1+(1-b.θ)/2
lemma ratio_gt_one (b : Budget a) : 1 < ratio b := by dsimp [ratio]; linarith [b.θlt]
lemma ratio_le_two (b : Budget a) : ratio b ≤ 2 := by dsimp [ratio]; linarith [b.θpos]
lemma theta_ratio_le_one (b : Budget a) : b.θ * ratio b ≤ 1 := by
  dsimp [ratio]; nlinarith [sq_nonneg (1-b.θ),b.θlt]

def Drawing.fresh [DecidableEq V] (b : Budget a) (R : ℝ) : Finset V :=
  D.trueBall hb (ratio b*R) \ D.trueBall hb R

lemma Drawing.fresh_mem_iff [DecidableEq V] {b : Budget a} {R : ℝ} {v : V} :
    v ∈ D.fresh hb b R ↔ R < G.radius (D.rep hb v) ∧ G.radius (D.rep hb v) ≤ ratio b*R := by
  simp [Drawing.fresh, and_comm]

variable [DecidableEq V]

/-- When the hub is fresh, both of its predecessor endpoints already belong to the
previous true-label window. -/
lemma Drawing.siblings_earlier {b : Budget a} {R : ℝ} {v : V} {s : C×ℤ}
    (hR : 0 ≤ R) (hv : v ∈ D.fresh hb b R) (hs : s ∈ G.predecessors hb b R (D.rep hb v)) :
    D.id (D.left s).1 ∈ D.trueBall hb R ∧ D.id (D.right s).1 ∈ D.trueBall hb R := by
  have h1 := (D.fresh_mem_iff hb).mp hv
  obtain ⟨hc,hp⟩ := (G.mem_predecessors hb).mp hs
  have hm : G.mark s.1 s.2 := hc ▸ hp.1
  have hδ : b.θ * G.radius (D.rep hb v) ≤ R := calc
    _ ≤ b.θ * (ratio b*R) := mul_le_mul_of_nonneg_left h1.2 b.θpos.le
    _ = (b.θ*ratio b)*R := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (theta_ratio_le_one b) hR
  have H (s' : C×ℤ) (h : s' ∈ G.sib s.1 s.2) : D.id s'.1 ∈ D.trueBall hb R := by
    rw [D.mem_trueBall]; exact (D.rep_min hb _).trans ((hp.2.2 _ (hc ▸ h)).trans hδ)
  exact ⟨H _ (D.left_mem _ hm),H _ (D.right_mem _ hm)⟩

omit [DecidableEq V] in
lemma Drawing.qinj_on_predecessors {b : Budget a} {R : ℝ} {v : V} :
    Set.InjOn D.q (G.predecessors hb b R (D.rep hb v)) := by
  intro s hs t ht he
  obtain ⟨h₁,hs₁⟩ := (G.mem_predecessors hb).mp hs
  obtain ⟨h₂,hs₂⟩ := (G.mem_predecessors hb).mp ht
  rcases s with ⟨cs,ks⟩; rcases t with ⟨ct,kt⟩
  dsimp at h₁ h₂
  subst cs ct
  exact Prod.ext rfl (D.qinj _ (x₁:=ks) (x₂:=kt) hs₁.1 hs₂.1 he)

/-- The selected predecessor sites have no global repetitions across fresh hubs:
there can be only one fresh true primary in a designated repair. Useful in converting
static twin-site bounds directly to a compatible marked-site sum. -/
lemma Drawing.q_unique {b : Budget a} {R : ℝ} (hR : 0 ≤ R) {v w : V} (hv : v ∈ D.fresh hb b R)
    (hw : w ∈ D.fresh hb b R) {s t : C×ℤ} (hs : s ∈ G.predecessors hb b R (D.rep hb v))
    (ht : t ∈ G.predecessors hb b R (D.rep hb w)) (he : D.q s = D.q t) : v=w ∧ s=t := by
  obtain ⟨hcs,hs'⟩ := (G.mem_predecessors hb).mp hs
  obtain ⟨hct,ht'⟩ := (G.mem_predecessors hb).mp ht
  have hvs : D.id s.1 = v := hcs ▸ D.rep_id hb v
  have hwt : D.id t.1 = w := hct ▸ D.rep_id hb w
  have hh := D.star s t (hcs ▸ hs'.1) (hct ▸ ht'.1) he
  have hf := mem_sdiff.mp hw
  have hprev := D.siblings_earlier hb hR hv hs
  have hvw : v=w := by
    rcases hh with h | h | h
    · rw [hwt,hvs] at h; exact h.symm
    · rw [←hwt,h] at hf; exact (hf.2 hprev.1).elim
    · rw [←hwt,h] at hf; exact (hf.2 hprev.2).elim
  rw [← hvw] at ht ⊢; exact ⟨rfl,D.qinj_on_predecessors hb hs ht he⟩


/-- Geometrically deficient strands, counting their *entire* finite predecessor
list. The component universe can of course be infinite. -/
noncomputable def defectStrands (G : Clocks C a) (hb : G.FiniteBalls) (b : Budget a)
    (κ R : ℝ) : Finset C := by
  classical exact (G.ballStrands hb (2*R)).filter fun c => R ≤ G.radius c ∧
    ((G.predecessors hb b R c).card:ℝ) < κ*R

@[simp] lemma mem_defectStrands (b : Budget a) (κ R : ℝ) (c : C) :
    c ∈ G.defectStrands hb b κ R ↔ G.radius c ≤ 2*R ∧ R ≤ G.radius c ∧
      ((G.predecessors hb b R c).card:ℝ) < κ*R := by
  classical simp [defectStrands]

/-- This deterministic hypothesis is supplied by local frame-recurrence and bad
foot charges, for *any* shell of components. There is no measurability requirement
on the physical coordinates or on the choice of minimum true-label representatives. -/
def ErrorControl (G : Clocks C a) (b : Budget a) (w0 η : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ᶠ R : ℝ in atTop,
    ∃ (B : Finset (C×ℤ)) (Y : Finset C),
      (B.card:ℝ) ≤ ε*R^2 ∧ (Y.card:ℝ) ≤ ε*R ∧
      (∀ c k, ‖G.X c k‖ ≤ 4*R → ¬G.Regular c k w0 η e L → (c,k) ∈ B) ∧
      ∀ c, R ≤ G.radius c → G.radius c ≤ 2*R → c ∉ Y → G.NearRegular c b.γ w0 η e L

lemma defectStrands_small (G : Clocks C a) (hb : G.FiniteBalls) (b : Budget a)
    {w0 η : ℝ} (hw : 0 < w0) (hη : 0 < η) (hη' : η ≤ 1) (herr : G.ErrorControl b w0 η) :
    ∃ κ : ℝ, 0 < κ ∧ (fun R : ℝ => ((G.defectStrands hb b κ R).card:ℝ)) =o[atTop] (fun R => R) := by
  obtain ⟨e,κ,he,hκ,H⟩ := G.mark_shell_littleO b hw hη hη'
  refine ⟨κ,hκ,H _ ?_ ?_ ?_⟩
  · intro R c hc; obtain ⟨h₁,h₂,_⟩ := (mem_defectStrands hb ..).mp hc
    exact ⟨h₂,h₁⟩
  · intro R c hc T hT; apply lt_of_le_of_lt _ ((mem_defectStrands hb ..).mp hc).2.2
    exact Nat.cast_le.mpr <| G.card_le_predecessors hb T hT
  · intro ε hε; obtain ⟨L,hL⟩ := herr e he ε hε
    refine ⟨L, hL.mono ?_⟩
    rintro R ⟨B,Y,hB,hY,hcnt,hprev⟩
    refine ⟨B,Y,hB,hY,hcnt,?_⟩
    intro c hc; obtain ⟨h₁,h₂,_⟩ := (mem_defectStrands hb ..).mp hc
    exact hprev c h₂ h₁

variable [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma Drawing.shell_mono {b : Budget a} {R R' : ℝ} (hR' : R' ≤ ratio b*R) :
    D.trueBall hb R' \ D.trueBall hb R ⊆ D.fresh hb b R := by
  intro v hv; obtain ⟨hl,hh⟩ := mem_sdiff.mp hv
  apply (D.fresh_mem_iff hb).mpr
  refine ⟨lt_of_not_ge (fun h => hh (D.mem_trueBall .. |>.mpr h)),?_⟩
  exact ((D.mem_trueBall ..).mp hl).trans hR'

/-- Actual geometric seed patch on a fresh shell. Deficiency is measured on the
chosen minimum component. The pair cap follows just from true distinctness and the
intersection bound for two unit circles in an ordered field. -/
noncomputable def Drawing.patch (b : Budget a) (κ R R' : ℝ) (hR : 0 ≤ R)
    (hR' : R' ≤ ratio b*R) : Patch D.p (D.trueBall hb R) (D.trueBall hb R' \ D.trueBall hb R) (C × ℤ) := by
  classical
  let fresh := D.trueBall hb R' \ D.trueBall hb R
  let T := fun i => G.predecessors hb b R (D.rep hb i)
  let bad := fresh.filter fun i => ((T i).card:ℝ) < κ*R
  have inj : ∀ i, Set.InjOn D.q (T i) := fun i => D.qinj_on_predecessors hb (v:=i)
  have root {i : V} {s : C×ℤ} (hs : s ∈ T i) : D.id s.1 = i ∧ G.mark s.1 s.2 := by
    obtain ⟨hc,hp⟩ := (G.mem_predecessors hb).mp hs
    exact ⟨hc ▸ D.rep_id hb i, hc ▸ hp.1⟩
  refine ⟨bad,T,(fun s => D.id (D.left s).1),(fun s => D.id (D.right s).1),D.q,?_,?_,?_,fun i _ => inj i,?_⟩
  · intro i hi s hs
    exact D.siblings_earlier hb hR (D.shell_mono hb hR' hi) hs
  · intro i _ s hs; exact D.pinj.ne (D.distinct _ (root hs).2)
  · intro i _ s hs
    have ⟨h₀,hm⟩ := root hs
    exact ⟨inc_comm.mp (D.locc s hm),inc_comm.mp (D.rocc s hm),h₀ ▸ D.occ s hm⟩
  · intro i hi v hv Q hQ hlink
    have hne : i ≠ v := fun h => (mem_sdiff.mp hi).2 (h ▸ hv)
    by_contra! H
    obtain ⟨m₀,m₁,m₂,h₀,h₁,h₂,h₀₁,h₀₂,h₁₂⟩ := two_lt_card_iff.mp H
    have hboth (s) (hs : s ∈ Q) : Inc (D.q s) (D.p i) ∧ Inc (D.q s) (D.p v) := by
      have ⟨hsi,hm⟩ := root (hQ hs)
      refine ⟨hsi ▸ D.occ s hm,?_⟩
      rcases hlink _ hs with h | h
      · exact h ▸ D.locc s hm
      · exact h ▸ D.rocc s hm
    exact D.pinj.ne hne (eq_of_three (fun h => h₀₁ (inj i (hQ h₀) (hQ h₁) h))
      (fun h => h₀₂ (inj i (hQ h₀) (hQ h₂) h)) (fun h => h₁₂ (inj i (hQ h₁) (hQ h₂) h))
      (hboth _ h₀).1 (hboth _ h₁).1 (hboth _ h₂).1 (hboth _ h₀).2 (hboth _ h₁).2 (hboth _ h₂).2)

lemma Drawing.patch_bad_card (b : Budget a) (κ R R' : ℝ) (hR : 0 ≤ R) (hR' : R' ≤ ratio b*R) :
    (D.patch hb b κ R R' hR hR').bad.card ≤ (G.defectStrands hb b κ R).card := by
  classical
  apply card_le_card_of_injOn (D.rep hb) ?_ (D.rep_injective hb).injOn
  intro i hi
  obtain ⟨hf,hsmall⟩ := mem_filter.mp hi
  obtain ⟨hl,hh⟩ := (D.fresh_mem_iff hb).mp (D.shell_mono hb hR' hf)
  exact (mem_defectStrands hb _ _ _ _).mpr ⟨hh.trans (mul_le_mul_of_nonneg_right (ratio_le_two b) hR),
    hl.le,hsmall⟩

lemma Drawing.patch_rich (b : Budget a) (κ R R' : ℝ) (hR : 0 ≤ R) (hR' : R' ≤ ratio b*R)
    (i : V) (hi : i ∈ D.trueBall hb R' \ D.trueBall hb R)
    (hg : i ∉ (D.patch hb b κ R R' hR hR').bad) :
    κ*R ≤ ((D.patch hb b κ R R' hR hR').pred i).card := by
  apply le_of_not_gt
  exact fun h => hg (mem_filter.mpr ⟨hi,h⟩)

noncomputable def Drawing.annulus (b : Budget a) (κ : ℝ) (n : ℕ) :
    Patch D.p (D.trueBall hb (ratio b^n)) (D.trueBall hb (ratio b^(n+1)) \ D.trueBall hb (ratio b^n)) (C×ℤ) :=
  D.patch hb b κ (ratio b^n) (ratio b^(n+1)) (pow_nonneg (zero_lt_one.trans (ratio_gt_one b)).le _) (pow_succ' ..).le

/-- No sum of synthetic incidences: centers of the predecessor marks are injective
*across* all fresh hubs in a geometric annulus as well as at any fixed hub. -/
lemma Drawing.annulus_injective (b : Budget a) (κ : ℝ) (n : ℕ) :
    let S (j : ℕ) := D.trueBall hb (ratio b ^ j)
    let A := D.annulus hb b κ n
    Set.InjOn (fun z : (_i : V) × (C × ℤ) => A.q z.2)
      (((S (n+1) \ S n).sigma A.pred : Finset _) : Set _) := by
  classical
  dsimp only
  intro z hz z' hz' he
  obtain ⟨v,s⟩ := z; obtain ⟨w,t⟩ := z'
  obtain ⟨hv,hs⟩ := mem_sigma.mp hz
  obtain ⟨hw,ht⟩ := mem_sigma.mp hz'
  have hc : ratio b^(n+1) ≤ ratio b*ratio b^n := (pow_succ' ..).le
  have hR : 0 ≤ ratio b^n := pow_nonneg (zero_lt_one.trans (ratio_gt_one b)).le _
  obtain ⟨rfl,rfl⟩ := D.q_unique hb hR (D.shell_mono hb hc hv) (D.shell_mono hb hc hw) hs ht he
  rfl

/-- The actual-clock framework has a cofull coordinate field generated by the true
primaries in one finite rank window, conditional on the uniform static twin estimate
for the resulting genuine annuli. The field need not be selected equivariantly. -/
theorem Drawing.cofull_of_clock (b : Budget a) {w0 η : ℝ} (hw : 0 < w0) (hη : 0 < η) (hη' : η ≤ 1)
    (herr : G.ErrorControl b w0 η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ H : ℕ → ℝ,
     H =o[atTop] (fun n : ℕ => (ratio b ^ n)^2) →
     (∀ n (d : V → Pt K), ((∑ i ∈ D.trueBall hb (ratio b^(n+1)) \ D.trueBall hb (ratio b^n),
        ((D.annulus hb b κ n).compat i (d i)).card : ℕ) : ℝ) ≤ H n) →
     ∃ n₀ : ℕ, (fun n => ((off (seedField D.p (D.trueBall hb (ratio b ^ n₀))) D.p
       (D.trueBall hb (ratio b^n))).card:ℝ)) =o[atTop] (fun n : ℕ => ratio b^n) := by
  classical
  obtain ⟨κ,hκ,hdef⟩ := G.defectStrands_small hb b hw hη hη' herr
  refine ⟨κ,hκ,?_⟩
  intro H hsmall hupper
  let S (n : ℕ) := D.trueBall hb (ratio b^n)
  let A := D.annulus hb b κ
  have hR (n : ℕ) : 0 ≤ ratio b^n := pow_nonneg (zero_lt_one.trans (ratio_gt_one b)).le _
  have hlt (n : ℕ) : ratio b^(n+1) ≤ ratio b*ratio b^n := (pow_succ' ..).le
  apply cofull_seed (ratio b) κ (ratio_gt_one b) hκ D.p S A
    (fun n => D.patch_rich hb b κ _ _ (hR n) (hlt n)) _ H hsmall hupper
  apply isLittleO_iff.mpr
  intro ε hε
  have htt := (hdef.comp_tendsto (tendsto_pow_atTop_atTop_of_one_lt (ratio_gt_one b))).bound hε
  filter_upwards [htt] with n hn
  simp only [Function.comp_apply, Real.norm_eq_abs, Nat.abs_cast, abs_pow, abs_of_pos (zero_lt_one.trans (ratio_gt_one b))] at hn ⊢
  simpa [A,Drawing.annulus,Real.norm_eq_abs] using (Nat.cast_le.mpr (D.patch_bad_card hb b κ _ _ (hR n) (hlt n))).trans hn

end Clocks
end Erdos104.RadiusGeom
