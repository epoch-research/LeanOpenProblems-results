import Submission.KillPathFresh

/-! # Inserting the limb at a prepared guard

The guard request forbids just the permanent mark. The subsequent route
requests protect the entire satellite and every earlier route, including on
the first use of the port. All sizes are bounded in terms of the limb and
the target power alone.
-/
namespace E571.KillPath
open Filter Finset SimpleGraph Chain Chain.Piece PathCap

variable {W : Word} {b : Bool} {n t : ℕ} {H : Host n}

/-- A bound on the protected labels for *every* route request. -/
def routeBudget (cut : W.Limb) (t : ℕ) :=
  (t+1)*(cut.F.shape.verts W.k).card + t*(cut.len+1)

/-- Every live name of the limb comes from a slice and an actual position. -/
private lemma live_position (cut : W.Limb) (ht : 0 < t) (p : Name t)
    (hp : Live cut.part W.k (Permanent W.k) p) :
    ∃ (i : Fin t) (u : ℕ), u ≤ cut.len ∧ p = stamp (Permanent W.k) i (cut.path.atPos u) := by
  obtain ⟨tag,x⟩ := p
  obtain ⟨u,hu,hx⟩ := cut.covers.vertices x hp.1
  cases tag with
  | none => exact ⟨⟨0,ht⟩,u,hu,by simp [stamp,hx,hp.2.mp rfl]⟩
  | some i =>
    have h : ¬ Permanent W.k x := fun h => Option.some_ne_none i (hp.2.mpr h)
    exact ⟨i,u,hu,by simp [stamp,hx,h]⟩

/-- Interpret the fresh routes on the named limb. `covers.edges` supplies
all strand edges (also the final guard edge of a terminal limb). -/
private theorem place_routes (cut : W.Limb) (ht : 0 < t) {x : Fin t → Fin n}
    {z : Fin n} {X : Finset (Fin n)} (r : Routes H cut.len x z X)
    (inj : Function.Injective x) (occupied : ∀ i, x i ∈ X) :
    ∃ g : Placement H.G cut.part W.k (Permanent W.k) t, ∀ i u, u ≤ cut.len →
      g.get (stamp (Permanent W.k) i (cut.path.atPos u)) = (r.path i).pt u := by
  classical
  let pos (v : Role) := if h : v ∈ cut.part.verts W.k then (cut.covers.vertices v h).choose else 0
  have pos_at (u : ℕ) (hu : u ≤ cut.len) : pos (cut.path.atPos u) = u := by
    dsimp only [pos]; rw [dif_pos (cut.path.present u hu)]
    have h := (cut.covers.vertices _ (cut.path.present u hu)).choose_spec
    exact cut.path.simple h.1 hu h.2
  let val (p : Name t) := p.1.elim z fun i => (r.path i).pt (pos p.2)
  have lab (i : Fin t) (u : ℕ) (hu : u ≤ cut.len) :
      val (stamp (Permanent W.k) i (cut.path.atPos u)) = (r.path i).pt u := by
    by_cases he : u = cut.len
    · subst u; simpa only [val,stamp,if_pos cut.to_root,Option.elim_none] using (r.last i).symm
    · simp only [val,stamp,if_neg (cut.only_end _ (lt_of_le_of_ne hu he)),Option.elim_some,pos_at _ hu]
  refine ⟨⟨val,?_,?_⟩,lab⟩
  · intro p hp q hq he
    obtain ⟨i,u,hu,rfl⟩ := live_position cut ht p hp
    obtain ⟨j,v,hv,rfl⟩ := live_position cut ht q hq
    rw [lab i u hu,lab j v hv] at he
    obtain ⟨rfl,hij|hend⟩ := r.collision inj occupied hu hv he
    · rw [hij]
    · rw [hend]; simp [stamp,cut.to_root]
  · intro i s hs d hd
    obtain ⟨e,he,left,right⟩ := cut.covers.edges s hs d hd
    rw [← left,← right,lab i e he.le,lab i (e+1) he]
    exact (r.path i).next _ he

private theorem oriented_cast {S T : Piece} {k : ℕ} (eqn : S = T)
    {f : Placement H.G S k (Permanent k) t} (fo : f.Oriented (H := H) b) :
    (eqn ▸ f : Placement H.G T k (Permanent k) t).Oriented (H := H) b := by cases eqn; exact fo

/-- Glue to the *actual* satellite. Its used core labels are the starts, the
new mark occurs exactly as the shared end, and no other labels coincide. -/
theorem insert_routes [Nonempty (Fin n)] (cut : W.Limb) (ht : 0 < t)
    (f : Placement H.G cut.F.shape W.k (Permanent W.k) t) (fo : f.Oriented (H := H) b)
    (z : Fin n) (fresh : ∀ p, Live cut.F.shape W.k (Permanent W.k) p → f.get p ≠ z)
    (amp : ∀ i : Fin t, Ample H cut.len (routeBudget cut t) (f.get (some i,.core cut.center)) z) :
    W.Occurs H b t := by
  classical
  let x (i : Fin t) := f.get (some i,.core cut.center)
  have live (i : Fin t) := ((cut.live_center (some i,.core cut.center)).mpr ⟨i,rfl⟩).1
  have inj : Function.Injective x := by
    intro i j eqn; exact Option.some.inj (congrArg Prod.fst (f.clean (live i) (live j) eqn))
  let names := (univ : Finset (Option (Fin t))) ×ˢ cut.F.shape.verts W.k
  let X := names.image f.get
  have used (p : Name t) (hp : Live cut.F.shape W.k (Permanent W.k) p) : f.get p ∈ X :=
    mem_image_of_mem _ (mem_product.mpr ⟨mem_univ _,hp.1⟩)
  have room : X.card + t*(cut.len+1) ≤ routeBudget cut t := Nat.add_le_add_right
    (card_image_le.trans (by simp [names])) _
  obtain ⟨r⟩ := fresh_routes x z amp X room
  obtain ⟨g,lab⟩ := place_routes cut ht r inj (fun i => used _ (live i))
  have go : g.Oriented (H := H) b := by
    intro p hp; obtain ⟨i,u,hu,rfl⟩ := live_position cut ht p hp
    rw [lab i u hu,(r.path i).side_pt hu,r.first,stamp_snd,cut.path.side_along b u hu,cut.from_core]
    exact congrArg (turn · u) (fo _ (live i))
  have m : f.Matches g := by
    constructor
    · intro p hp hq; obtain ⟨i,rfl⟩ := (cut.live_center p).mp ⟨hp,hq⟩
      have h := lab i 0 (Nat.zero_le _); rw [cut.from_core,r.first] at h
      exact h.symm
    · intro p hp q hq eqn; obtain ⟨i,u,hu,rfl⟩ := live_position cut ht q hq
      rw [lab i u hu] at eqn
      by_cases h₀ : u = 0
      · subst u; rw [r.first] at eqn; rw [cut.from_core]; exact f.clean hp (live i) eqn
      by_cases hend : u = cut.len
      · subst u; exact (fresh p hp (eqn.trans (r.last i))).elim
      · exact (r.avoid i u (by omega) (by omega) (eqn ▸ used p hp)).elim
  exact (W.occurs_iff H b t).mpr ⟨cut.assemble f g m,oriented_cast cut.union_eq (fo.glue go m)⟩

/-- Call the guard once, avoiding the mark. The port then supplies fresh
alternatives at each of the returned active cores. -/
theorem occurs_at_port [Nonempty (Fin n)] (cut : W.Limb) (ht : 0 < t) {C d : ℕ} {E : Finset (Fin n)}
    (port : Port H cut.len (routeBudget cut t) d C (side W.k b (.core cut.center)) E)
    (anchor : AtGuard cut.F b cut.center t C 1 d H port.anchor) : W.Occurs H b t := by
  classical
  let Fits (k : ℕ) := ∃ f : Placement H.G cut.F.shape k (Permanent k) t, f.Oriented (H := H) b ∧
    (∀ i : Fin t, f.get (some i,.core cut.center) ∈ port.Y) ∧
    ∀ p, Live cut.F.shape k (Permanent k) p → f.get p ≠ port.mark
  have sat : Fits cut.F.k := by
    obtain ⟨f,fo,_,hit,avoid⟩ := anchor port.Y port.neighbors port.many {port.mark} (by simp)
      (by simpa only [mem_singleton] using port.distinct.symm)
    exact ⟨f,fo,hit,fun p hp => by simpa only [mem_singleton] using avoid p hp⟩
  obtain ⟨f,fo,hit,fresh⟩ := (congrArg Fits cut.sameK).mp sat
  exact insert_routes cut ht f fo port.mark fresh (fun i => port.ample _ (hit i))

/-- An interface whose exceptional set can be supplied *after* selection of
this candidate. The neighbour-pool and exception scales are the same `C`. -/
def Caps (cut : W.Limb) (b : Bool) (t d C : ℕ) (H : Host n) : Prop :=
  ∀ E : Finset (Fin n), C*E.card ≤ n → Nonempty
    (Port H cut.len (routeBudget cut t) d C (side W.k b (.core cut.center)) E)

theorem prepared_limb {P B K : ℕ} {out : Goal} (cut : W.Limb) (el : W.Eligible P B)
    (ready : ReadyBelow P B K out W b) (ht : 0 < t) (C : ℕ) :
    ∀ᶠ w : World K in World.large P B K, ¬out w.H → Caps cut b t w.d C w.H → W.Occurs w.H b t := by
  have prep := ready cut.F cut.sameK cut.smaller (cut.inherits el) cut.center cut.center_mem.1 cut.center_mem.2
  filter_upwards [prep t ht C 1 C] with w hw
  intro no caps
  obtain ⟨E,small,good⟩ := hw no
  obtain ⟨port⟩ := caps E small
  apply occurs_at_port cut ht port (good _ port.typical ?_)
  rw [cut.sameK,port.anchor_side]
  have diff : side W.k b (.core cut.center) ≠ side W.k b (.guard cut.center) :=
    side_step (s := .guard cut.center) b Nat.zero_lt_one
  exact (show ∀ a b : Bool, a ≠ b → (!a) = b by decide) _ _ diff

end E571.KillPath
