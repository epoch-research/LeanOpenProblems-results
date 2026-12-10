import Submission.Signals

/-! The named port, frame and occupied-label interfaces used in tile insertion. -/
namespace E571.KillTile
open Filter Finset SimpleGraph Chain Chain.Word Chain.Piece Abundance
noncomputable section

variable {W : Word} {l h n d t : ℕ} {b : Bool} {H : Host n}
abbrev TV (W : Word) (l h : ℕ) := (W.tile l h).Vertex W.k
abbrev Row (W : Word) (l h n : ℕ) := TV W l h → Fin n
abbrev paint (W : Word) (b : Bool) (l h : ℕ) (v : TV W l h) := side W.k b v.val
abbrev outside (W : Word) (l h : ℕ) := W.leftSat l ∪ W.rightSat h
abbrev Pl (H : Host n) (W : Word) (S : Piece) (q : ℕ) := Placement H.G S W.k (Permanent W.k) q

/-- A total named observation position. Missing exits use a harmless
in-frame vertex; they never make a satellite request. -/
def pen (ok : W.Valid l h) (e : End) : TV W l h :=
  if ex : W.Exits l h e then ⟨W.penult l h e,by
    have hs := W.exposed_link ok e ex; have hk := W.hk
    cases e <;> apply link_mem.mpr <;> exact ⟨hs,by omega,by omega⟩⟩
  else ⟨.guard l,guard_mem.mpr (mem_panel_guard.mpr ⟨le_rfl,ok.2.1⟩)⟩

lemma pen_val (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) :
    (pen ok e).val = W.penult l h e := by simp [pen,ex]

lemma pen_frame (ok : W.Valid l h) (e : End) : (pen ok e).val ∉ W.active l h := by
  intro ha; obtain ⟨e',_,hh⟩ := W.active_iff_port.mp ha
  unfold pen at hh; split at hh <;> cases e <;> cases hh

lemma active_core (e : End) (ex : W.Exits l h e) : Role.core (port l h e) ∈ W.active l h :=
  W.active_iff_port.mpr ⟨e,ex,rfl⟩

def tip (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) : TV W l h :=
  ⟨.core (port l h e),W.active_mem_tile ok (active_core e ex)⟩

lemma tip_neighbor (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) :
    (W.testGraph l h).Adj (pen ok e) (tip ok e ex) := by
  change Step _ _ (pen ok e).val (.core _) ∨ Step _ _ (.core _) (pen ok e).val
  rw [pen_val ok e ex]; exact (W.port_edge ok e ex).symm

lemma tip_live (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) (i : Fin t) :
    Live (W.sat l h e) W.k (Permanent W.k) (some i,.core (port l h e)) :=
  ((W.live_port ok e _).mpr ⟨ex,i,rfl⟩).2

lemma tip_live_out (ok : W.Valid l h) (e : End) (ex : W.Exits l h e) (i : Fin t) :
    Live (outside W l h) W.k (Permanent W.k) (some i,.core (port l h e)) := by
  apply live_union.mpr; cases e
  · exact Or.inl (tip_live ok .left ex i)
  · exact Or.inr (tip_live ok .right ex i)

lemma perm_frame {x : Role} (hp : Permanent W.k x) : x ∉ W.active l h := by
  intro ha; obtain ⟨_,_,rfl⟩ := W.active_iff_port.mp ha; exact hp

/-- An upper bound independent of the host (including at power zero). -/
def capacity (S : Piece) (k q : ℕ) := (q+1)*(S.verts k).card

def used {S : Piece} {q : ℕ} (f : Pl H W S q) : Finset (Fin n) :=
  (((univ : Finset (Option (Fin q))) ×ˢ S.verts W.k).filter (Live S W.k (Permanent W.k))).image f.get

lemma mem_used {S : Piece} {q : ℕ} (f : Pl H W S q) (x : Fin n) :
    x ∈ used f ↔ ∃ p, Live S W.k (Permanent W.k) p ∧ f.get p = x := by
  classical
  constructor
  · rintro hx; obtain ⟨p,hp,hh⟩ := mem_image.mp hx; exact ⟨p,(mem_filter.mp hp).2,hh⟩
  · rintro ⟨p,hp,rfl⟩; apply mem_image_of_mem; exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hp.1⟩,hp⟩

lemma card_used {S : Piece} {q : ℕ} (f : Pl H W S q) : (used f).card ≤ capacity S W.k q := by
  classical
  exact card_image_le.trans ((card_filter_le ..).trans (by simp [capacity]))

lemma live_select {S : Piece} {q : ℕ} (e : Fin t ↪ Fin q) {p : Name t} (hp : Live S W.k (Permanent W.k) p) :
    Live S W.k (Permanent W.k) (p.1.map e,p.2) := ⟨hp.1,by simpa using hp.2⟩

lemma empty_sat (e : End) (no : ¬W.Exits l h e) : W.sat l h e = ∅ := by
  cases e <;> apply standalone_empty <;> exact Nat.le_of_not_gt no

def emptyPl [Nonempty (Fin n)] {S : Piece} (hs : S = ∅) (q : ℕ) : Pl H W S q where
  get _ := Classical.arbitrary _
  clean := by intro p hp; exact (notMem_empty _ (by simpa only [hs,verts_empty] using hp.1)).elim
  edge := by intro i s hm; exact (notMem_empty _ (hs ▸ hm)).elim

lemma not_live_empty {S : Piece} (hs : S = ∅) (p : Name t) : ¬Live S W.k (Permanent W.k) p :=
  fun hp => notMem_empty _ (by simpa only [hs,verts_empty] using hp.1)

open scoped Classical in
/-- `AtGuard`, expressed on the native satellite piece (no casts during gluing). -/
def Request (W : Word) (b : Bool) (l h : ℕ) (e : End) (q den budget d : ℕ) (H : Host n) (v : Fin n) :=
  ∀ Y : Finset (Fin n), Y ⊆ H.G.neighborFinset v → d ≤ den * Y.card →
    ∀ X : Finset (Fin n), X.card ≤ budget → v ∉ X →
    ∃ f : Pl H W (W.sat l h e) q, f.Oriented (H := H) b ∧
      f.get (none,.guard (port l h e)) = v ∧ (∀ i : Fin q, f.get (some i,.core (port l h e)) ∈ Y) ∧
      ∀ p, Live (W.sat l h e) W.k (Permanent W.k) p → f.get p ∉ X

lemma eventual_request {P B K : ℕ} {out : Goal} (ok : W.Valid l h) (el : W.Eligible P B)
    (ready : ReadyBelow P B K out W b) (e : End) (q : ℕ) (hq : 0 < q) (den budget loss : ℕ) :
    ∀ᶠ w : World K in World.large P B K, ¬out w.H → ∃ E : Finset (Fin w.n), loss*E.card ≤ w.n ∧
      ∀ _ : W.Exits l h e, ∀ v ∉ E, w.H.side v = side W.k b (W.penult l h e) →
        Request W b l h e q den budget w.d w.H v := by
  classical
  by_cases ex : W.Exits l h e
  · let F := W.satellite ok e ex
    have hh := W.satellite_center ok e ex
    have pr := ready F (W.satellite_k ..) (W.satellite_smaller ..) (W.satellite_eligible el ..) _ hh.1 hh.2
    filter_upwards [pr q hq den budget loss] with w hw
    intro no; obtain ⟨E,hE,prop⟩ := hw no
    refine ⟨E,hE,fun _ v hv hs Y hY dy X sx vx => ?_⟩
    have hside : w.H.side v = side F.k b (.guard (port l h e)) :=
      hs.trans (by rw [show F.k = W.k from W.satellite_k ..]; exact W.penult_guard_side ok e ex b)
    obtain ⟨f,fo,fg,fy,fx⟩ := prop v hv hside Y hY dy X sx vx
    cases e <;> exact ⟨f,fo,fg,fy,fx⟩
  · exact Filter.Eventually.of_forall fun w _ => ⟨∅,by simp,fun he => (ex he).elim⟩

end
end E571.KillTile
