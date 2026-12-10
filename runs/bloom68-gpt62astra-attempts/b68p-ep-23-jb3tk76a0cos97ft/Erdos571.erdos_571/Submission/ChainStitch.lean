import Submission.ChainForest
import Submission.ChainPower

/-! # Inserting fresh cap middles between two actual forest copies -/
namespace E571.Chain.Layout
open SimpleGraph Finset Piece Erdos571Clean
noncomputable section
variable {k t : ℕ} (L : Layout k) (S : Piece)

/-- Parallel requests, if any, retain their own slice and strand identities. -/
abbrev Requests (t : ℕ) := Fin t × ↥(L.caps S)

namespace Requests
variable {S L} (p : L.Requests S t)
abbrev strand := p.2.val.1
abbrev start := p.2.val.2

theorem mem : p.strand ∈ S := (L.mem_caps.mp p.2.property).1
theorem isCap : L.Cap p.strand p.start := (L.mem_caps.mp p.2.property).2

def atPos (n : ℕ) (hn : n ≤ p.strand.len k) : U S k t := rootSlice (S.roots k (Permanent k)) p.1 (pos p.strand p.mem n hn)

@[simp] theorem atPos_name (n : ℕ) (hn) : name (p.atPos n hn) = stamp (Permanent k) p.1 (p.strand.point k n) := name_slice ..

def left : U S k t := p.atPos p.start (by rw [long_len p.isCap.1]; have := p.isCap.2.1; omega)
def mid : U S k t := p.atPos (p.start+1) (by rw [long_len p.isCap.1]; have := p.isCap.2.1; omega)
def right : U S k t := p.atPos (p.start+2) ((long_len p.isCap.1) ▸ p.isCap.2.1)

/-- A request endpoint can be used directly as an end role of its forest. -/
abbrev classOf (v : U S k t) := L.group (name v).2

open scoped Classical in
def leftEnd : ↥(L.forestVerts S t (L.group (name p.left).2)) :=
  ⟨p.left,mem_filter.mpr ⟨mem_univ _,by simpa only [left,atPos_name,stamp_snd] using (L.cap_middle p.isCap).2.1,rfl⟩⟩

open scoped Classical in
def rightEnd : ↥(L.forestVerts S t (L.group (name p.right).2)) :=
  ⟨p.right,mem_filter.mpr ⟨mem_univ _,by simpa only [right,atPos_name,stamp_snd] using (L.cap_middle p.isCap).2.2,rfl⟩⟩

theorem crosses : L.group (name p.left).2 ≠ L.group (name p.right).2 := by
  simpa only [left,right,atPos_name,stamp_snd] using L.cap_group p.isCap

theorem ends_seen : side k L.base (name p.left).2 = L.seen ∧ side k L.base (name p.right).2 = L.seen := by
  simpa only [left,right,atPos_name,stamp_snd] using L.cap_side p.isCap

theorem deleted : L.Middle (name p.mid).2 := by simpa only [mid,atPos_name,stamp_snd] using (L.cap_middle p.isCap).1

end Requests

variable {S L}

theorem request_mid_inj : Function.Injective (Requests.mid (S := S) (L := L) (t := t)) := by
  intro p q eqn
  have he := congrArg name eqn
  simp only [Requests.mid,Requests.atPos_name] at he
  obtain ⟨h₁,h₂,h₃⟩ := L.middle_unique p.isCap q.isCap he
  exact Prod.ext h₁ (Subtype.ext (Sigma.ext h₂ (heq_of_eq h₃)))

theorem deleted_iff_request {v : U S k t} : L.Middle (name v).2 ↔ ∃ p : L.Requests S t, p.mid = v := by
  constructor
  · intro h; obtain ⟨i,s,hs,a,ha,he⟩ := (L.middle_iff v).mp h
    let p : L.Requests S t := (i,⟨⟨s,a⟩,L.mem_caps.mpr ⟨hs,ha⟩⟩)
    exact ⟨p,name_injective ((p.atPos_name ..).trans he)⟩
  · rintro ⟨p,rfl⟩; exact p.deleted

/-- Injectivity hypotheses involve just the disjoint forest copies and the
new distinct middle labels. Adjacency hypotheses ask only for *two* host
edges per request, between labels of the actual indicated forest vertices. -/
structure Stitch {V : Type*} (G : SimpleGraph V) (L : Layout k) (S : Piece) (t : ℕ) where
  forestCopy : ∀ b, (L.forest S t b).Copy G
  apart : ∀ {a b}, a ≠ b → ∀ x y, forestCopy a x ≠ forestCopy b y
  middles : L.Requests S t ↪ V
  fresh : ∀ p b x, middles p ≠ forestCopy b x
  cap : ∀ p : L.Requests S t, G.Adj (forestCopy _ p.leftEnd) (middles p) ∧ G.Adj (middles p) (forestCopy _ p.rightEnd)

namespace Stitch
variable {V : Type*} {G : SimpleGraph V} (F : Stitch G L S t)

open scoped Classical in
private def surviving (v : U S k t) (hv : ¬L.Middle (name v).2) : ↥(L.forestVerts S t (L.group (name v).2)) :=
  ⟨v,mem_filter.mpr ⟨mem_univ _,hv,rfl⟩⟩

open scoped Classical in
noncomputable def render (v : U S k t) : V := if h : L.Middle (name v).2 then
  F.middles (deleted_iff_request.mp h).choose else F.forestCopy _ (surviving v h)

theorem render_mid (p : L.Requests S t) : F.render p.mid = F.middles p := by
  rw [render,dif_pos p.deleted]; congr 1
  exact request_mid_inj (deleted_iff_request.mp p.deleted).choose_spec

theorem render_survivor {v : U S k t} (h : ¬L.Middle (name v).2) : F.render v = F.forestCopy _ (surviving v h) := dif_neg h

/-- For either class this is the given labelled copy, with no choice of
reordering of the roles. -/
theorem render_forest (b : Bool) (v : ↥(L.forestVerts S t b)) : F.render v.val = F.forestCopy b v := by
  classical
  rcases v with ⟨v,hv⟩; obtain ⟨hn,hb⟩ := (mem_filter.mp hv).2
  subst b; rw [F.render_survivor hn]; rfl

theorem injective : Function.Injective F.render := by
  classical
  intro v w he
  by_cases hv : L.Middle (name v).2 <;> by_cases hw : L.Middle (name w).2
  · obtain ⟨p,rfl⟩ := deleted_iff_request.mp hv; obtain ⟨q,rfl⟩ := deleted_iff_request.mp hw
    rw [F.render_mid,F.render_mid] at he; exact congrArg Requests.mid (F.middles.injective he)
  · obtain ⟨p,rfl⟩ := deleted_iff_request.mp hv; rw [F.render_mid,F.render_survivor hw] at he; exact (F.fresh _ _ _ he).elim
  · obtain ⟨q,rfl⟩ := deleted_iff_request.mp hw; rw [F.render_mid,F.render_survivor hv] at he; exact (F.fresh _ _ _ he.symm).elim
  · rw [F.render_survivor hv,F.render_survivor hw] at he
    by_cases hh : L.group (name v).2 = L.group (name w).2
    · let w' : ↥(L.forestVerts S t (L.group (name v).2)) := ⟨w,mem_filter.mpr ⟨mem_univ _,hw,hh.symm⟩⟩
      have hh' := F.render_forest _ w'
      rw [F.render_survivor hw] at hh'
      exact congrArg Subtype.val ((F.forestCopy _).injective (he.trans hh'))
    · exact (F.apart hh _ _ he).elim

theorem retained {v w : U S k t} (h : (L.residual S t).Adj v w) : G.Adj (F.render v) (F.render w) := by
  obtain ⟨b,hv,hw⟩ := L.retained_in_one_forest h
  let v' : ↥(L.forestVerts S t b) := ⟨v,hv⟩; let w' : ↥(L.forestVerts S t b) := ⟨w,hw⟩
  rw [F.render_forest b v',F.render_forest b w']; exact (F.forestCopy b).toHom.map_adj (show (L.forest S t b).Adj v' w' from h)

noncomputable def toCopy : (S.Power k (Permanent k) t).Copy G where
  toHom := ⟨F.render,by
    rintro _ _ ⟨i,v,w,h,rfl,rfl⟩
    suffices step : ∀ v w : S.Vertex k, Step S k v.val w.val → G.Adj (F.render (rootSlice _ i v)) (F.render (rootSlice _ i w)) by
      rcases h with ha|ha; exacts [step _ _ ha,(step _ _ ha).symm]
    intro v w h; obtain ⟨s,hs,d,hd,hv,hw⟩ := h
    rcases L.split_step hd with keep|⟨a,hc,he⟩
    · apply F.retained; apply Or.inl
      exact ⟨i,s,hs,d,hd,keep,(congrArg (stamp _ i) hv).trans (name_slice ..).symm,(congrArg (stamp _ i) hw).trans (name_slice ..).symm⟩
    · let p : L.Requests S t := (i,⟨⟨s,a⟩,L.mem_caps.mpr ⟨hs,hc⟩⟩)
      have hh := F.cap p
      rw [← F.render_forest _ p.leftEnd,← F.render_forest _ p.rightEnd,← F.render_mid] at hh
      rcases he with he|he <;> subst d
      · exact (show p.left = rootSlice _ i v from congrArg (rootSlice _ i) (Subtype.ext hv)) ▸
          (show p.mid = rootSlice _ i w from congrArg (rootSlice _ i) (Subtype.ext hw)) ▸ hh.1
      · exact (show p.mid = rootSlice _ i v from congrArg (rootSlice _ i) (Subtype.ext hv)) ▸
          (show p.right = rootSlice _ i w from congrArg (rootSlice _ i) (Subtype.ext hw)) ▸ hh.2⟩
  injective' := F.injective

/-- In a named bipartite host the restored middle is automatically on the
correct side, because one of its cap edges is present. -/
theorem oriented {n : ℕ} {H : Host n} (F : Stitch H.G L S t)
    (align : ∀ b (v : ↥(L.forestVerts S t b)), H.side (F.forestCopy b v) = side k L.base (name v.val).2) :
    ∀ v, H.side (F.toCopy v) = side k L.base (rootForget v).val := by
  intro v; change H.side (F.render v) = _; rw [← name_snd]
  by_cases hv : L.Middle (name v).2
  · obtain ⟨p,rfl⟩ := deleted_iff_request.mp hv; rw [F.render_mid]
    have h₁ := H.apart (F.cap p).1
    rw [align _ p.leftEnd] at h₁
    have h₂ : side k L.base (name p.left).2 ≠ side k L.base (name p.mid).2 := by
      simp only [Requests.left,Requests.mid,Requests.atPos_name,stamp_snd]
      exact side_step L.base (by rw [long_len p.isCap.1]; have := p.isCap.2.1; omega)
    exact (show ∀ x y z : Bool, x ≠ y → x ≠ z → y = z by decide) _ _ _ h₁ h₂
  · rw [F.render_survivor hv]; exact align _ _

end Stitch
end
end E571.Chain.Layout
