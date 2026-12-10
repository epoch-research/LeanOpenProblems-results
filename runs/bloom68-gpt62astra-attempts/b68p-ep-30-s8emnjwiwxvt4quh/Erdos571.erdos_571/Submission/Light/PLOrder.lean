import Submission.Light.PLGeometry

/-! # Compiling a positional path witness, in either reading direction -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T U : Page} {P : Pin T} {W : Foot T P}

/-- Even full-length tests use only the hub side. At odd and all shorter
lengths no restriction on the endpoint depth is made. -/
structure OrderedWitness (W : Foot T P) where
  ord : Fin (W.f+1) ≃ W.dom
  touch : ∀ s (hs : s<W.f), Touch T (ord ⟨s,by omega⟩) (ord ⟨s+1,by omega⟩)
  short : 3≤W.f
  length : W.f≤T.k
  full : W.f=T.k → T.k%2=0 → (depth T (ord 0))%2=0

def idx (j : ℕ) (rev : Bool) (s : ℕ) : Fin (j+1) := ⟨if rev then j-s else min s j,by split_ifs <;> omega⟩

theorem idx_inj {j : ℕ} {rev : Bool} {a b} (ha : a≤j) (hb : b≤j) (he : idx j rev a=idx j rev b) : a=b := by
  have hh := congrArg Fin.val he; cases rev <;> simp [idx,min_eq_left ha,min_eq_left hb] at hh <;> omega

theorem idx_cover (j : ℕ) (rev : Bool) (v : Fin (j+1)) : ∃ s≤j, idx j rev s=v := by
  have hv := v.isLt; cases rev
  · exact ⟨v.val,by omega,Fin.ext (by simp [idx,min_eq_left (by omega : v.val≤j)])⟩
  · exact ⟨j-v.val,Nat.sub_le ..,Fin.ext (by simp [idx]; omega)⟩

variable (L : OrderedWitness W) (D : Tail T U) {K : ℕ} (w : Host K)

def OrderedWitness.head := flipN (depth T (L.ord 0)) w.b

def OrderedWitness.row (len : D.l=T.k ∨ D.l=T.k+1) : Alignment W.f D.l (L.head w) (flipN (depth T (.hub D.g)) w.b) := by
  have hlen := L.length
  apply Classical.choice; apply align L.short (by rcases len with he|he <;> omega)
  intro he hl; have h := L.full (by rcases len with h|h <;> omega) (by rcases len with h|h <;> omega)
  have hk : T.k%2=0 := by rcases len with h|h <;> omega
  have hg : depth T (.hub D.g)%2=0 := by simp [depth,hubDepth,Nat.mul_mod,hk]
  simp [OrderedWitness.head,flip_mod_two,h,hg]

def OrderedWitness.read {V : Type} (rev : Bool) (p : W.dom→V) (s : ℕ) := p (L.ord (idx W.f rev s))

theorem OrderedWitness.steps {S : Finset (Restr W w)} (A : Backed W w S) (rev : Bool) (x) (hx : x∈S) (s) (hs : s<W.f) :
    w.G.Adj (L.read rev x s) (L.read rev x (s+1)) := by
  cases rev
  · have H := A.edge x hx _ _ (L.touch s hs)
    simpa [OrderedWitness.read,idx,min_eq_left hs.le,min_eq_left (by omega : s+1≤W.f)] using H
  · have H := (A.edge x hx _ _ (L.touch (W.f-(s+1)) (by omega))).symm
    simpa [OrderedWitness.read,idx,show W.f-(s+1)+1=W.f-s by omega] using H

private theorem OrderedWitness.sign {S : Finset (Restr W w)} (A : Backed W w S) (rev : Bool) (x) (hx : x∈S) {s : ℕ} (hs : s≤W.f) :
    w.col (L.read rev x s) = flipN s (if rev then flipN W.f (L.head w) else L.head w) := by
  have h (k) (hk : k≤W.f) : w.col (L.read false x k)=flipN k (L.head w) := by
    induction k with
    | zero =>
      have he : idx W.f false 0=0 := Fin.ext (by simp [idx]); simp [OrderedWitness.read,he,A.shade _ hx,OrderedWitness.head]
    | succ n ih =>
      have e := w.proper (L.steps w A false x hx n (by omega))
      rw [flipN_succ,← ih (by omega)] ; cases h : w.col (L.read false x n) <;> cases h' : w.col (L.read false x (n+1)) <;> simp_all
  cases rev
  · exact h s hs
  · have he : idx W.f true s=idx W.f false (W.f-s) := Fin.ext (by simp [idx])
    change w.col (x (L.ord (idx W.f true s)))=flipN s (flipN W.f (L.head w)); rw [he]
    rw [← flipN_add]; change w.col (L.read false x (W.f-s))=_; rw [h _ (Nat.sub_le ..),flip_mod_two,flip_mod_two (W.f+s)]
    rw [show (W.f-s)%2=(W.f+s)%2 by omega]

/-- All reference combinatorics in PathState now follows from the positional
witness. The only remaining per-core inputs are the two generic walk counts
(PG) and the parity-prescribed segment restoration (PR). -/
theorem OrderedWitness.state {S : Finset (Restr W w)} (A : Backed W w S) (len : D.l=T.k ∨ D.l=T.k+1) (t : ℕ)
    (cont : let row := L.row D w len
      (S.image (suffix W.f row.shift (L.read row.reverse))).card ≤ w.n*(K*w.d)^(W.f-row.shift-1))
    (atPort : let row := L.row D w len
      ∀ z, (slice S (fun x => L.read row.reverse x (row.shift+1)) z).card ≤ (K*w.d)^W.f)
    (restore : let row := L.row D w len
      ∀ x∈S, ∀ F : Finset (Fin w.n), F.card ≤ t*(D.A.card+T.vertices.card)+D.A.card →
        Nonempty (Segment w.G D.l (L.read row.reverse x row.shift) (L.read row.reverse x (W.f-((D.l-W.f-row.shift)%2))) F)) :
    Nonempty (PathState D W t w S) := by
  let row := L.row D w len
  refine ⟨⟨L.head w,row,L.read row.reverse,L.steps w A row.reverse,?_,?_,fun x hx s hs => L.sign w A row.reverse x hx hs,?_,atPort,restore⟩⟩
  · intro x hx s hs i hi h; exact idx_inj hs hi (L.ord.injective (A.inj x hx h))
  · intro x _ y _ h; funext v
    obtain ⟨s,hs,he⟩ := idx_cover W.f row.reverse (L.ord.symm v)
    simpa [OrderedWitness.read,he] using h s hs
  · convert! cont using 1; congr 3; apply Subsingleton.elim

end
end PP.PL
