import Submission.Upper.BatchClassify

/-! # The path-of-hubs rooted template

`h` is the number of links of the hub backbone, hence there are `h+1` hubs.
`a i` is the number of long terminal arms at hub `i`. Every long link has
length `k`; each hub has a separate short root one edge away.
-/

namespace Erdos571.Hub
open SimpleGraph

abbrev Hubs (h : ℕ) := Fin (h+1)
abbrev Term {h : ℕ} (a : Hubs h → ℕ) := Σ i, Fin (a i)
abbrev Link {h : ℕ} (a : Hubs h → ℕ) := Fin h ⊕ Term a
abbrev Root {h : ℕ} (a : Hubs h → ℕ) := Hubs h ⊕ Term a
abbrev Inner {h : ℕ} (a : Hubs h → ℕ) (k : ℕ) := Hubs h ⊕ (Link a × Fin (k-1))
abbrev Role {h : ℕ} (a : Hubs h → ℕ) (k : ℕ) := Root a ⊕ Inner a k

variable {h k : ℕ} {a : Hubs h → ℕ}

abbrev hub (i : Hubs h) : Role a k := .inr (.inl i)
abbrev short (i : Hubs h) : Role a k := .inl (.inl i)
abbrev terminal (t : Term a) : Role a k := .inl (.inr t)
abbrev mid (l : Link a) (j : Fin (k-1)) : Role a k := .inr (.inr (l,j))

/-- Links oriented in increasing backbone order or from hub to terminal. -/
def src : Link a → Hubs h
  | .inl i => i.castSucc
  | .inr t => t.1

def dst : Link a → Role a k
  | .inl i => hub i.succ
  | .inr t => terminal t

/-- For `k>0`, positions zero and `k` are the two ends. -/
def atPos (l : Link a) (j : ℕ) : Role a k :=
  if h0 : j = 0 then hub (src l) else if hj : j < k then mid l ⟨j-1,by omega⟩ else dst l

@[simp] lemma atPos_zero (l : Link a) : atPos (k:=k) l 0 = hub (src l) := by simp [atPos]
@[simp] lemma atPos_end (l : Link a) (hk : 0 < k) : atPos (k:=k) l k = dst l := by simp [atPos,hk.ne']
@[simp] lemma atPos_mid (l : Link a) (j : Fin (k-1)) : atPos l (j.val+1) = mid (k:=k) l j := by
  have hj : j.val+1 < k := by omega
  simp [atPos,hj]

/-- The forward-oriented description is also an exact enumeration of edges. -/
def forward (a : Hubs h → ℕ) (k : ℕ) (x y : Role a k) : Prop :=
  (∃ i, x = hub i ∧ y = short i) ∨
  ∃ (l : Link a) (j : Fin k), x = atPos l j ∧ y = atPos l (j.val+1)

lemma atPos_inj (l : Link a) (_hk : 0 < k) {u v : ℕ} (hu : u ≤ k) (hv : v ≤ k)
    (eq : atPos (k:=k) l u = atPos l v) : u = v := by
  cases l <;> unfold atPos at eq <;> repeat' split at eq
  all_goals simp_all [hub,mid,terminal,src,dst,Fin.ext_iff] <;> omega

def template (a : Hubs h → ℕ) (k : ℕ) : SimpleGraph (Role a k) where
  Adj x y := forward a k x y ∨ forward a k y x
  symm.symm _ _ := Or.symm
  loopless.irrefl x hx := by
    have h' := hx.elim id id
    rcases h' with ⟨i,h1,h2⟩ | ⟨l,j,h1,h2⟩
    · cases h1.symm.trans h2
    · have := atPos_inj l j.pos j.isLt.le j.isLt (h1.symm.trans h2)
      omega

lemma short_adj (i : Hubs h) : (template a k).Adj (hub i) (short i) := Or.inl (Or.inl ⟨i,rfl,rfl⟩)
lemma step_adj (l : Link a) {j : ℕ} (hj : j < k) : (template a k).Adj (atPos l j) (atPos l (j+1)) :=
  Or.inl (Or.inr ⟨l,⟨j,hj⟩,rfl,rfl⟩)

def arm (l : Link a) (hk : 0 < k) : Batch.Segment (template a k) k :=
  .ofSeq (atPos l) (fun _ hu _ hv eq => atPos_inj l hk hu hv eq) (fun _ hj => step_adj l hj)
@[simp] lemma get_arm (l : Link a) (hk : 0 < k) {j : ℕ} (hj : j ≤ k) : (arm l hk).get j = atPos l j :=
  Batch.Segment.get_ofSeq hj

end Erdos571.Hub
