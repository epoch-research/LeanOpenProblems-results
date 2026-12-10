import Submission.Interfaces
import Submission.KernelPrice

/-! Interfaces and data of the multiscale decomposition. Levels are numbered from
large to small. A later level can use the port groups of every earlier level. -/
namespace EG184

open Finset

structure Scales (l base : ℕ) where
  p : Fin l → ℕ
  low : ∀ i, base ≤ p i
  next : ∀ i j, i.val + 1 = j.val → p i = (p j)^1000
  last : ∀ i, i.val + 1 = l → p i = base

def StageExists : Prop := ∀ b d : ℕ, 64 ≤ b → ∃ (l : ℕ) (s : Scales l b),
  0 < l ∧ ∀ i, i.val = 0 → d ≤ (s.p i)^1000000

def ScaleSep : Prop := ∀ {l b} (s : Scales l b), 64 ≤ b → ∀ i j, i < j → 2*(s.p j)^20 ≤ s.p i

structure Marks (l : ℕ) where
  gr : Fin l → Family
  pool : Fin l → Block
  bad : Fin l → Block
  reserve : Fin l → ES
  out : ℕ → Block

def Marks.U {l} (m : Marks l) (i : Fin l) : Block := (m.gr i).biUnion id
def Marks.Z {l} (m : Marks l) (i : Fin l) : Block := (Iic i).biUnion m.U
def Marks.exc {l} (m : Marks l) (i : Fin l) : Block := (Iic i).biUnion fun j => m.pool j ∪ m.bad j

def Marks.allRes {l} (m : Marks l) : ES := univ.biUnion m.reserve

structure MarkOK {l base} (s : Scales l base) (m : Marks l) (E : ES) (A : Block) : Prop where
  subU : ∀ i, m.U i ⊆ A
  disU : Set.PairwiseDisjoint Set.univ m.U
  disG : ∀ i, (m.gr i : Set Block).PairwiseDisjoint id
  width : ∀ i B, B ∈ m.gr i → B.card = (s.p i)^16
  maximal : ∀ i B, B ⊆ A \ m.Z i → Rich E ((s.p i)^100) B → B.card < (s.p i)^16
  poolSub : ∀ i, m.pool i ⊆ A
  badSub : ∀ i, m.bad i ⊆ A
  poolSize : ∀ i, (m.pool i).card * (s.p i)^60 ≤ A.card
  badSize : ∀ i, (m.bad i).card * (s.p i)^4 ≤ A.card
  reserveSub : ∀ i, m.reserve i ⊆ E
  coverRes : ∀ i, Covers (m.pool i) (m.reserve i)
  sizeRes : ∀ i, (m.reserve i).card ≤ 64*A.card*(s.p i)^20
  directed : ∀ x h, h ∈ m.out x → x ∉ m.out h
  spoke : ∀ i x, x ∈ m.U i → ∀ h ∈ m.out x, h ∈ m.pool i ∧ s(x,h) ∈ m.reserve i
  supply : ∀ i B, B ∈ m.gr i → ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x ∉ m.exc i → y ∉ m.exc i →
    16*(s.p i)^4 ≤ (m.out x ∩ m.out y).card

def MakeMarks : Prop := ∃ b0, ∀ {l b} (s : Scales l b) (E : ES) (A : Block), b0 ≤ b → 64 ≤ b →
  Simple E → verts E ⊆ A → ∃ m : Marks l, MarkOK s m E A

def ThinAt (C : ℕ) : Prop := ∀ (E : ES) (A : Block) (n p : ℕ), Simple E → verts E ⊆ A → A.card ≤ n →
  2 ≤ p → E.card ≤ n*p^1000000 → ∃ R, Strip E R (C*A.card) ∧ R.card ≤ C*n*p

structure Park (l : ℕ) where
  layer : Fin l × Bool → ES
  mouth : Fin l → Block

def Park.all {l} (a : Park l) : ES := univ.biUnion a.layer

structure ParkOK {l b} (s : Scales l b) (m : Marks l) (a : Park l) (E : ES) (A : Block) (C K : ℕ) : Prop where
  strip : Strip (E \ m.allRes) a.all (K*A.card)
  distinct : Set.PairwiseDisjoint Set.univ a.layer
  sizeN : ∀ i, (a.layer (i,false)).card ≤ C*A.card*s.p i
  sizeF : ∀ i, (a.layer (i,true)).card ≤ A.card*s.p i
  nearEnds : ∀ i, verts (a.layer (i,false)) ⊆ m.Z i
  farEnds : ∀ i e, e ∈ a.layer (i,true) → ∃ x ∈ m.Z i, ∃ y ∈ a.mouth i, e = s(x,y)
  mouthSub : ∀ i, a.mouth i ⊆ A
  mouthDis : Set.PairwiseDisjoint Set.univ a.mouth
  sidesDis : ∀ i, Disjoint (m.Z i) (a.mouth i)

def MakePark : Prop := ∀ b C, 64 ≤ b → ThinAt C → ∃ K, ∀ {l} (s : Scales l b) (m : Marks l)
    (E : ES) (A : Block), 0 < l → (∀ i : Fin l, i.val = 0 → E.card ≤ A.card*(s.p i)^1000000) →
    Simple E → verts E ⊆ A → MarkOK s m E A → ∃ a, ParkOK s m a E A C K

abbrev ColorIX {l b} (s : Scales l b) := (i : Fin l) × Fin ((s.p i)^4)

structure Batch {l b} (s : Scales l b) where
  cls : ColorIX s → Finset (Path ℕ)
  defer : Fin l → ES
  cover : Fin l → Block

noncomputable def pathBody (P : Finset (Path ℕ)) : ES := P.biUnion Path.edges

def endsOf (P : Finset (Path ℕ)) : Block := P.biUnion Path.ends

def footOf (P : Finset (Path ℕ)) : Block := P.biUnion (fun z => z.vs.toFinset)

noncomputable def Batch.body {l b} {s : Scales l b} (d : Batch s) (u : ColorIX s) : ES := pathBody (d.cls u)
noncomputable def Batch.allBody {l b} {s : Scales l b} (d : Batch s) : ES := univ.biUnion d.body

def Batch.allDef {l b} {s : Scales l b} (d : Batch s) : ES := univ.biUnion d.defer

structure BatchOK {l b} (s : Scales l b) (m : Marks l) (a : Park l) (d : Batch s) (A : Block) (C : ℕ) : Prop where
  strip : Strip a.all (d.allBody ∪ d.allDef) A.card
  split : Disjoint d.allBody d.allDef
  disB : Set.PairwiseDisjoint Set.univ d.body
  sizeTotal : ∀ i, (∑ j : Fin ((s.p i)^4), (d.cls ⟨i,j⟩).card) ≤ (C+1)*A.card*s.p i
  smallSeg : ∀ u z, z ∈ d.cls u → z.mid.length ≤ 1
  separate : ∀ u, (d.cls u : Set (Path ℕ)).PairwiseDisjoint (fun z => z.vs.toFinset)
  ends : ∀ u, endsOf (d.cls u) ⊆ m.Z u.1
  avoid : ∀ u, Disjoint (footOf (d.cls u)) (m.exc u.1)
  covSub : ∀ i, d.cover i ⊆ A
  covers : ∀ i, Covers (d.cover i) (d.defer i)
  covSize : ∀ i, (d.cover i).card * (s.p i)^3 ≤ (1024*(C+1))*A.card
  defSize : ∀ i, (d.defer i).card ≤ (C+1)*A.card*s.p i

def MakeBatch : Prop := ∀ {l b} (s : Scales l b) (m : Marks l) (a : Park l) (E : ES) (A : Block)
  (C K : ℕ), 64 ≤ b → Simple E → verts E ⊆ A → MarkOK s m E A → ParkOK s m a E A C K →
  ∃ d, BatchOK s m a d A C

def spokeE (L : Finset (ℕ × ℕ)) : ES := L.image fun z => s(z.1,z.2)

/-- Turn a class of disjoint segments into simple cycles using fresh, locally admissible spokes. -/
def LiftClass : Prop := ∀ (P : Finset (Path ℕ)) (labels : Family) (lab : ℕ → Block) (ok : ℕ → Block)
  (t : ℕ), 0 < t → (∀ z ∈ P, z.mid.length ≤ 1) →
  (P : Set (Path ℕ)).PairwiseDisjoint (fun z => z.vs.toFinset) →
  (∀ x ∈ endsOf P, lab x ∈ labels ∧ Disjoint (ok x) (footOf P)) →
  (∀ x ∈ endsOf P, ∀ y ∈ endsOf P, x ≠ y → lab x = lab y → t+2 ≤ (ok x ∩ ok y).card) →
  ∃ L : Finset (ℕ × ℕ), (∀ z ∈ L, z.1 ∈ endsOf P ∧ z.2 ∈ ok z.1) ∧ Set.InjOn Prod.fst (L : Set (ℕ × ℕ)) ∧
    Pay (pathBody P ∪ spokeE L) (5*labels.card + P.card / t)

def RouteBatch : Prop := ∀ {l b} (s : Scales l b) (m : Marks l) (a : Park l) (d : Batch s) (E : ES)
  (A : Block) (C K : ℕ), 64 ≤ b → MarkOK s m E A → ParkOK s m a E A C K → BatchOK s m a d A C →
  ∃ T ⊆ m.allRes, Pay (d.allBody ∪ T) (64*(C+1)*A.card)

end EG184
