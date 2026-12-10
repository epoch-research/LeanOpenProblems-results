import Submission.R970.ForcedRoute12

/-! # The global structural reader and literal rectangular boxes
`Shape` only reads the complete word of mesh IDs. The scale in the slot certificate
is existential, not recomputed from the (perturbable) previous actual primes.
-/
namespace MarkedBox12
open Finset Real Forced12
open scoped Classical
noncomputable section

def ids (η : ℝ) (u : List ℕ) := u.map (idx η)

/-- This ID refers to a whole productive mesh cell, inside the closed requested band. -/
def Slot (s : ℕ) (η Y : ℝ) (i j : ℕ) : Prop :=
  Good η j ∧ bot s i*Y ≤ left η j ∧ left η j+η ≤ top s i*Y

/-- A pattern at a candidate position, written on the three contiguous pieces of the
complete ID word. Subsequent vertices may share frozen IDs with one another. -/
structure Shape (s : ℕ) (η lo hi : ℝ) (a j c : List ℕ) : Prop where
  size : j.length = s+1
  ordered : j.Pairwise (· < ·)
  prior : ∀ i∈a, ∀ k∈j, i<k
  later : ∀ i∈j, ∀ k∈c, i<k
  geometry : ∃ Y, lo ≤ Y ∧ Y ≤ hi ∧ 0<Y ∧ (∀ i (h : i<j.length), Slot s η Y i j[i]) ∧
    ∃ g h t, c=g::h::t ∧ Slot s η Y (s+1) g ∧ Slot s η Y (s+2) h

def At (s : ℕ) (η lo hi : ℝ) (v : List ℕ) (k : ℕ) : Prop :=
  ∃ a j c, v = a++(j++c) ∧ k = a.length ∧ Shape s η lo hi a j c

/-- The default for an unmarked word is immaterial. On marked words this is the least
position, even if the successful flow path was originally marked somewhere else. -/
def first (s : ℕ) (η lo hi : ℝ) (v : List ℕ) : ℕ :=
  if h : ∃ k, At s η lo hi v k then Nat.find h else 0

lemma first_spec {s η lo hi v} (h : ∃ k, At s η lo hi v k) : At s η lo hi v (first s η lo hi v) := by
  simp only [first,dif_pos h]; exact Nat.find_spec h
lemma first_le {s η lo hi v k} (hk : At s η lo hi v k) : first s η lo hi v ≤ k := by
  have h := Exists.intro k hk; simp only [first,dif_pos h]; exact Nat.find_min' h hk

structure Tag where
  pre : List ℕ
  axes : List ℕ
  post : List ℕ
  deriving DecidableEq

def slice (s k : ℕ) (v : List ℕ) := (v.drop k).take (s+1)
def cutTag (s : ℕ) (η : ℝ) (k : ℕ) (v : List ℕ) : Tag :=
  ⟨v.take k,ids η (slice s k v),(v.drop k).drop (s+1)⟩
def tag (s : ℕ) (η lo hi : ℝ) (v : List ℕ) := cutTag s η (first s η lo hi (ids η v)) v

def Tag.lower (T : Tag) (u : List ℕ) := T.pre ++ (u++T.post)
def Tag.m (T : Tag) := T.pre.prod*T.post.prod
def Tag.parent (T : Tag) (P : ℕ) (u : List ℕ) := T.m*P*u.prod
lemma Tag.prod_word (T : Tag) (P : ℕ) (u : List ℕ) : (T.lower u++[P]).prod=T.parent P u := by
  simp [Tag.lower,Tag.parent,Tag.m,List.prod_append]; ring

def grid (η : ℝ) : List ℕ → Finset (List ℕ)
  | [] => {[]}
  | j::js => LowerFlow12.consUnion (cell η j) (fun _ => grid η js)

/-- Exact Cartesian product: independent coordinates, no additional pair/path mask. -/
theorem mem_grid {η : ℝ} (hη : 0<η) {j u : List ℕ} :
    u ∈ grid η j ↔ (∀ p∈u, p.Prime) ∧ ids η u = j := by
  induction j generalizing u with
  | nil => cases u <;> simp [grid,ids]
  | cons k ks ih => cases u with
    | nil => simp [grid,ids]
    | cons p u => simp only [grid,LowerFlow12.cons_mem_consUnion,mem_cell hη,ih,ids,List.map_cons,
        List.cons.injEq,List.forall_mem_cons]; tauto

lemma cutTag_parts (s : ℕ) (η : ℝ) (k : ℕ) (v : List ℕ) :
    (cutTag s η k v).lower (slice s k v) = v := by simp [Tag.lower,cutTag,slice]

lemma parts_ids (η : ℝ) (v : List ℕ) (s k : ℕ) {a j c : List ℕ}
    (hw : ids η v = a++(j++c)) (hk : k=a.length) (hn : j.length=s+1) :
    ids η (v.take k)=a ∧ ids η (slice s k v)=j ∧ ids η ((v.drop k).drop (s+1))=c := by
  subst k; simpa only [ids,slice,List.map_take,List.map_drop,hw,← hn,List.take_left,List.drop_left] using
    (show (ids η v).take a.length = a ∧ ((ids η v).drop a.length).take (s+1)=j ∧
       ((ids η v).drop a.length).drop (s+1)=c by rw [hw,← hn]; simp)

lemma tag_shape {s η lo hi v} (hm : ∃ k, At s η lo hi (ids η v) k) :
    let T := tag s η lo hi v
    Shape s η lo hi (ids η T.pre) T.axes (ids η T.post) := by
  obtain ⟨a,j,c,he,hk,hS⟩ := first_spec hm
  obtain ⟨ha,hj,hc⟩ := parts_ids η v s _ he hk hS.size
  simpa only [tag,cutTag,ha,hj,hc] using hS

/-- Replacing any number of marked vertices never moves the marker. Recovers the same
frozen primes AND IDs, not merely the same numeric start index. -/
theorem tag_replay {s η lo hi v} (hm : ∃k, At s η lo hi (ids η v) k) {u : List ℕ}
    (hu : ids η u = (tag s η lo hi v).axes) :
    tag s η lo hi ((tag s η lo hi v).lower u) = tag s η lo hi v := by
  let k := first s η lo hi (ids η v)
  let a := v.take k
  let c := (v.drop k).drop (s+1)
  let j := ids η (slice s k v)
  have hsh := tag_shape hm
  change ids η u = j at hu
  have hn : u.length=s+1 := (by simpa [ids] using congrArg List.length hu : u.length=j.length) |>.trans hsh.size
  have hlen : a.length=k := by
    obtain ⟨a',j',c',he,hk',_⟩ := first_spec hm
    have hle : k ≤ v.length := by
      change first s η lo hi (ids η v) ≤ _; rw [hk']; have := congrArg List.length he; simp [ids] at this; omega
    exact List.length_take_of_le hle
  have keyeq : ids η (a++(u++c)) = ids η v := by
    calc _ = ids η a ++ (j++ids η c) := by simp only [ids,List.map_append] at *; rw [hu]
         _ = ids η ((cutTag s η k v).lower (slice s k v)) := by simp [a,c,j,ids,Tag.lower,cutTag]
         _ = _ := by rw [cutTag_parts]
  change cutTag s η (first s η lo hi (ids η (a++(u++c)))) (a++(u++c)) = ⟨a,j,c⟩
  rw [keyeq]; change cutTag s η k (a++(u++c)) = _
  simp only [cutTag,slice,← hlen,List.take_left,List.drop_left,← hn,hu]

end
end MarkedBox12
