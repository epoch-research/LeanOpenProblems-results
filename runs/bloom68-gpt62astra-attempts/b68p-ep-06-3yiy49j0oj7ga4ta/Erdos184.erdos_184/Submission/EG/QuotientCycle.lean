import Submission.EG.QuotientMap
import Submission.EG.QuotientBlocks

/-! Lift a single quotient piece. For each cycle edge choose its oriented real edge;
`enter` and `leave` are the ends of these edges at a node. Only a meta node gets a
request. The entire fitted list at that node is its block in the expanded cycle. -/

namespace EG.Quotient

/-- A portal is movable, has the specified colour, and can be charged to an
incident real edge of this task. -/
def Portal (t : Task) (U Q : Finset ℕ) (col : ℕ → Fin 3) (c : Fin 3) (x : ℕ) : Prop :=
  x ∈ U \ Q ∧ col x = c ∧ ∃ z, s(x,z) ∈ t.base

/-- In particular, there is at most one request of each colour per task. -/
structure Certified (t : Task) (U Q : Finset ℕ) (col : ℕ → Fin 3) : Prop where
  sound : t.sound U col
  colors : Function.Injective (fun i : Fin t.req.length => (t.req.get i).color)
  pins : ∀ a ∈ t.req, a.avoid = Q ∧ Portal t U Q col a.color a.src ∧ Portal t U Q col a.color a.dst

/-- A quotient tour with the two real endpoints over each of its nodes. -/
structure Tour (n : ℕ) (π : ℕ → ℕ) (M : Edges ℕ) where
  node : Fin n → ℕ
  simple : Function.Injective node
  long : 3 ≤ n
  enter : Fin n → ℕ
  leave : Fin n → ℕ
  proj_in : ∀ i, π (enter i) = node i
  proj_out : ∀ i, π (leave i) = node i
  edge : ∀ i, s(leave i, enter (finRotate n i)) ∈ M

namespace Tour

variable {n : ℕ} {π : ℕ → ℕ} {M : Edges ℕ}

def base (C : Tour n π M) : Edges ℕ :=
  Finset.univ.image fun i => s(C.leave i, C.enter (finRotate n i))

lemma base_sub (C : Tour n π M) : C.base ⊆ M := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact C.edge i

lemma out_edge (C : Tour n π M) (i : Fin n) : s(C.leave i, C.enter (finRotate n i)) ∈ C.base :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

lemma in_edge (C : Tour n π M) (i : Fin n) : s(C.enter i, C.leave ((finRotate n).symm i)) ∈ C.base := by
  rw [Sym2.eq_swap]; simpa only [Equiv.apply_symm_apply] using C.out_edge ((finRotate n).symm i)

lemma image_base (C : Tour n π M) : C.base.image (Sym2.map π) = cycEdges (List.ofFn C.node) := by
  rw [base, Finset.image_image, node_edges]
  apply Finset.image_congr
  intro i _; simp only [Function.comp_apply, Sym2.map_mk, C.proj_in, C.proj_out]

variable {S U Q : Finset ℕ} {col : ℕ → Fin 3} {N : ℕ}
local notation "ρ" => contract S U Q col
variable (C : Tour n (contract S U Q col) M)

/-- Positions of meta nodes, identified by their incoming real endpoint. -/
abbrev Meta := {i : Fin n // C.enter i ∈ U \ Q}

def ask (i : C.Meta) : Ask := ⟨C.enter i, C.leave i, col (C.enter i), Q⟩

noncomputable def task : Task :=
  ⟨C.base, List.ofFn (fun z => C.ask ((Fintype.equivFin C.Meta).symm z))⟩

noncomputable def slot : C.Meta ≃ Fin C.task.req.length :=
  (Fintype.equivFin C.Meta).trans (finCongr List.length_ofFn.symm)

lemma get_slot (i : C.Meta) : C.task.req.get (C.slot i) = C.ask i := by
  refine (List.get_ofFn (fun z => C.ask ((Fintype.equivFin C.Meta).symm z)) (C.slot i)).trans ?_
  change C.ask ((Fintype.equivFin C.Meta).symm (Fintype.equivFin C.Meta i)) = _
  rw [Equiv.symm_apply_apply]

lemma leave_mem (h : Compressible S U Q col M N) (i : C.Meta) :
    C.leave i ∈ U \ Q ∧ col (C.leave i) = col (C.enter i) := by
  apply (contract_eq_tag (h.onS _ _ (C.edge i)).1).mp
  exact ((C.proj_out i).trans (C.proj_in i).symm).trans (if_pos i.property)

lemma ordinary (h : Compressible S U Q col M N) {i : Fin n} (hi : C.enter i ∉ U \ Q) :
    C.enter i = C.leave i :=
  (ordinary_fiber (h.onS _ _ (C.base_sub (C.in_edge i))).1 hi
    ((C.proj_in i).trans (C.proj_out i).symm)).2

private lemma ask_inj : Function.Injective (fun i : C.Meta => (C.ask i).color) := by
  intro i j he
  apply Subtype.ext; apply C.simple
  rw [← C.proj_in i, ← C.proj_in j]
  rw [contract, if_pos i.property, contract, if_pos j.property]
  exact congrArg (tag S) he

private lemma fits_fiber (i : C.Meta) {p : List ℕ}
    (hf : (C.ask i).Fits U col p) : ∀ x ∈ p, ρ x = C.node i := by
  intro x hx
  by_cases hs : x = C.enter i
  · exact hs ▸ C.proj_in i
  by_cases hd : x = C.leave i
  · exact hd ▸ C.proj_out i
  have hu : x ∈ U := hf.2.2.2.1 (List.mem_toFinset.mpr hx)
  have hc : col x = col (C.enter i) ∧ x ∉ Q := hf.2.2.2.2 x hx hs hd
  rw [← C.proj_in i, contract, if_pos (Finset.mem_sdiff.mpr ⟨hu,hc.2⟩), contract, if_pos i.property]
  exact congrArg (tag S) hc.1

/-- Ordinary nodes stay singletons. A meta node contributes its entire fitted
route, including its two portals (which need not be different). -/
private noncomputable def block (p : Fin C.task.req.length → List ℕ) (i : Fin n) : List ℕ :=
  if hi : C.enter i ∈ U \ Q then p (C.slot ⟨i,hi⟩) else [C.enter i]

private lemma result_blocks (p : Fin C.task.req.length → List ℕ) :
    C.task.result p = C.base ∪ Finset.univ.biUnion (fun i => pathEdges (C.block p i)) := by
  unfold Task.result; congr 1
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := C.slot.surjective j
    exact ⟨i, by simpa only [block, dif_pos i.property] using hj⟩
  · rintro ⟨i,hi⟩
    by_cases hm : C.enter i ∈ U \ Q
    · exact ⟨C.slot ⟨i,hm⟩, by simpa only [block, dif_pos hm] using hi⟩
    · simp [block, hm, pathEdges] at hi

lemma sound (h : Compressible S U Q col M N) : C.task.sound U col := by
  intro p hp _ _
  have fit (i : C.Meta) : (C.ask i).Fits U col (p (C.slot i)) := C.get_slot i ▸ hp (C.slot i)
  have spec (i : Fin n) : (C.block p i).head? = some (C.enter i) ∧
      (C.block p i).getLast? = some (C.leave i) ∧ (C.block p i).Nodup ∧
      ∀ x ∈ C.block p i, ρ x = C.node i := by
    by_cases hi : C.enter i ∈ U \ Q
    · rw [block, dif_pos hi]
      let j : C.Meta := ⟨i,hi⟩
      exact ⟨(fit j).2.1, (fit j).2.2.1, (fit j).1, C.fits_fiber j (fit j)⟩
    · rw [block, dif_neg hi]
      refine ⟨rfl, congrArg some (C.ordinary h hi), by simp, ?_⟩
      intro x hx; exact List.mem_singleton.mp hx ▸ C.proj_in i
  rw [C.result_blocks]
  exact piece_of_blocks C.long C.simple (C.block p) C.enter C.leave (fun i => (spec i).1)
    (fun i => (spec i).2.1) (fun i => (spec i).2.2.1) (fun i => (spec i).2.2.2)

lemma certified (h : Compressible S U Q col M N) : Certified C.task U Q col := by
  refine ⟨C.sound h, ?_, ?_⟩
  · intro j k hjk
    obtain ⟨i,rfl⟩ := C.slot.surjective j
    obtain ⟨i',rfl⟩ := C.slot.surjective k
    dsimp only at hjk
    rw [C.get_slot, C.get_slot] at hjk
    exact congrArg C.slot (C.ask_inj hjk)
  · intro a ha
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨i,rfl⟩ := C.slot.surjective j
    rw [C.get_slot]
    exact ⟨rfl, ⟨i.property, rfl, _, C.in_edge i⟩,
      ⟨(C.leave_mem h i).1, (C.leave_mem h i).2, _, C.out_edge i⟩⟩

end Tour

variable {S U Q : Finset ℕ} {col : ℕ → Fin 3} {M : Edges ℕ} {N : ℕ}
local notation "π" => contract S U Q col

private lemma lift_cycle (h : Compressible S U Q col M N) {l : List ℕ} (hn : l.Nodup)
    (hl : 3 ≤ l.length) (hp : cycEdges l ⊆ edges S U Q col M) :
    ∃ t, t.base = pull S U Q col M (cycEdges l) ∧ Certified t U Q col := by
  let v := l.get
  let r := finRotate l.length
  have hcyc : cycEdges l = Finset.univ.image (fun i => s(v i,v (r i))) :=
    (congrArg cycEdges (List.ofFn_get l).symm).trans (node_edges v)
  have lifted (i) := lift_edge (hp (hcyc ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  choose x y he hx hy using lifted
  let C : Tour l.length π M := {
    node := v, simple := List.nodup_iff_injective_get.mp hn, long := hl
    enter := fun i => y (r.symm i), leave := x
    proj_in := fun i => by simpa only [Equiv.apply_symm_apply] using hy (r.symm i)
    proj_out := hx
    edge := fun i => by change s(x i, y (r.symm (r i))) ∈ M; simpa only [Equiv.symm_apply_apply] using he i }
  have himg : C.base.image (Sym2.map π) = cycEdges l := by
    rw [C.image_base, show C.node = l.get from rfl, List.ofFn_get]
  refine ⟨C.task, ?_, C.certified h⟩
  change C.base = _; rw [← himg, pull_image h C.base_sub]

/-- The base is the full pullback of the given piece, including in the
singleton case, where the task has precisely one real edge and no requests. -/
lemma lift_piece (h : Compressible S U Q col M N) {P : Edges ℕ} (hP : Piece P)
    (hp : P ⊆ edges S U Q col M) :
    ∃ t : Task, t.base = pull S U Q col M P ∧ Certified t U Q col := by
  rcases hP with ⟨u,v,_,rfl⟩ | ⟨l,hn,hl,rfl⟩
  · obtain ⟨x,y,he,hx,hy⟩ := lift_edge (hp (Finset.mem_singleton_self s(u,v)))
    let t : Task := ⟨{s(x,y)}, []⟩
    have hb : t.base ⊆ M := Finset.singleton_subset_iff.mpr he
    have himg : t.base.image (Sym2.map π) = {s(u,v)} := by
      simp only [t, Finset.image_singleton, Sym2.map_mk, hx, hy]
    refine ⟨t, ?_, ?_⟩
    · rw [← himg, pull_image h hb]
    · refine ⟨?_, ?_, ?_⟩
      · intro p _ _ _; exact Or.inl ⟨x,y,(h.onS _ _ he).2.2, by simp [Task.result, t]⟩
      · intro i; exact Fin.elim0 i
      · simp [t]
  · exact lift_cycle h hn hl hp

end EG.Quotient
