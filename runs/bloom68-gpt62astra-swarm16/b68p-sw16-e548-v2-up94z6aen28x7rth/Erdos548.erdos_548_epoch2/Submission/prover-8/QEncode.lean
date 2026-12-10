import Submission.QPort

/-! # Inventory of the rooting's word of skipped blocks and terminating labels -/
noncomputable section
open scoped BigOperators Classical
namespace Queue548
open SimpleGraph
universe u v
variable {A : Type u} {V : Type v} [Fintype A] [Fintype V]
variable {T : SimpleGraph A} {G : SimpleGraph V} {r : A}

def Rooting.skipAt (R : Rooting T r) (s : Arr T G) (z : A) : List V :=
  if h : z ≠ r then s.portList (R.childPort ⟨z,h⟩) else []

theorem Rooting.notAdj_skipAt (R : Rooting T r) (s : Arr T G) (hbad : Bad r s) (z : A) :
    ∀ w ∈ R.skipAt s z, ¬ G.Adj (s.f (R.dad z)) w := by
  by_cases h : z ≠ r
  · simp only [skipAt, dif_pos h]
    simpa only [R.port_owner] using s.portList_notAdj hbad (R.childPort ⟨z,h⟩)
  · simp [skipAt, h]

omit [Fintype A] [Fintype V] in
private theorem mset_flatMap (l : List A) (g : A → List V) :
    (l.flatMap g : Multiset V) = (l.map (fun z => (g z : Multiset V))).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [← Multiset.coe_add, ih]

def Rooting.makeWord (R : Rooting T r) (s : Arr T G) : Word V := by
  refine ⟨s.f r :: ((R.kids.flatMap fun z => R.skipAt s z ++ [s.f z]) ++ s.Z), ?_⟩
  classical
  change (([s.f r] ++ ((R.kids.flatMap fun z => R.skipAt s z ++ [s.f z]) ++ s.Z) : List V) :
    Multiset V) = _
  rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_singleton, mset_flatMap]
  simp_rw [← Multiset.coe_add, Multiset.coe_singleton]
  rw [List.sum_map_add, ← List.sum_toFinset _ R.nodup, ← List.sum_toFinset _ R.nodup]
  have hmem (z : A) : z ∈ R.kids.toFinset ↔ z ≠ r := by simpa only [List.mem_toFinset] using R.mem_kids z
  have hslots : (∑ z ∈ R.kids.toFinset, (R.skipAt s z : Multiset V)) =
      ∑ b : RootPort T, (s.portList b : Multiset V) := by
    rw [Finset.sum_subtype _ hmem, ← (R.childPort.sum_comp fun b => (s.portList b : Multiset V))]
    exact Finset.sum_congr rfl fun z _ => by simp [skipAt, z.property]
  have hset : R.kids.toFinset = Finset.univ.erase r := by ext z; simp [hmem]
  rw [hslots, s.sum_portList, hset, ← s.inv]
  unfold inventory
  rw [← Finset.add_sum_erase (s := Finset.univ) (fun z => ({s.f z} : Multiset V)) (Finset.mem_univ r)]
  ac_rfl

@[simp] theorem Rooting.makeWord_val (R : Rooting T r) (s : Arr T G) :
    (R.makeWord s).val = s.f r :: ((R.kids.flatMap fun z => R.skipAt s z ++ [s.f z]) ++ s.Z) := rfl

/-- Recover the arrangement once its child-indexed blocks, copy labels and final list are recovered. -/
theorem Rooting.arr_ext (R : Rooting T r) {s t : Arr T G} (hf : ∀ z, s.f z = t.f z)
    (hc : ∀ z, z ≠ r → R.skipAt s z = R.skipAt t z) (hZ : s.Z = t.Z) : s = t := by
  have hport (b : RootPort T) : s.portList b = t.portList b := by
    obtain ⟨z, rfl⟩ := R.childPort.surjective b
    simpa only [Rooting.skipAt, dif_pos z.prop] using hc z z.prop
  apply Arr.ext (Copy.ext hf) _ (hport none) hZ
  funext x i; exact hport (some ⟨x,i⟩)

end Queue548
