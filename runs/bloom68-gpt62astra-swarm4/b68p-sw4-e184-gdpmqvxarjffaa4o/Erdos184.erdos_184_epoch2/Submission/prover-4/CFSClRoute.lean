import Submission.CFSClPaths
import Submission.CFSClCounts

/-! # Serving one pair of unsaturated endpoints

Outside the reservoir the connector degree is the endpoint load. Inside the
reservoir an update may overshoot the saturation threshold by one, because a
simple connector has degree at most two.
-/

namespace EG.CFS.ClosureProof

variable {V : Type*} [DecidableEq V]

/-- The outside load is capped at `d`; only interior vertices can overshoot by one. -/
def Capped (B : Finset V) (F : Finset (Sym2 V)) (d : ℕ) : Prop :=
  ∀ z, deg F z ≤ d + (if z ∈ B then 1 else 0)

/-- Everything needed to insert a fresh cycle consisting of guest edges `D` and
connector edges `C`, with `F` the connectors used before this update. -/
structure Extension (E F D C : Finset (Sym2 V)) (X B : Finset V) (r : ℕ) : Prop where
  sub : C ⊆ E
  fresh : Disjoint F C
  hits : cover C B
  size : C.card ≤ r^6 + 1
  degrees : Capped B (F ∪ C) (r^60)
  requests : (∑ z ∈ X \ B, deg (F ∪ C) z) ≤ (∑ z ∈ X \ B, deg F z) + 2
  cycle : Good (D ∪ C)

/-- The connector's contribution to the maximum degree and the total endpoint load. -/
private theorem update_load {F : Finset (Sym2 V)} {X B : Finset V} {d : ℕ} {x y : V} {i : List V}
    (hf : Capped B F d) (hx : x ∈ X \ B) (hy : y ∈ X \ B) (hlx : deg F x < d) (hly : deg F y < d)
    (hi : ∀ z ∈ i, z ∈ B \ heavy B F d) (hn : (line y x i).Nodup) :
    let C := pathEdges (line y x i)
    Capped B (F ∪ C) d ∧ (∑ z ∈ X \ B, deg (F ∪ C) z) ≤ (∑ z ∈ X \ B, deg F z) + 2 := by
  classical
  let C := pathEdges (line y x i)
  change Capped B (F ∪ C) d ∧ _
  have hEnd : deg C x ≤ 1 := deg_line_end hn
  obtain ⟨hHead, hAll⟩ := deg_path_cons y (i ++ [x]) hn
  change deg C y ≤ 1 at hHead
  change ∀ z, deg C z ≤ 2 at hAll
  have hzero {z : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzi : z ∉ i) : deg C z = 0 :=
    deg_path_of_notMem (by simp [line, hzx, hzy, hzi])
  constructor
  · intro z
    have hu := deg_union_le F C z
    rcases eq_or_ne z x with rfl | hzx
    · rw [if_neg (Finset.mem_sdiff.mp hx).2]; omega
    rcases eq_or_ne z y with rfl | hzy
    · rw [if_neg (Finset.mem_sdiff.mp hy).2]; omega
    by_cases hzi : z ∈ i
    · obtain ⟨hzB,hzh⟩ := Finset.mem_sdiff.mp (hi z hzi)
      have hlt : deg F z < d := lt_of_not_ge (fun h ↦ hzh (Finset.mem_filter.mpr ⟨hzB,h⟩))
      rw [if_pos hzB]
      have := hAll z
      omega
    · rw [hzero hzx hzy hzi, Nat.add_zero] at hu
      exact hu.trans (hf z)
  · have hpoint (z : V) (hz : z ∈ X \ B) :
        deg C z ≤ (if z = x then 1 else 0) + (if z = y then 1 else 0) := by
      rcases eq_or_ne z x with rfl | hzx
      · simp only [if_true]; split <;> omega
      rcases eq_or_ne z y with rfl | hzy
      · simp [hzx, hHead]
      have hzi : z ∉ i := fun h ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mp (hi z h)).1
      simp [hzero hzx hzy hzi]
    calc
      _ ≤ ∑ z ∈ X \ B, (deg F z + ((if z = x then 1 else 0) + (if z = y then 1 else 0))) :=
        Finset.sum_le_sum fun z hz ↦ (deg_union_le F C z).trans (Nat.add_le_add_left (hpoint z hz) _)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hx, if_pos hy]

/-- Invoke the router with all previous connectors *and* the direct terminal edge
forbidden. This ensures a nonempty interior even for a single-edge guest. -/
theorem route_guest {E F : Finset (Sym2 V)} {X B : Finset V} {r : ℕ} (hr : 0 < r)
    (hdegRoom : r^60 + 2 ≤ r^70) (hsize : F.card * 2 ≤ r^70 * r^60)
    (router : Router E X B r) (hf : Capped B F (r^60))
    {x y : V} {j : List V} (hg : (line x y j).Nodup) (hout : ∀ z ∈ line x y j, z ∈ X \ B)
    (hlx : deg F x < r^60) (hly : deg F y < r^60) :
    ∃ C : Finset (Sym2 V), Extension E F (pathEdges (line x y j)) C X B r := by
  classical
  let Z := heavy B F (r^60)
  have hzcard : Z.card ≤ r^70 := Nat.le_of_mul_le_mul_right
    ((heavy_le_twice B F (r^60)).trans hsize) (Nat.pow_pos hr)
  have hF' (z : V) : deg (insert s(y,x) F) z ≤ r^70 := by
    apply (deg_insert_le _ _ _).trans (le_trans ?_ hdegRoom)
    have := hf z
    split at this <;> omega
  have hx := hout x (by simp [line])
  have hy := hout y (by simp [line])
  have hxy : x ≠ y := fun h ↦ (List.nodup_cons.mp hg).1 (by simp [h])
  obtain ⟨i, hinside, hlen, hn, hE⟩ := router (insert s(y,x) F) hF' Z hzcard y hy x hx hxy.symm
  have hi (z : V) (hz : z ∈ i) := hinside (List.mem_toFinset.mpr hz)
  have hine : i ≠ [] := by
    rintro rfl
    have he := hE (show s(y,x) ∈ pathEdges (line y x []) by simp [line, pathEdges])
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_insert_self _ _)
  obtain ⟨hc, hsum⟩ := update_load hf hx hy hlx hly hi hn
  refine ⟨pathEdges (line y x i), ⟨hE.trans Finset.sdiff_subset, ?_,
    cover_connector hine (fun z hz ↦ (Finset.mem_sdiff.mp (hi z hz)).1),
    (card_line_le _ _ _).trans (Nat.succ_le_succ hlen), hc, hsum, good_join hg hn hine ?_⟩⟩
  · exact Finset.disjoint_left.mpr fun e he he' ↦ (Finset.mem_sdiff.mp (hE he')).2 (Finset.mem_insert_of_mem he)
  · exact fun z hz hzi ↦ (Finset.mem_sdiff.mp (hout z hz)).2 (Finset.mem_sdiff.mp (hi z hzi)).1

end EG.CFS.ClosureProof
