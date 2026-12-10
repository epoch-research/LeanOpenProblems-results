import FormalConjecturesUtil

/-!
# A dense bipartite base of subset labels

Each side is a copy of the Boolean lattice on forty bits. An edge adds a single
previously absent bit. Its data are the bit to add and a mask on the other
thirty-nine bits, so the counts do not require enumerating a power set.
-/

namespace Levels97

abbrev Mask := Finset (Fin 40)
abbrev Edge := Fin 40 × Finset (Fin 39)

def src (e : Edge) : Mask := e.2.map e.1.succAboveEmb
def dst (e : Edge) : Mask := insert e.1 (src e)

theorem notMem_src (e : Edge) : e.1 ∉ src e := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
  exact Fin.succAbove_ne e.1 i hi

@[simp] theorem dst_eq (e : Edge) : dst e = insert e.1 (src e) := rfl

/-- One recovers the added bit as the unique element of `dst e \ src e`. -/
theorem src_dst_injective : Function.Injective (fun e : Edge => (src e, dst e)) := by
  rintro ⟨i,S⟩ ⟨j,T⟩ h
  have hs := congrArg Prod.fst h
  have hd := congrArg Prod.snd h
  change src (i,S) = src (j,T) at hs
  change insert i (src (i,S)) = insert j (src (j,T)) at hd
  have hij : i = j := by
    have hi : i ∈ insert j (src (j,T)) := hd ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_insert.mp hi).resolve_right (hs ▸ notMem_src (i,S))
  subst j
  exact Prod.ext rfl (Finset.map_injective i.succAboveEmb hs)

/-- The parameterization includes every allowed one-bit extension. -/
theorem edge_for (S : Mask) (i : Fin 40) (hi : i ∉ S) :
    ∃ e : Edge, e.1 = i ∧ src e = S ∧ dst e = insert i S := by
  let D := (Finset.univ : Finset (Fin 39)).filter fun j => i.succAbove j ∈ S
  have hS : src (i, D) = S := by
    ext k
    constructor
    · intro hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
      exact (Finset.mem_filter.mp hj).2
    · intro hk
      have hn : k ≠ i := by rintro rfl; exact hi hk
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hn
      exact Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hj] using hk⟩, hj⟩
  exact ⟨(i, D), rfl, hS, congrArg (insert i) hS⟩

theorem card_mask : Fintype.card Mask = 2^40 := by
  simp only [Mask, Fintype.card_finset, Fintype.card_fin]

theorem card_edge : Fintype.card Edge = 40 * 2^39 := by
  simp only [Edge, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]

theorem density : 8 * (Fintype.card Mask + Fintype.card Mask) < Fintype.card Edge := by
  rw [card_mask, card_edge]
  norm_num

theorem box_density : 6 * (Fintype.card Mask + Fintype.card Mask) < Fintype.card Edge := by
  have h := density
  omega

noncomputable section

/-- The decimal place values of the forty bits. -/
def t (i : Fin 40) : ℝ := 10 ^ (i : ℕ)
def x (S : Mask) : ℝ := ∑ i ∈ S, t i
def q (S : Mask) : ℝ := ∑ i ∈ S, t i ^ 2
def fA (S : Mask) : ℝ := -(q S) / 4
def fB (S : Mask) : ℝ := q S / 4

theorem t_pos (i : Fin 40) : 0 < t i := by
  unfold t
  positivity

theorem edge_dx (e : Edge) : x (dst e) - x (src e) = t e.1 := by
  simp [dst, x, notMem_src]

theorem edge_dx_pos (e : Edge) : 0 < x (dst e) - x (src e) := by
  rw [edge_dx]
  exact t_pos _

theorem edge_eq (e : Edge) :
    4 * (fA (src e) + fB (dst e)) = (x (dst e) - x (src e))^2 := by
  rw [edge_dx]
  simp only [fA, fB, dst, q, Finset.sum_insert (notMem_src e)]
  ring

/-- A mask strictly below the `i`th place has at most one ninth of its weight. -/
private theorem low_mask {U : Mask} {i : Fin 40} (h : ∀ j ∈ U, j < i) :
    9 * x U ≤ t i := by
  have hsub : U.map Fin.valEmbedding ⊆ Finset.range (i : ℕ) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hn
    exact Finset.mem_range.mpr (h j hj)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (10 : ℝ)^n) hsub
    (fun _ _ _ => by positivity)
  simp only [Finset.sum_map, Fin.valEmbedding_apply] at hle
  have hg := geom_sum_mul (10 : ℝ) (i : ℕ)
  unfold x t
  linarith

private theorem x_nonneg (U : Mask) : 0 ≤ x U :=
  Finset.sum_nonneg fun i _ => (t_pos i).le

private theorem q_nonneg (U : Mask) : 0 ≤ q U :=
  Finset.sum_nonneg fun i _ => sq_nonneg (t i)

private theorem q_le_sq (U : Mask) : q U ≤ (x U)^2 :=
  Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => (t_pos i).le

/-- The dominant differing bit is on the `S` side. Cancel the intersection:
`P = S \ T` has weight at least that bit, whereas `Q = T \ S` has at most a
ninth as much. Their quadratic weights both belong to `[0, (x P)^2]`. -/
private theorem sepQ_of_colex {S T : Mask} (h : toColex T < toColex S) :
    |q S - q T| < 2 * (x S - x T)^2 := by
  obtain ⟨i, hiS, hiT, hi⟩ := Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mp h
  let P := S \ T
  let Q := T \ S
  have hP : t i ≤ x P := Finset.single_le_sum (fun j _ => (t_pos j).le)
    (show i ∈ P from Finset.mem_sdiff.mpr ⟨hiS, hiT⟩)
  have hQ : 9 * x Q ≤ t i := low_mask fun j hj =>
    hi j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
  have hp : 0 < x P := (t_pos i).trans_le hP
  have hqp : x Q ≤ x P := by linarith [x_nonneg Q]
  have hsqp : (x Q)^2 ≤ (x P)^2 := (sq_le_sq₀ (x_nonneg _) hp.le).mpr hqp
  have hq : |q P - q Q| ≤ (x P)^2 := abs_le.mpr
    ⟨by linarith [q_nonneg P, q_le_sq Q], by linarith [q_nonneg Q, q_le_sq P]⟩
  have hd : 3 * x P / 4 < x P - x Q := by linarith
  have hd2 := (sq_lt_sq₀ (show 0 ≤ 3 * x P / 4 by positivity) (sub_nonneg.mpr hqp)).mpr hd
  have hr : |q P - q Q| < 2 * (x P - x Q)^2 := by nlinarith only [hq, hd2, sq_nonneg (x P)]
  have hx : x P - x Q = x S - x T := Finset.sum_sdiff_sub_sum_sdiff
  have hy : q P - q Q = q S - q T := Finset.sum_sdiff_sub_sum_sdiff
  rwa [hx, hy] at hr

theorem sepQ {S T : Mask} (h : S ≠ T) : |q S - q T| < 2 * (x S - x T)^2 := by
  rcases lt_or_gt_of_ne (toColex.injective.ne h) with hlt | hgt
  · rw [abs_sub_comm, sub_sq_comm]
    exact sepQ_of_colex hlt
  · exact sepQ_of_colex hgt

theorem sepB {S T : Mask} (h : S ≠ T) : 2 * |fB S - fB T| < (x S - x T)^2 := by
  simp only [fB, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [sepQ h]

theorem sepA {S T : Mask} (h : S ≠ T) : 2 * |fA S - fA T| < (x S - x T)^2 := by
  have hneg : fA S - fA T = -(fB S - fB T) := by unfold fA fB; ring
  rw [hneg, abs_neg]
  exact sepB h

end
end Levels97
