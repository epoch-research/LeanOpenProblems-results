import Submission.EGGlobalDefs

/-! # From local cost and rotation bounds to a linear decomposition cost

The induction charges a heavy cycle to the drop in a degree potential. When there
is no heavy cycle, it charges a one-sided piece to vertices that the piece retires.
-/

namespace EG

variable {V : Type*} [DecidableEq V]

private theorem mem_verts_iff {E : Finset (Sym2 V)} {v : V} :
    v ∈ verts E ↔ ∃ e ∈ E, v ∈ e := by
  simp [verts]

private theorem verts_mono {A E : Finset (Sym2 V)} (h : A ⊆ E) : verts A ⊆ verts E := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_verts_iff.mp hv
  exact mem_verts_iff.mpr ⟨e, h he, hve⟩

private theorem deg_mono {A E : Finset (Sym2 V)} (h : A ⊆ E) (v : V) :
    deg A v ≤ deg E v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

private theorem deg_sdiff_lt {P E : Finset (Sym2 V)} (h : P ⊆ E) {v : V} (hv : v ∈ verts P) :
    deg (E \ P) v < deg E v := by
  obtain ⟨e, he, hve⟩ := mem_verts_iff.mp hv
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _ Finset.sdiff_subset)).mpr
  refine ⟨e, Finset.mem_filter.mpr ⟨h he, hve⟩, ?_⟩
  exact fun he' ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp he').1).2 he

/-- The vertex summand of the potential. -/
private noncomputable def part (d : ℕ) : ℝ := (d : ℝ) / ((d : ℝ) + 1)

private noncomputable def potential (E : Finset (Sym2 V)) : ℝ :=
  ∑ v ∈ verts E, part (deg E v)

private theorem part_nonneg (d : ℕ) : 0 ≤ part d := by unfold part; positivity

private theorem part_le_one (d : ℕ) : part d ≤ 1 := by
  unfold part
  apply (div_le_one (by positivity)).mpr
  linarith

private theorem part_mono {a b : ℕ} (h : a ≤ b) : part a ≤ part b := by
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  unfold part
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

/-- Losing even one incident edge releases the full vertex weight at the old degree `b`. -/
private theorem part_drop {a b : ℕ} (h : a < b) :
    1 / ((b : ℝ) + 1)^2 ≤ part b - part a := by
  have hab : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt h
  have ha : 0 < (a : ℝ) + 1 := by positivity
  have hb : 0 < (b : ℝ) + 1 := by positivity
  calc
    _ ≤ 1 / (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
      apply one_div_le_one_div_of_le (mul_pos ha hb)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by linarith) hb.le
    _ ≤ ((b : ℝ) - a) / (((a : ℝ) + 1) * ((b : ℝ) + 1)) :=
      div_le_div_of_nonneg_right (by linarith) (mul_pos ha hb).le
    _ = part b - part a := by
      unfold part
      field_simp [ha.ne', hb.ne']
      ring

private theorem potential_nonneg (E : Finset (Sym2 V)) : 0 ≤ potential E :=
  Finset.sum_nonneg fun _ _ ↦ part_nonneg _

private theorem potential_le_card (E : Finset (Sym2 V)) : potential E ≤ (verts E).card := by
  calc
    _ ≤ ∑ _v ∈ verts E, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ part_le_one _
    _ = _ := by simp

private theorem potential_le_extended {A E : Finset (Sym2 V)} (h : A ⊆ E) :
    potential A ≤ ∑ v ∈ verts E, part (deg A v) :=
  Finset.sum_le_sum_of_subset_of_nonneg (verts_mono h) fun _ _ _ ↦ part_nonneg _

private theorem potential_mono {A E : Finset (Sym2 V)} (h : A ⊆ E) :
    potential A ≤ potential E :=
  (potential_le_extended h).trans (Finset.sum_le_sum fun v _ ↦ part_mono (deg_mono h v))

/-- Every vertex before the last vertex of a path is incident to a path edge. -/
private theorem mem_verts_path_append (z : V) {l : List V} {v : V} (hv : v ∈ l) :
    v ∈ verts (pathEdges (l ++ [z])) := by
  match l with
  | [] => simp at hv
  | [a] =>
    obtain rfl : v = a := by simpa using hv
    exact mem_verts_iff.mpr ⟨s(v, z), by simp [pathEdges], Sym2.mem_mk_left _ _⟩
  | a :: b :: t =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact mem_verts_iff.mpr ⟨s(v, b), by simp [pathEdges], Sym2.mem_mk_left _ _⟩
    · exact verts_mono (Finset.subset_insert _ _) (mem_verts_path_append z hv)

private theorem cycle_verts (l : List V) : l.toFinset ⊆ verts (cycEdges l) := by
  intro v hv
  have hv' := List.mem_toFinset.mp hv
  cases l with
  | nil => simp at hv'
  | cons a t => simpa [cycEdges] using mem_verts_path_append a hv'

/-- Remove one good piece, paying for it entirely with the potential. -/
private theorem heavy_piece {E : Finset (Sym2 V)} (hw : ¬Light E) :
    ∃ P ⊆ E, P.Nonempty ∧ (cost P : ℝ) + potential (E \ P) ≤ potential E := by
  unfold Light at hw
  push Not at hw
  obtain ⟨l, hn, hl, hsub, hwt⟩ := hw
  let P := cycEdges l
  have hcy : l.toFinset ⊆ verts P := cycle_verts l
  have hlne : l.toFinset.Nonempty := by
    cases l with
    | nil => simp at hl
    | cons a t => exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩
  obtain ⟨v, hv⟩ := hlne
  obtain ⟨e, he, _⟩ := mem_verts_iff.mp (hcy hv)
  refine ⟨P, hsub, ⟨e, he⟩, ?_⟩
  have hc : (cost P : ℝ) ≤ 1 := by
    exact_mod_cast cost_le_one_of_good (E := P) (Or.inr ⟨l, hn, hl, rfl⟩)
  have hsum : ∑ v ∈ l.toFinset, vwt E v ≤
      ∑ v ∈ verts E, (part (deg E v) - part (deg (E \ P) v)) := by
    calc
      _ ≤ ∑ v ∈ l.toFinset, (part (deg E v) - part (deg (E \ P) v)) :=
        Finset.sum_le_sum fun v hv ↦ part_drop (deg_sdiff_lt hsub (hcy hv))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hcy.trans (verts_mono hsub))
        fun v _ _ ↦ sub_nonneg.mpr (part_mono (deg_mono Finset.sdiff_subset v))
  rw [Finset.sum_sub_distrib] at hsum
  change _ ≤ potential E - _ at hsum
  have hext := potential_le_extended (A := E \ P) (E := E) Finset.sdiff_subset
  linarith

/-- Summing `4 ≤ |S| * w(v)` over the low-degree vertices shows that at least
half of `S` satisfies the degree threshold. No division by `|S|` is needed. -/
private theorem exists_high {E : Finset (Sym2 V)} {S : Finset V}
    (hw : ∑ v ∈ S, vwt E v ≤ 2) :
    ∃ H ⊆ S, S.card ≤ 2 * H.card ∧ ∀ v ∈ H, S.card ≤ 4 * (deg E v + 1)^2 := by
  let H := S.filter (fun v ↦ S.card ≤ 4 * (deg E v + 1)^2)
  let L := S \ H
  have hHS : H ⊆ S := Finset.filter_subset _ _
  have hlow (v : V) (hv : v ∈ L) : (4 : ℝ) ≤ (S.card : ℝ) * vwt E v := by
    obtain ⟨hvS, hvH⟩ := Finset.mem_sdiff.mp hv
    have ht : 4 * (deg E v + 1)^2 ≤ S.card := le_of_lt (lt_of_not_ge
      (fun h ↦ hvH (Finset.mem_filter.mpr ⟨hvS, h⟩)))
    rw [vwt, ← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast ht
  have hsum : (L.card : ℝ) * 4 ≤ (S.card : ℝ) * 2 := by
    calc
      _ = ∑ _v ∈ L, (4 : ℝ) := by simp
      _ ≤ ∑ v ∈ L, (S.card : ℝ) * vwt E v := Finset.sum_le_sum hlow
      _ ≤ ∑ v ∈ S, (S.card : ℝ) * vwt E v :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ ↦ by
          unfold vwt; positivity
      _ = (S.card : ℝ) * ∑ v ∈ S, vwt E v := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
  have hL : 2 * L.card ≤ S.card := by
    exact_mod_cast (show 2 * (L.card : ℝ) ≤ S.card by linarith)
  have hcard : L.card + H.card = S.card := Finset.card_sdiff_add_card_eq_card hHS
  exact ⟨H, hHS, by omega, fun _ hv ↦ (Finset.mem_filter.mp hv).2⟩

/-- The piece which retires `H`: take every edge touching `H`. -/
private noncomputable def incident (E : Finset (Sym2 V)) (H : Finset V) :=
  E.filter (fun e ↦ ∃ x ∈ H, x ∈ e)

private theorem incident_deg (E : Finset (Sym2 V)) {H : Finset V} {v : V} (hv : v ∈ H) :
    deg (incident E H) v = deg E v := by
  apply congrArg Finset.card
  ext e
  simp only [incident, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨he, hve⟩ ↦ ⟨⟨he, v, hv, hve⟩, hve⟩⟩

private theorem incident_verts (E : Finset (Sym2 V)) {H S : Finset V} (hHS : H ⊆ S) :
    verts (incident E H) ⊆ ball E S := by
  classical
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_verts_iff.mp hv
  obtain ⟨heE, x, hx, hxe⟩ := Finset.mem_filter.mp he
  by_cases h : x = v
  · exact Finset.mem_union_left _ (h ▸ hHS hx)
  · apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨mem_verts_iff.mpr ⟨e, heE, hve⟩, x, hHS hx, ?_⟩
    change s(x, v) ∈ E
    rwa [← (Sym2.mem_and_mem_iff h).mp ⟨hxe, hve⟩]

private theorem retired {E : Finset (Sym2 V)} {H : Finset V} (hH : H ⊆ verts E) :
    H.card + (verts (E \ incident E H)).card ≤ (verts E).card := by
  have hsub : verts (E \ incident E H) ⊆ verts E \ H := by
    intro v hv
    refine Finset.mem_sdiff.mpr ⟨verts_mono Finset.sdiff_subset hv, fun hvH ↦ ?_⟩
    obtain ⟨e, he, hve⟩ := mem_verts_iff.mp hv
    obtain ⟨heE, hne⟩ := Finset.mem_sdiff.mp he
    exact hne (Finset.mem_filter.mpr ⟨heE, v, hvH, hve⟩)
  have := Finset.card_le_card hsub
  have := Finset.card_sdiff_add_card_eq_card hH
  omega

omit [DecidableEq V] in
private theorem simple_of_subset {A E : Finset (Sym2 V)} (h : A ⊆ E) (hs : simple E) :
    simple A := fun v hv ↦ hs v (h hv)

section Amortization

variable {C : ℕ}
variable (hC : ∀ (E : Finset (Sym2 V)) (S : Finset V), simple E → cover E S →
  (∀ v ∈ S, (verts E).card ≤ 64 * (deg E v + 1)^2) → cost E ≤ C * (verts E).card)

include hC in
/-- In the light case, the one-sided estimate pays for the piece using only the
linear vertex allowance of the retired vertices. -/
private theorem light_piece (hr : RotationLaw V) {E : Finset (Sym2 V)}
    (hs : simple E) (hne : E.Nonempty) (hw : Light E) :
    ∃ P ⊆ E, P.Nonempty ∧
      cost P + (8*C+10) * (verts (E \ P)).card ≤ (8*C+10) * (verts E).card := by
  obtain ⟨S, hSne, hSV, hball, hwt⟩ := hr E hs hne hw
  obtain ⟨H, hHS, hhalf, hhigh⟩ := exists_high hwt
  let P := incident E H
  have hPE : P ⊆ E := Finset.filter_subset _ _
  have hret : H.card + (verts (E \ P)).card ≤ (verts E).card := retired (hHS.trans hSV)
  have hsize : (verts P).card ≤ 4*S.card :=
    (Finset.card_le_card (incident_verts E hHS)).trans hball
  have hHne : H.Nonempty := Finset.card_pos.mp (by have := hSne.card_pos; omega)
  obtain ⟨v, hv⟩ := hHne
  obtain ⟨e, he, hve⟩ := mem_verts_iff.mp (hSV (hHS hv))
  refine ⟨P, hPE, ⟨e, Finset.mem_filter.mpr ⟨he, v, hv, hve⟩⟩, ?_⟩
  have hcov : cover P H := fun _ he ↦ (Finset.mem_filter.mp he).2
  have hd (v : V) (hv : v ∈ H) : (verts P).card ≤ 64 * (deg P v + 1)^2 := by
    have hdeg : deg P v = deg E v := incident_deg E hv
    rw [hdeg]
    have := hhigh v hv
    omega
  have hcost : cost P ≤ (8*C+10) * H.card := calc
    cost P ≤ C * (verts P).card := hC P H (simple_of_subset hPE hs) hcov hd
    _ ≤ C * (4 * (2 * H.card)) := Nat.mul_le_mul_left _ (by omega)
    _ = (8*C) * H.card := by ring
    _ ≤ (8*C+10) * H.card := Nat.mul_le_mul_right _ (by omega)
  calc
    _ ≤ (8*C+10) * H.card + (8*C+10) * (verts (E \ P)).card := Nat.add_le_add_right hcost _
    _ = (8*C+10) * (H.card + (verts (E \ P)).card) := (Nat.mul_add ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hret

include hC in
/-- Strong induction on the number of edges. The support and the potential are
both taken in the current graph, not in a fixed ambient vertex set. -/
private theorem bound_with_potential (hr : RotationLaw V) :
    ∀ E : Finset (Sym2 V), simple E → (cost E : ℝ) ≤
      potential E + ((8*C+10 : ℕ) : ℝ) * (verts E).card := by
  let K : ℕ := 8*C+10
  change ∀ E : Finset (Sym2 V), simple E →
    (cost E : ℝ) ≤ potential E + (K : ℝ) * (verts E).card
  apply Finset.strongInduction
  intro E ih hs
  rcases E.eq_empty_or_nonempty with rfl | hne
  · apply le_trans (b := (0 : ℝ)) _ (add_nonneg (potential_nonneg _) (by positivity))
    exact_mod_cast (show cost (∅ : Finset (Sym2 V)) ≤ 0 by simpa using cost_le_card (∅ : Finset (Sym2 V)))
  have recur (P : Finset (Sym2 V)) (hP : P ⊆ E) (hn : P.Nonempty) :
      (cost E : ℝ) ≤ potential (E \ P) + (K : ℝ) * (verts (E \ P)).card + cost P := by
    have hsplit : cost E ≤ cost (E \ P) + cost P := by
      simpa only [Finset.sdiff_union_of_subset hP] using
        cost_union_le (E := E \ P) (F := P) Finset.sdiff_disjoint
    have hrec := ih (E \ P) (Finset.sdiff_ssubset hP hn) (simple_of_subset Finset.sdiff_subset hs)
    calc
      _ ≤ (cost (E \ P) : ℝ) + cost P := by exact_mod_cast hsplit
      _ ≤ _ := add_le_add hrec le_rfl
  by_cases hlight : Light E
  · obtain ⟨P, hP, hn, hc⟩ := light_piece hC hr hs hne hlight
    have hcharge : (cost P : ℝ) + (K : ℝ) * (verts (E \ P)).card ≤ (K : ℝ) * (verts E).card := by
      exact_mod_cast hc
    have hp := potential_mono (A := E \ P) (E := E) Finset.sdiff_subset
    linarith only [recur P hP hn, hcharge, hp]
  · obtain ⟨P, hP, hn, hp⟩ := heavy_piece hlight
    have hcard : (K : ℝ) * (verts (E \ P)).card ≤ (K : ℝ) * (verts E).card := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_le_card (verts_mono (A := E \ P) (E := E) Finset.sdiff_subset)
    linarith only [recur P hP hn, hcard, hp]

end Amortization

/-- A one-sided linear cost bound and the rotation law imply a linear cost bound
on every simple finite edge set. -/
theorem linear_of_local (hl : OneSided V) (hr : RotationLaw V) :
    ∃ C : ℕ, ∀ E : Finset (Sym2 V), simple E → cost E ≤ C * (verts E).card := by
  obtain ⟨C, hC⟩ := hl
  let K : ℕ := 8*C+10
  refine ⟨K+1, fun E hs ↦ ?_⟩
  have h : (cost E : ℝ) ≤ potential E + (K : ℝ) * (verts E).card :=
    bound_with_potential hC hr E hs
  have h' : (cost E : ℝ) ≤ ((K : ℝ) + 1) * (verts E).card := by
    linarith only [h, potential_le_card E]
  exact_mod_cast h'

end EG
