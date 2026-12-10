import Submission.RoutingDefs

/-! Fixed witnesses, clean columns, and the uniform cost of avoiding a set. -/
namespace Erdos713.Routing.BankProof
open Finset
set_option backward.isDefEq.respectTransparency false

/-- One local routing problem, with `m` witnesses required per leaky edge. -/
structure Env (W : Type*) (m : ℕ) where
  H : SimpleGraph W
  x : W
  T : Finset W

namespace Env
variable {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ} (D : Env W m)

noncomputable abbrev N := Nbh D.H D.x
noncomputable abbrev Q := leaky D.H (fun _ ↦ D.T) m D.x
abbrev Rel (a b : W) := (a,b) ∈ D.Q
noncomputable def common (a b : W) := (Nbh D.H a ∩ Nbh D.H b) \ D.T

lemma rel_iff {a b : W} : D.Rel a b ↔ (a ∈ D.N ∧ b ∈ D.N) ∧ a ≠ b ∧ m ≤ (D.common a b).card := by
  cases Subsingleton.elim ‹DecidableEq W› (Classical.decEq W)
  classical simp [Rel, leaky, common]

/-- A single choice for each ordered edge, used consistently throughout the proof. -/
noncomputable def wit (a b : W) : Finset W :=
  if h : m ≤ (D.common a b).card then (exists_subset_card_eq h).choose else ∅

lemma wit_spec {a b : W} (h : D.Rel a b) :
    D.wit a b ⊆ D.common a b ∧ (D.wit a b).card = m := by
  have h' := (D.rel_iff.mp h).2.2
  simpa only [wit, dif_pos h'] using (exists_subset_card_eq h').choose_spec

lemma wit_mem {a b z : W} (h : D.Rel a b) (hz : z ∈ D.wit a b) :
    D.H.Adj a z ∧ D.H.Adj b z ∧ z ∉ D.T := by
  obtain ⟨hab, hT⟩ := mem_sdiff.mp ((D.wit_spec h).1 hz)
  exact ⟨mem_Nbh.mp (mem_inter.mp hab).1, mem_Nbh.mp (mem_inter.mp hab).2, hT⟩

/-- Endpoints that could equal a forbidden vertex or use a forbidden witness. -/
noncomputable def hazard (Z : Finset W) :=
  Z ∪ (Z \ D.T).biUnion (fun z ↦ D.N ∩ Nbh D.H z)

lemma subset_hazard (Z : Finset W) : Z ⊆ D.hazard Z := subset_union_left

lemma disjoint_wit_of_left {a b : W} {Z : Finset W} (h : D.Rel a b) (ha : a ∉ D.hazard Z) :
    Disjoint (D.wit a b) Z := by
  apply disjoint_left.mpr
  intro z hz hZ
  obtain ⟨hadj, -, hT⟩ := D.wit_mem h hz
  exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z, mem_sdiff.mpr ⟨hZ, hT⟩,
    mem_inter.mpr ⟨(D.rel_iff.mp h).1.1, mem_Nbh.mpr hadj.symm⟩⟩))

lemma disjoint_wit_of_right {a b : W} {Z : Finset W} (h : D.Rel a b) (hb : b ∉ D.hazard Z) :
    Disjoint (D.wit a b) Z := by
  apply disjoint_left.mpr
  intro z hz hZ
  obtain ⟨-, hadj, hT⟩ := D.wit_mem h hz
  exact hb (mem_union_right _ (mem_biUnion.mpr ⟨z, mem_sdiff.mpr ⟨hZ, hT⟩,
    mem_inter.mpr ⟨(D.rel_iff.mp h).1.2, mem_Nbh.mpr hadj.symm⟩⟩))

/-- The loss estimate uses just `q ≤ d` and a lower bound on `q` independent of `d`. -/
lemma hazard_small {q d : ℕ} (hq : 0 < q) (hd : q ≤ d)
    (hcap : ∀ z ∉ D.T, q * (D.N ∩ Nbh D.H z).card ≤ d)
    (Z : Finset W) (C : ℕ) (hC : 2 * Z.card * C ≤ q) : C * (D.hazard Z).card ≤ d := by
  have hu := card_biUnion_le_card_mul (Z \ D.T) (fun z ↦ D.N ∩ Nbh D.H z) (d / q)
    (fun z hz ↦ (Nat.le_div_iff_mul_le hq).mpr (by simpa [mul_comm] using hcap z (mem_sdiff.mp hz).2))
  have h1 : (D.hazard Z).card ≤ Z.card + Z.card * (d / q) :=
    (card_union_le ..).trans (Nat.add_le_add_left (hu.trans (Nat.mul_le_mul_right _ (card_le_card sdiff_subset))) _)
  have h2 : q * (D.hazard Z).card ≤ 2 * Z.card * d := calc
    _ ≤ q * (Z.card + Z.card * (d / q)) := Nat.mul_le_mul_left _ h1
    _ = Z.card * q + Z.card * (q * (d / q)) := by ring
    _ ≤ Z.card * d + Z.card * d := Nat.add_le_add (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ (Nat.mul_div_le ..))
    _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left (c := q) _ hq
  calc
    q * (C * (D.hazard Z).card) = C * (q * (D.hazard Z).card) := by ac_rfl
    _ ≤ C * (2 * Z.card * d) := Nat.mul_le_mul_left _ h2
    _ = (2 * Z.card * C) * d := by ac_rfl
    _ ≤ q * d := Nat.mul_le_mul_right _ hC

/-- A row and the witnesses from this row to column `b`. -/
noncomputable def rowBlock (a b : W) := insert a (D.wit a b)

/-- All the column-specific vertices (no rows). -/
noncomputable def payload (S : Finset W) (b : W) := insert b (S.biUnion (fun a ↦ D.wit a b))

/-- Cleanness inside a column. Across columns it will be enough to separate payloads. -/
structure Column (S : Finset W) (b : W) : Prop where
  edge : ∀ a ∈ S, D.Rel a b
  sep : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → Disjoint (D.rowBlock a b) (D.rowBlock a' b)

lemma empty_column (b : W) : D.Column ∅ b := ⟨by simp, by simp⟩

lemma Column.insert {S : Finset W} {a b : W} (col : D.Column S b) (hr : D.Rel a b)
    (ha : a ∉ D.hazard (S.biUnion (fun v ↦ D.rowBlock v b))) :
    a ∉ S ∧ D.Column (insert a S) b := by
  let F := S.biUnion (fun v ↦ D.rowBlock v b)
  have haF : a ∉ F := fun h ↦ ha (D.subset_hazard _ h)
  have hblock : Disjoint (D.rowBlock a b) F := disjoint_insert_left.mpr ⟨haF, D.disjoint_wit_of_left hr ha⟩
  have hsub {v : W} (hv : v ∈ S) : D.rowBlock v b ⊆ F := fun _ hz ↦ mem_biUnion.mpr ⟨v,hv,hz⟩
  refine ⟨fun h ↦ haF (hsub h (mem_insert_self ..)), ⟨?_, ?_⟩⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hr
    · exact col.edge v hv
  · intro u hu v hv huv
    rcases mem_insert.mp hu with hua | huS
    · subst u
      rcases mem_insert.mp hv with hva | hvS
      · exact (huv hva.symm).elim
      · exact hblock.mono_right (hsub hvS)
    · rcases mem_insert.mp hv with hva | hvS
      · subst v; exact (hblock.mono_right (hsub huS)).symm
      · exact col.sep u huS v hvS huv

lemma Column.card_blocks {S : Finset W} {b : W} (col : D.Column S b) :
    (S.biUnion (fun a ↦ D.rowBlock a b)).card ≤ S.card * (m+1) :=
  card_biUnion_le_card_mul _ _ _ fun a ha ↦ (card_insert_le ..).trans_eq (by rw [(D.wit_spec (col.edge a ha)).2])

lemma Column.card_payload {S : Finset W} {b : W} (col : D.Column S b) :
    (D.payload S b).card ≤ S.card * m + 1 := by
  apply (card_insert_le ..).trans (Nat.add_le_add_right _ 1)
  exact card_biUnion_le_card_mul _ _ _ fun a ha ↦ (D.wit_spec (col.edge a ha)).2.le

lemma Column.disjoint_payload {S Z : Finset W} {b : W} (col : D.Column S b) (hb : b ∉ D.hazard Z) :
    Disjoint (D.payload S b) Z :=
  disjoint_insert_left.mpr ⟨fun h ↦ hb (D.subset_hazard _ h),
    (disjoint_biUnion_left ..).mpr (fun a ha ↦ D.disjoint_wit_of_right (col.edge a ha) hb)⟩

lemma wit_subset_payload {S : Finset W} {a : W} (ha : a ∈ S) (b : W) : D.wit a b ⊆ D.payload S b :=
  fun _ hz ↦ mem_insert_of_mem (mem_biUnion.mpr ⟨a,ha,hz⟩)

lemma Column.disjoint_rows {S : Finset W} {b : W} (col : D.Column S b) : Disjoint S (D.payload S b) := by
  apply disjoint_left.mpr
  intro a ha haz
  rcases mem_insert.mp haz with rfl | hz
  · exact (D.rel_iff.mp (col.edge a ha)).2.1 rfl
  obtain ⟨a',ha',hz⟩ := mem_biUnion.mp hz
  by_cases h : a = a'
  · subst a'; exact D.H.irrefl (D.wit_mem (col.edge a ha) hz).1
  · exact disjoint_left.mp (col.sep a ha a' ha' h) (mem_insert_self ..) (mem_insert_of_mem hz)

end Env
end Erdos713.Routing.BankProof
