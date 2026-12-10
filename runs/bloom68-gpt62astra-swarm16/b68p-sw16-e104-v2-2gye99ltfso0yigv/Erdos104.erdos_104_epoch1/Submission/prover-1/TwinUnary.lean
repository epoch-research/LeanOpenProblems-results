import Submission.TwinPolarWalls
import Submission.TwinPartitionVisits

/-! # Plane partition: TwinUnary -/
noncomputable section
namespace Erdos104.TwinNames
open Polar MvPolynomial TwinBranch TwinPlane TwinPartitionVisits Filter Set
open scoped BigOperators
attribute [local instance low] Classical.propDecidable
variable {S : Finset Plane} {K r : ℕ}
theorem split_image {α δ : Type*} [DecidableEq δ] (E : Finset α) (label : α → δ) (P : α → Prop)
    {C D : ℕ} (hp : ∀ A ⊆ E, (∀ a ∈ A, P a) → (A.image label).card ≤ C)
    (hn : ∀ A ⊆ E, (∀ a ∈ A, ¬P a) → (A.image label).card ≤ D) :
    (E.image label).card ≤ C+D := by
  let A := E.filter P; let B := E.filter (fun a => ¬P a)
  have h : E = A ∪ B := by ext; simp [A,B]; tauto
  calc
    _ = (A.image label ∪ B.image label).card := by conv_lhs => rw [h,Finset.image_union]
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ _ := Nat.add_le_add (hp A (Finset.filter_subset ..) (fun _ h => (Finset.mem_filter.mp h).2))
      (hn B (Finset.filter_subset ..) (fun _ h => (Finset.mem_filter.mp h).2))
theorem image_code {α δ β : Type*} [DecidableEq δ] [DecidableEq β] {E : Finset α}
    {l : α → δ} {v : α → β} (f : β → δ) (h : ∀ e ∈ E, l e = f (v e)) :
    (E.image l).card ≤ (E.image v).card := by
  calc
    _ = ((E.image v).image f).card := by rw [Finset.image_image]; exact congrArg Finset.card (Finset.image_congr h)
    _ ≤ _ := Finset.card_image_le
namespace Wall
variable (d : Wall S K r)
abbrev Idx := (Fin d.len) ⊕ Fin 2
noncomputable def tests : (Idx d) → PlanePoly := Sum.elim d.P ![d.F,pderiv 1 d.F]
noncomputable def w (x : Plane) := word (obs (tests d)) x
lemma cost (hr : 0 < r) : weight (tests d) ≤ 100*r := by
  change (∑ i : Fin d.len ⊕ Fin 2, (1+(Sum.elim d.P ![d.F,pderiv 1 d.F] i).totalDegree)) ≤ _
  rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl,Sum.elim_inr,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := pderiv_degree_le d.F 1
  have := d.degree; have := d.weight; omega
def reg (x : Plane) : Prop := eval x d.F = 0 ∧ eval x (pderiv 1 d.F) ≠ 0
def sg (x : Plane) : Prop := eval x d.F = 0 ∧ eval x (pderiv 1 d.F) = 0
noncomputable def regSites := S.filter (reg d)
noncomputable def singles := d.finite.toFinset
lemma regs {x} : x ∈ regSites d ↔ x ∈ S ∧ reg d x := Finset.mem_filter
lemma sing {x} : x ∈ singles d ↔ sg d x := Set.Finite.mem_toFinset _
lemma reg_cell {x} (hx : reg d x) :
    ∀ z ∈ cell (obs (tests d)) x, eval z d.F = 0 ∧ eval z (pderiv 1 d.F) ≠ 0 :=
  regular_cell_of_tests (PA := tests d) (F := d.F) ⟨.inr 0,rfl⟩ ⟨.inr 1,rfl⟩ hx
abbrev cellBudget := (8*(∑ j, (tests d j).totalDegree)+9)^2
lemma budget (hr : 0 < r) {J : ℕ} (hr' : r^2 ≤ 4*J) : cellBudget d ≤ 3000000*J := by
  have hh := (degreeSum_le_weight (tests d)).trans (cost d hr)
  calc
    _ ≤ (809*r)^2 := Nat.pow_le_pow_left (by omega) _
    _ = 654481 * r^2 := by rw [mul_pow]; rfl
    _ ≤ _ := by omega
lemma singles_le : (singles d).card ≤ cellBudget d := by
  let U : Fin 2 → PlanePoly := ![d.F,pderiv 1 d.F]
  have hu : {x | word (obs U) x = 0} = {x : Plane | sg d x} := by
    ext x
    change (word (obs U) x = 0) ↔ _
    rw [_root_.funext_iff,Fin.forall_fin_two]; simp [sg,word,obs,U,sign_eq_zero_iff]
  have hf : {x | word (obs U) x = 0}.Finite := hu ▸ d.finite
  have hh := finite_word_count U 0 hf
  rw [hu] at hh
  have hd : (∑ i, (U i).totalDegree) ≤ ∑ i, ((tests d) i).totalDegree := by
    rw [Fintype.sum_sum_type]; apply Nat.le_add_left
  exact (Set.ncard_eq_toFinset_card _ d.finite).symm.le.trans
    (hh.trans (Nat.pow_le_pow_left (by omega) _))
lemma words_card (A : Finset Plane) : (A.image (w d)).card ≤ cellBudget d := by
  let f := obs (tests d)
  let read := fun (U : Set Plane) => w d (Classical.epsilon U)
  have hh := image_code (E := A) (v := cell f) (l := w d) read (fun x _ => by
    have hz : Classical.epsilon (cell f x) ∈ cell f x := Classical.epsilon_spec (p := fun z => z ∈ cell f x) ⟨x,mem_cell _ _⟩
    exact ((connectedComponentIn_subset {z | w d z = w d x} x) hz).symm)
  have hc := card_subrange (tests d) (A.image (cell f)) (by
    rintro _ h; obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h; exact Set.mem_range_self _)
  simpa only [Nat.add_assoc,Fintype.card_fin, Nat.reduceMul, Nat.reduceAdd] using hh.trans hc
abbrev Names := ((Idx d) → SignType) ⊕ ((Set Plane × ℕ) ⊕ Plane)
structure NamesData where
  l : Plane → Set Plane × ℕ
  M : Unary (regSites d) (tests d) l
  width : ∀ v, ((regSites d).filter (fun x => l x = v)).card ≤ K
  count : ((regSites d).image l).card ≤ cellBudget d + S.card/K
  cuts : M.cuts.card ≤ cellBudget d + S.card/K
lemma namesData (hK : 0<K) : Nonempty (NamesData d) := by
  obtain ⟨l,M,h1,h2,h3⟩ := upright_unary (regSites d) (tests d) d.F hK (fun _ h => reg_cell d ((regs d).1 h).2)
  have le := Nat.add_le_add_left (k := cellBudget d) (Nat.div_le_div_right (Finset.card_filter_le S (reg d)) (c := K))
  exact ⟨⟨l,M,h1,h2.trans le,h3.trans le⟩⟩
namespace NamesData
variable {d} (D : NamesData d)
noncomputable def name (x : Plane) : Names d :=
  if reg d x then .inr (.inl (D.l x)) else if sg d x then .inr (.inr x) else .inl (w d x)
lemma regular {x} (h : reg d x) : D.name x = .inr (.inl (D.l x)) := by simp [name,h]
lemma singular {x} (h : sg d x) : D.name x = .inr (.inr x) := by
  have hr : ¬reg d x := fun hr => hr.2 h.2
  simp [name,hr,h]
lemma strict {x} (h : eval x d.F ≠ 0) : D.name x = .inl (w d x) := by
  simp [name,reg,sg,h]
lemma strict_of_other {x} (hr : ¬reg d x) (hs : ¬sg d x) : eval x d.F ≠ 0 := by
  intro h; by_cases hz : eval x (pderiv 1 d.F) = 0
  · exact hs ⟨h,hz⟩
  · exact hr ⟨h,hz⟩
lemma of_strict_label {x v} (h : D.name x = .inl v) : w d x = v ∧ eval x d.F ≠ 0 := by
  by_cases hr : reg d x
  · rw [D.regular hr] at h; simp at h
  by_cases hs : sg d x
  · rw [D.singular hs] at h; simp at h
  have ho := strict_of_other hr hs
  rw [D.strict ho] at h
  exact ⟨Sum.inl.inj h,ho⟩
lemma capacity (hK : 0<K) (v : Names d) : (S.filter (fun x => D.name x = v)).card ≤ K := by
  cases v with
  | inl v =>
    let T := S.filter fun x => D.name x = Sum.inl v
    rcases T.eq_empty_or_nonempty with hz|⟨x,hx⟩
    · change T.card ≤ _; simp [hz]
    obtain ⟨hw,hxn⟩ := D.of_strict_label (Finset.mem_filter.mp hx).2
    let u := v ∘ Sum.inl
    have wproj (x : Plane) (h : w d x = v) : hamWord d.P x = u := funext (fun i => congrFun h (.inl i))
    have hne : ∀ i, u i ≠ 0 := by
      intro i h0
      have hz := (congrFun (wproj x hw) i).trans h0
      exact hxn ((d.on_iff x).2 ⟨i,sign_eq_zero_iff.mp hz⟩)
    refine (Finset.card_le_card ?_).trans (d.width u hne)
    intro z hz
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz,wproj _ (D.of_strict_label he).1⟩
  | inr v => cases v with
    | inl v =>
      refine (Finset.card_le_card ?_).trans (D.width v)
      intro z hz
      obtain ⟨hz,h⟩ := Finset.mem_filter.mp hz
      by_cases hr : reg d z
      · rw [D.regular hr] at h
        exact Finset.mem_filter.mpr ⟨(regs d).2 ⟨hz,hr⟩,Sum.inl.inj (Sum.inr.inj h)⟩
      · by_cases hs : sg d z
        · rw [D.singular hs] at h; simp at h
        · rw [D.strict (strict_of_other hr hs)] at h; contradiction
    | inr v =>
      refine ((Finset.card_le_card (t := {v}) ?_).trans_eq (Finset.card_singleton _)).trans hK
      intro z hz
      obtain ⟨_,h⟩ := Finset.mem_filter.mp hz
      by_cases hr : reg d z
      · rw [D.regular hr] at h; simp at h
      by_cases hs : sg d z
      · rw [D.singular hs] at h
        exact Finset.mem_singleton.mpr (Sum.inr.inj (Sum.inr.inj h))
      · rw [D.strict (strict_of_other hr hs)] at h; contradiction
lemma card_names : (S.image D.name).card ≤ 3*cellBudget d + S.card/K := by
  have hk : (S.image D.name).card ≤ (cellBudget d+S.card/K) + (cellBudget d + cellBudget d) := by
    apply split_image S D.name (reg d)
    · intro A ha hr
      refine (image_code (fun v => Sum.inr (Sum.inl v)) (fun x hx => D.regular (hr x hx))).trans ?_
      exact (Finset.card_le_card (Finset.image_subset_image (fun x hx => (regs d).2 ⟨ha hx,hr x hx⟩))).trans D.count
    · intro A _ hnr
      apply split_image A D.name (sg d)
      · intro T _ hs
        refine (image_code (v := id) (fun x => Sum.inr (Sum.inr x)) (fun x hx => D.singular (hs x hx))).trans ?_
        rw [Finset.image_id]; exact (Finset.card_le_card fun x hx => (sing d).2 (hs x hx)).trans (singles_le d)
      · intro T ha hs
        exact (image_code Sum.inl (fun x hx => D.strict (strict_of_other (hnr x (ha hx)) (hs x hx)))).trans (words_card d T)
  omega
end NamesData
end Wall
end Erdos104.TwinNames
