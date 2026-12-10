import Submission.Rigidity713.BinaryFree

/-! # The binary obstruction with only same-role injectivity

A projection from a blown-up ordinary graph need not keep points distinct from
poles of lines. For sufficiently large fields, a common translation of point
abscissas, with the dual shift of line intercepts, avoids all these coincidences
without changing any incidence. Thus the kernel-checked ordinary obstruction
also applies to partwise-injective logical representations.
-/

open SimpleGraph Finset Fintype
open scoped Classical
namespace Rigidity713

/-- The point role in the 7-point/8-line split-Fano graph. -/
def BNode.point : BNode → Bool
  | .a | .b | .c | .p | .q | .r | .s => true
  | _ => false

theorem BNode.roles_of_flag {v other : BNode} (h : v.flag other) :
    v.point = true ∧ other.point = false := by
  cases v <;> cases other <;> simp_all [BNode.flag, BNode.point]

namespace Binary
variable {K : Type*} [Field K]

private def shift (d : K) (pt : Bool) (v : XY K) : XY K :=
  if pt then (v.1 + d, v.2) else (v.1, v.2+d*v.1)

private theorem shift_injective (d : K) (pt : Bool) : Function.Injective (shift d pt) := by
  intro v other h
  cases pt
  · have e₁ : v.1=other.1 := by simpa [shift] using congrArg Prod.fst h
    have e₂ : v.2+d*v.1 = other.2+d*other.1 := congrArg Prod.snd h
    rw [e₁] at e₂
    exact Prod.ext e₁ (add_right_cancel e₂)
  · have e₁ : v.1+d=other.1+d := congrArg Prod.fst h
    exact Prod.ext (add_right_cancel e₁) (by simpa [shift] using congrArg Prod.snd h)

private theorem shift_inc (d : K) {P L : XY K} (h : Inc P L) :
    Inc (shift d true P) (shift d false L) := by
  change P.2+(L.2+d*L.1)=(P.1+d)*L.1
  dsimp [Inc] at h
  linear_combination h

/-- Only labels within each role must have distinct images; images of a point
and a line-pole may agree. We assume field size >56 just to separate roles
by translating, not for the characteristic-two identity itself. -/
theorem no_partwise_realization [Fintype K] [CharP K 2] (hk : 56 < Fintype.card K)
    (f : BNode → XY K)
    (hinj : ∀ v other, v.point = other.point → f v = f other → v=other)
    (hinc : ∀ v other, v.flag other → Inc (f v) (f other)) : False := by
  let P : Finset BNode := univ.filter (fun v => v.point=true)
  let L : Finset BNode := univ.filter (fun v => v.point=false)
  have hp : P.card=7 := by decide
  have hl : L.card=8 := by decide
  let S := (P ×ˢ L).image (fun p => (f p.2).1-(f p.1).1)
  have hs : S.card ≤ 56 := by
    calc
      _ ≤ (P ×ˢ L).card := card_image_le
      _ = 56 := by simp [hp,hl]
  have hn : Sᶜ.Nonempty := by
    rw [← card_pos, card_compl]
    omega
  obtain ⟨d, hd⟩ := hn
  let g (other : BNode) := shift d other.point (f other)
  have sep {v other : BNode} (hv : v.point=true) (hw : other.point=false) : g v ≠ g other := by
    intro he
    have h := congrArg Prod.fst he
    dsimp only [g] at h
    rw [hv,hw] at h
    change (f v).1+d=(f other).1 at h
    apply (mem_compl.mp hd)
    apply mem_image.mpr ⟨(v,other), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv⟩,
      mem_filter.mpr ⟨mem_univ _,hw⟩⟩, ?_⟩
    change (f other).1-(f v).1=d
    linear_combination -h
  have inj : Function.Injective g := by
    intro v other e
    by_cases hwvw : v.point=other.point
    · apply hinj v other hwvw
      apply shift_injective d other.point
      simpa only [g,hwvw] using e
    · cases hv : v.point <;> cases hw : other.point <;> first
        | exact False.elim (hwvw (hv.trans hw.symm))
        | exact False.elim (sep hw hv e.symm)
        | exact False.elim (sep hv hw e)
  have flag {v other : BNode} (e : v.flag other) : (host K).Adj (g v) (g other) := by
    obtain ⟨hv,hw⟩ := BNode.roles_of_flag e
    refine ⟨sep hv hw, ?_⟩
    simpa only [g,hv,hw] using shift_inc d (hinc _ _ e)
  apply (host_free (K:=K))
  refine ⟨⟨⟨g, ?_⟩, inj⟩⟩
  intro v other h
  exact h.elim (fun e => flag e) (fun e => (flag e).symm)

end Binary
end Rigidity713

namespace Rigidity713.Bare

/-- Frame A,B,C,D followed by the three opposite intersections P,Q,R. -/
def points : Fin 7 → BNode := ![.a, .b, .p, .s, .c, .q, .r]
/-- ABP, CDP, ACQ, BDQ, ADR, BCR, PQ, PR. -/
def lines : Fin 8 → BNode := ![.o, .z, .i, .k, .j, .h, .w, .t]

/-- The logical incidence list, ignoring the two-point designations on each row. -/
def flags : Fin 8 → Finset (Fin 7) :=
  ![{0,1,4},{2,3,4},{0,2,5},{1,3,5},{0,3,6},{1,2,6},{4,5},{4,6}]

local instance (u v : BNode) : Decidable (u.flag v) := by
  cases u <;> cases v <;> dsimp [BNode.flag] <;> infer_instance

theorem flag_iff (p : Fin 7) (l : Fin 8) :
    (points p).flag (lines l) ↔ p ∈ flags l := by
  fin_cases p <;> fin_cases l <;> decide

private def val {V : Type*} (pp : Fin 7 → V) (ll : Fin 8 → V) : BNode → V
  | .a => pp 0 | .b => pp 1 | .p => pp 2 | .s => pp 3 | .c => pp 4
  | .q => pp 5 | .r => pp 6 | .o => ll 0 | .z => ll 1 | .i => ll 2
  | .k => ll 3 | .j => ll 4 | .h => ll 5 | .w => ll 6 | .t => ll 7

private lemma val_points {V : Type*} (pp : Fin 7 → V) (ll : Fin 8 → V) (i : Fin 7) :
    val pp ll (points i) = pp i := by fin_cases i <;> rfl
private lemma val_lines {V : Type*} (pp : Fin 7 → V) (ll : Fin 8 → V) (i : Fin 8) :
    val pp ll (lines i) = ll i := by fin_cases i <;> rfl
private lemma point_iff (v : BNode) : v.point = true ↔ ∃ i, points i = v := by
  cases v <;> decide
private lemma line_iff (v : BNode) : v.point = false ↔ ∃ i, lines i = v := by
  cases v <;> decide

/-- Partwise-injective realization from a standard 7-pt × 8-line logical table. -/
theorem no_binary {K : Type*} [Field K] [Fintype K] [CharP K 2] (hk : 56 < Fintype.card K)
    (pp : Fin 7 ↪ Binary.XY K) (ll : Fin 8 ↪ Binary.XY K)
    (h : ∀ p l, p ∈ flags l → Binary.Inc (pp p) (ll l)) : False := by
  apply Binary.no_partwise_realization hk (val pp ll)
  · intro v a' he hv
    cases hc : v.point
    · obtain ⟨i,rfl⟩ := (line_iff v).mp hc
      obtain ⟨j,rfl⟩ := (line_iff a').mp (he.symm.trans hc)
      exact congrArg lines (ll.injective (by simpa only [val_lines] using hv))
    · obtain ⟨i,rfl⟩ := (point_iff v).mp hc
      obtain ⟨j,rfl⟩ := (point_iff a').mp (he.symm.trans hc)
      exact congrArg points (pp.injective (by simpa only [val_points] using hv))
  · intro v a' hf
    obtain ⟨hp,hl⟩ := BNode.roles_of_flag hf
    obtain ⟨i,rfl⟩ := (point_iff v).mp hp
    obtain ⟨j,rfl⟩ := (line_iff a').mp hl
    simpa only [val_points,val_lines] using h i j ((flag_iff _ _).mp hf)

/-- Conversely an ordinary injective `B` supplies the distinct point and line
labels for a compiled-skeleton lift, without any reindexing assumptions. -/
theorem copy_iff {V : Type*} (G : SimpleGraph V) :
    Nonempty (SimpleGraph.Copy B G) ↔ ∃ (pp : Fin 7 ↪ V) (ll : Fin 8 ↪ V),
      (∀ p l, pp p ≠ ll l) ∧ ∀ p l, p ∈ flags l → G.Adj (pp p) (ll l) := by
  constructor
  · rintro ⟨c⟩
    let pp : Fin 7 ↪ V := (⟨points, by decide⟩ : Fin 7 ↪ BNode).trans c.toEmbedding
    let ll : Fin 8 ↪ V := (⟨lines, by decide⟩ : Fin 8 ↪ BNode).trans c.toEmbedding
    refine ⟨pp,ll,fun p l h => ?_, fun p l h => c.toHom.map_adj (Or.inl ((flag_iff _ _).mpr h))⟩
    have e := c.injective h
    exact (show ∀ i j, points i ≠ lines j by decide) p l e
  · rintro ⟨pp,ll,hsep,h⟩
    have hinj : Function.Injective (val pp ll) := by
      intro a' b' he
      rcases Bool.eq_false_or_eq_true a'.point with ha|ha <;>
        rcases Bool.eq_false_or_eq_true b'.point with hb|hb
      all_goals first
        | obtain ⟨i,rfl⟩ := (point_iff _).mp ha
        | obtain ⟨i,rfl⟩ := (line_iff _).mp ha
      all_goals first
        | obtain ⟨j,rfl⟩ := (point_iff _).mp hb
        | obtain ⟨j,rfl⟩ := (line_iff _).mp hb
      all_goals simp only [val_points,val_lines] at he
      all_goals first
        | exact congrArg points (pp.injective he)
        | exact congrArg lines (ll.injective he)
        | exact False.elim (hsep i j he)
        | exact False.elim (hsep j i he.symm)
    have hf {v a' : BNode} (e : v.flag a') : G.Adj (val pp ll v) (val pp ll a') := by
      obtain ⟨hv,ha⟩ := BNode.roles_of_flag e
      obtain ⟨i,rfl⟩ := (point_iff _).mp hv
      obtain ⟨j,rfl⟩ := (line_iff _).mp ha
      simpa only [val_points,val_lines] using h i j ((flag_iff _ _).mp e)
    exact ⟨⟨⟨val pp ll,fun {_ _} e => e.elim hf (fun q => (hf q).symm)⟩,hinj⟩⟩

end Rigidity713.Bare
