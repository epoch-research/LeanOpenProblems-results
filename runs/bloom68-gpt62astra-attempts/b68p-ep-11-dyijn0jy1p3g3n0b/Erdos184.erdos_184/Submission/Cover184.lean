import Submission.Cover184Prep
import Submission.Cover184Fill
import Submission.Cover184Lift

/-!
# Cycles and edges for graphs with a small vertex cover

`EG184.small_vertex_cover` is the small exceptional cover lemma. Its explicit
version `EG184.small_vertex_cover_bound` uses the absolute constant `7`.

We use the star-path and template idea of “A small exceptional cover is
affordable”, but balance *individual pairs*, not whole stars. At each vertex
off the cover, pair its neighbors. Each pair alternately supplies or requests
its ordered type. Thread all requested pairs at this vertex into one cycle
on their endpoints. The extra slots (between successive pairs) are matched in
number and type by the extra paths supplied through the vertex. After all
vertices the surplus is at most one token per type.

There are at most `a²` types for `a` cover vertices. Add `a` dummy tokens per
type, with zero edge footprint. Every slot can now be filled without repeating
a real intermediate vertex: at most `a` colors are forbidden in its template,
and a given type and real color describes a unique actual path. Each template
with only real tokens lifts to a simple cycle. Every other template costs at
most `2a` single edges and consumes at least one of the `a³` dummies. Finally
spend the leftover tokens, the odd edges, and the edges internal to the cover.
All footprint equalities are **multiset** equalities, not just equalities of
edge supports.
-/

namespace EG184
namespace CoverPacking

variable {V : Type*}

private theorem missing_add (P S : Multiset (Token V)) : missing (P + S) = missing P + missing S := by
  classical simp only [missing, Multiset.filter_add, Multiset.card_add]

open scoped Classical in
/-- Fill the targets recursively. Keep the prescribed type surplus `R` for
fresh-color choices, and charge bad targets to the dummies actually consumed. -/
private theorem pack (A : Finset V) (Q : Multiset (List V)) (P : Multiset (Token V))
    (R : Multiset (V × V)) (he : keys P = demand Q + R)
    (hs : ∀ k ∈ A ×ˢ A, A.card ≤ R.count k) (hn : (tracks P).Nodup)
    (hc : ∀ t ∈ P, ∀ z, t.2 = some z → z ∉ A) (hq : ∀ l ∈ Q, Pattern A l) :
    ∃ D : Multiset (List V), feet D = tracks P ∧ (∀ p ∈ D, good p) ∧
      D.card ≤ Q.card + 2 * A.card * missing P + 2 * R.card := by
  classical
  induction Q using Multiset.induction generalizing P with
  | empty =>
    have hcard : P.card = R.card := by simpa only [keys, Multiset.card_map, demand,
      Multiset.zero_bind, zero_add] using congrArg Multiset.card he
    obtain ⟨D,hD,hg,hcD⟩ := singles (tracks P)
    refine ⟨D,hD,hg,?_⟩
    rw [hcD]; have hle := tracks_card_le P; omega
  | cons l Q ih =>
    obtain ⟨hp,hQ⟩ := Multiset.forall_mem_cons.mp hq
    obtain ⟨L,S,hpool,hkeys,hS,hd⟩ := fill (slots l) P (demand Q + R)
      (by simpa only [demand, Multiset.cons_bind, add_assoc] using he) hn (by
        intro k hk
        rw [length_slots, Multiset.count_add]
        exact hp.length_le.trans ((hs k (hp.slot_mem hk)).trans (Nat.le_add_left ..)))
    have hleL : (L : Multiset (Token V)) ≤ P := by rw [hpool]; exact le_self_add
    have hleS : S ≤ P := by rw [hpool]; exact le_add_self
    obtain ⟨D,hD,hg,hcD⟩ := render hp L hkeys hd (fun t ht => hc t (Multiset.mem_of_le hleL ht))
    obtain ⟨F,hF,hf,hcF⟩ := ih S hS (Multiset.nodup_of_le (tracks_le hleS) hn)
      (fun t ht => hc t (Multiset.mem_of_le hleS ht)) hQ
    refine ⟨D + F, ?_, fun p hm => (Multiset.mem_add.mp hm).elim (hg p) (hf p), ?_⟩
    · rw [hpool]
      exact (Multiset.add_bind ..).trans ((congrArg₂ (·+·) hD hF).trans (Multiset.add_bind ..).symm)
    · rw [hpool, missing_add, Nat.mul_add, Multiset.card_add, Multiset.card_cons]; omega

/-- With zero-footprint padding, the original type balance becomes the
reserve inequality for `pack`. The padding carries no graph assumption. -/
private theorem pack_prepared {A B : Finset V} {E : Finset (Sym2 V)} (d : Prep A B E) :
    ∃ D : Multiset (List V), parts E D ∧ (∀ p ∈ D, good p) ∧
      D.card ≤ 2 * B.card + 3 * A.card ^ 2 + 2 * A.card ^ 3 + 2 * A.card ^ 4 := by
  classical
  let K := A ×ˢ A
  let X := A.card • K.val
  let F : Multiset (Token V) := X.map (fun k => (k,none))
  have hf : tracks F = 0 := by simp [tracks, F, Multiset.bind_map, track]
  have hk : keys F = X := by
    dsimp only [keys, F]; rw [Multiset.map_map]; exact Multiset.map_id _
  have hP : tracks (d.P + F) = tracks d.P := by
    rw [tracks, Multiset.add_bind]; change tracks d.P + tracks F = _; rw [hf, add_zero]
  have he : keys (d.P + F) = demand d.Q + (d.R.val + X) := by
    change (d.P + F).map Prod.fst = _
    rw [Multiset.map_add]; change keys d.P + keys F = _; rw [d.balance, hk, add_assoc]
  have hs (k : V × V) (h : k ∈ K) : A.card ≤ (d.R.val + X).count k := by
    simp only [Multiset.count_add, X, Multiset.count_nsmul,
      Multiset.count_eq_one_of_mem K.nodup h, Nat.mul_one, Nat.le_add_left]
  have hnd : (tracks (d.P + F)).Nodup := by
    rw [hP]; exact Multiset.nodup_of_le (le_self_add.trans_eq d.total) E.nodup
  obtain ⟨G,heG,hgG,hcG⟩ := pack A d.Q (d.P + F) (d.R.val + X) he hs hnd (by
    intro t ht z hz
    rcases Multiset.mem_add.mp ht with hp | hF
    · obtain ⟨w,hw,hwa⟩ := d.real t hp
      exact Option.some.inj (hw.symm.trans hz) ▸ hwa
    · obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hF; contradiction) d.patterns
  obtain ⟨J,heJ,hgJ,hcJ⟩ := singles d.loss
  refine ⟨G+J, (Multiset.add_bind ..).trans ((congrArg₂ (·+·) (heG.trans hP) heJ).trans d.total),
    fun p hm => (Multiset.mem_add.mp hm).elim (hgG p) (hgJ p), ?_⟩
  have hmP : missing d.P = 0 := by
    rw [missing, Multiset.filter_eq_nil.mpr ?_, Multiset.card_zero]
    intro t ht; obtain ⟨z,hz,_⟩ := d.real t ht; simp [hz]
  have hX : X.card = A.card ^ 3 := by
    simp only [X, Multiset.card_nsmul, ← Finset.card_def, K, Finset.card_product]; ring
  have hm : missing (d.P + F) ≤ A.card ^ 3 := by
    have hcF : F.card = A.card ^ 3 := (Multiset.card_map ..).trans hX
    rw [missing_add, hmP, zero_add, ← hcF]
    exact Multiset.card_le_card (Multiset.filter_le ..)
  have hR : d.R.card ≤ A.card ^ 2 := by
    simpa only [Finset.card_product, pow_two] using Finset.card_le_card d.types
  rw [Multiset.card_add] at hcG
  have hbound := (Nat.add_le_add hcG d.nloss).trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add d.nQ (Nat.mul_le_mul_left _ hm))
    (Nat.mul_le_mul_left 2 (Nat.add_le_add hR hX.le))) _)
  rw [Multiset.card_add, hcJ]
  apply hbound.trans_eq
  ring

end CoverPacking

universe u

/-- Explicit small-cover bound on any vertex type. Every edge is supported on
`U` and meets `A`. The `proper` assumption rules out loops in the single-edge
pieces; the counting argument itself does not require it. -/
theorem small_vertex_cover_bound {V : Type u} (U A : Finset V) (E : Finset (Sym2 V))
    (hA : A ⊆ U) (_hE : proper E) (hU : ∀ e ∈ E, ∀ x ∈ e, x ∈ U)
    (hcover : ∀ e ∈ E, ∃ x ∈ e, x ∈ A) :
    bound E (7 * ((U.card : ℝ) + (A.card : ℝ) ^ 4)) := by
  classical
  let B := U \ A
  obtain ⟨d⟩ := CoverPacking.prepare A B E Finset.sdiff_disjoint (by
    intro e he x hx
    by_cases h : x ∈ A
    · exact Or.inl h
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hU e he x hx,h⟩)) hcover
  obtain ⟨D,hD,hg,hc⟩ := CoverPacking.pack_prepared d
  have hB : B.card + A.card = U.card := Finset.card_sdiff_add_card_eq_card hA
  have hpow (k : ℕ) (hk : 0 < k) (h4 : k ≤ 4) : A.card ^ k ≤ A.card ^ 4 := by
    by_cases h : A.card = 0
    · simp [h, hk.ne']
    · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero h) h4
  refine ⟨D,hD,hg,?_⟩
  have h2 := hpow 2 (by decide) (by decide)
  have h3 := hpow 3 (by decide) (by decide)
  exact_mod_cast (show D.card ≤ 7 * (U.card + A.card ^ 4) by omega)

/-- Uniform `O(N + a⁴)` theorem. No finiteness of the ambient type or
additional graph-theoretic input is required. -/
theorem small_vertex_cover : ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} (U A : Finset V) (E : Finset (Sym2 V)), A ⊆ U → proper E →
      (∀ e ∈ E, ∀ x ∈ e, x ∈ U) → (∀ e ∈ E, ∃ x ∈ e, x ∈ A) →
      bound E (C * ((U.card : ℝ) + (A.card : ℝ) ^ 4)) :=
  ⟨7, by norm_num, @small_vertex_cover_bound⟩

end EG184
