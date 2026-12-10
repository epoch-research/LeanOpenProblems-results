import Submission.PathAssembly
import Submission.PathPorts

/-! # A path decomposition with few ends
View each edge as an interval between its smaller and its larger endpoint. At each
smaller endpoint list the intervals in decreasing order, and at each larger endpoint
list them in increasing order. Alternately color pairs in both lists at once. Linking
an incoming member of one pair to an outgoing member of the next gives a partition
into paths of nested intervals. At most three incidents are left open in each list. -/
namespace Erdos184
open SimpleGraph Function Finset
open scoped Classical
namespace MonotonePaths
open PathPorts

variable {E A Z : Type*} [Fintype E] [LinearOrder Z] (key : E → A) (rank : E → Z)
    (hsep : ∀ ⦃e f⦄, key e = key f → rank e = rank f → e = f)

private noncomputable def fOrder (v : A) : LinearOrder {e // key e = v} :=
  LinearOrder.lift' (fun t : {e // key e = v} => rank t.1)
    (fun x y h => Subtype.ext (hsep (x.2.trans y.2.symm) h))
private noncomputable def enum (v : A) : Fin (Fintype.card {e // key e = v}) ≃ {e // key e = v} := by
  let : LinearOrder {e // key e = v} := fOrder key rank @hsep v
  exact (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv
noncomputable def bundle : Bundle E A :=
  ⟨key,fun v => Fintype.card {e // key e = v},enum key rank @hsep⟩
lemma sorted (v : A) {i j : Fin (Fintype.card {e // key e = v})} (hij : i < j) :
    rank ((bundle key rank @hsep).elem v i) < rank ((bundle key rank @hsep).elem v j) := by
  let : LinearOrder {e // key e = v} := fOrder key rank @hsep v
  exact (Fintype.orderIsoFinOfCardEq {e // key e = v} rfl).strictMono hij
lemma next_sorted (χ : E → Bool) {b : Bool} {e f : E} (h : (bundle key rank @hsep).Next χ b e f) :
    rank e < rank f := by
  rcases h with ⟨v,i,j,rfl,rfl,hij⟩
  exact sorted key rank @hsep v (Index.next_lt hij)
end MonotonePaths

set_option maxHeartbeats 500000 in
/-- Partition a graph into nonempty edge-disjoint simple paths with at most six ends
at any vertex, in particular with at most six times as many paths as vertices. -/
theorem exists_path_partition {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset (PackedPath G), Set.PairwiseDisjoint (D : Set (PackedPath G)) (fun P => P.walk.edgeSet) ∧
    (⋃ P ∈ D, P.walk.edgeSet) = G.edgeSet ∧ D.card ≤ 6 * Fintype.card V ∧
    ∀ v, (D.filter fun p => p.src = v ∨ p.dst = v).card ≤ 6 := by
  classical
  let : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let E := {p : V × V // p.1 < p.2 ∧ G.Adj p.1 p.2}
  let lo (e : E) := e.1.1
  let hi (e : E) := e.1.2
  have hsep {e f : E} (h₁ : lo e = lo f) (h₂ : hi e = hi f) : e=f := Subtype.ext (Prod.ext h₁ h₂)
  let hrank (e : E) : Vᵒᵈ := OrderDual.toDual (hi e)
  have hsR {e f : E} (h1 : lo e = lo f) (h2 : hrank e = hrank f) : e=f := hsep h1 h2
  let R := MonotonePaths.bundle lo hrank @hsR
  have hsC {e f : E} (h1 : hi e = hi f) (h2 : lo e = lo f) : e=f := hsep h2 h1
  let C := MonotonePaths.bundle hi lo @hsC
  obtain ⟨χ,hr,hc⟩ := exists_flip_coloring R.flip C.flip R.flip_invol C.flip_invol
  let rn := R.Next χ false
  let cn := C.Next χ true
  let st (e f : E) := rn e f ∨ cn e f
  have hL {e f : E} (h : rn e f) : lo e = lo f ∧ hi f < hi e ∧ χ e = false ∧ χ f = true := by
    obtain ⟨he,hf⟩ := R.next_color _ _ h
    exact ⟨R.key_next _ _ h,MonotonePaths.next_sorted lo hrank @hsR χ h,he,by simpa using hf⟩
  have hH {e f : E} (h : cn e f) : hi e = hi f ∧ lo e < lo f ∧ χ e = true ∧ χ f = false := by
    obtain ⟨he,hf⟩ := C.next_color _ _ h
    exact ⟨C.key_next _ _ h,MonotonePaths.next_sorted hi lo @hsC χ h,he,by simpa using hf⟩
  let a (e : E) := if χ e then lo e else hi e
  let b (e : E) := if χ e then hi e else lo e
  let region (e : E) := Set.Icc (lo e) (hi e)
  have hlt (e : E) : lo e < hi e := e.2.1
  have hadj (e : E) : G.Adj (lo e) (hi e) := e.2.2
  have mema (e : E) : a e ∈ region e := by cases H : χ e <;> simp [a,region,H,(hlt e).le]
  have memb (e : E) : b e ∈ region e := by cases H : χ e <;> simp [b,region,H,(hlt e).le]
  have incl {e f : E} (h : st e f) : region f ⊆ region e := by
    rcases h with h|h
    · obtain ⟨he,hle,_,_⟩ := hL h
      exact Set.Icc_subset_Icc he.le hle.le
    · obtain ⟨he,hle,_,_⟩ := hH h
      exact Set.Icc_subset_Icc hle.le he.ge
  have lost {e f : E} (h : st e f) : a e ∉ region f := by
    rcases h with h|h
    · obtain ⟨_,hle,he,_⟩ := hL h
      simpa [a,he,region] using fun _ => hle.not_ge
    · obtain ⟨_,hle,he,_⟩ := hH h
      simp [a,he,region,hle.not_ge]
  let S : PathAssembly.System G E := {
    a := a, b := b, region := region, step := st,
    adj := fun e => by cases H : χ e <;> simp only [a,b,H,reduceCtorEq,ite_true,ite_false] <;> first | exact hadj e | exact (hadj e).symm
    mema := mema, memb := memb, subregion := @incl, lost := @lost
    target := fun {e f} h => by
      rcases h with h|h
      · obtain ⟨H,_,he,hf⟩ := hL h
        simp [b,a,he,hf,H]
      · obtain ⟨H,_,he,hf⟩ := hH h
        simp [b,a,he,hf,H]
    forward := fun {e f g} h h' => by
      rcases h with h|h <;> rcases h' with h'|h'
      · exact R.next_right_unique χ false hr h h'
      · have := (hL h).2.2.1; have := (hH h').2.2.1; simp_all
      · have := (hH h).2.2.1; have := (hL h').2.2.1; simp_all
      · exact C.next_right_unique χ true hc h h'
    backward := fun {e f g} h h' => by
      rcases h with h|h <;> rcases h' with h'|h'
      · exact R.next_left_unique χ false hr h h'
      · have := (hL h).2.2.2; have := (hH h').2.2.2; simp_all
      · have := (hH h).2.2.2; have := (hL h').2.2.2; simp_all
      · exact C.next_left_unique χ true hc h h'
    level := fun e => (region e).ncard, maxLevel := Nat.card V,
    le_max := fun e => Set.ncard_le_card _,
    lt_level := fun {_ _} h => Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (incl h)).mpr ⟨_,mema _,lost h⟩)
  }
  have key (e : E) : PathAssembly.key S e = s(lo e,hi e) := by
    change s(a e,b e) = _
    cases H : χ e <;> simp [a,b,H,Sym2.eq_swap]
  let bad (v : V) := R.bad χ false v ∪ C.bad χ true v
  apply PathAssembly.partition S _ _ bad 6 _ _ _
  · intro z
    induction z using Sym2.ind with
    | _ u v =>
      intro he
      have had := G.mem_edgeSet.mp he
      rcases lt_or_gt_of_ne had.ne with h|h
      · exact ⟨⟨(u,v),h,had⟩,key _⟩
      · exact ⟨⟨(v,u),h,had.symm⟩,(key _).trans Sym2.eq_swap⟩
  · intro e f he
    simp only [key,Sym2.eq_iff] at he
    rcases he with ⟨h,g⟩|⟨h,g⟩
    · exact hsep h g
    · exact False.elim ((hlt f).not_ge (by rw [← h,← g]; exact (hlt e).le))
  · intro v
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (R.bad_card χ false hr v) (C.bad_card χ true hc v))
  · intro e he
    change ¬∃ i, rn i e ∨ cn i e at he
    change e ∈ bad (a e)
    cases hx : χ e
    · rw [show a e = hi e by simp [a,hx]]
      exact Finset.mem_union_right _ (C.no_prev_mem χ true hc (by simp [hx]) (fun ⟨i,h⟩ => he ⟨i,.inr h⟩))
    · rw [show a e = lo e by simp [a,hx]]
      exact Finset.mem_union_left _ (R.no_prev_mem χ false hr (by simp [hx]) (fun ⟨i,h⟩ => he ⟨i,.inl h⟩))
  · intro e he
    change ¬∃ i, rn e i ∨ cn e i at he
    change e ∈ bad (b e)
    cases hx : χ e
    · rw [show b e = lo e by simp [b,hx]]
      exact Finset.mem_union_left _ (R.no_next_mem χ false hr hx (fun ⟨i,h⟩ => he ⟨i,.inl h⟩))
    · rw [show b e = hi e by simp [b,hx]]
      exact Finset.mem_union_right _ (C.no_next_mem χ true hc hx (fun ⟨i,h⟩ => he ⟨i,.inr h⟩))
end Erdos184
