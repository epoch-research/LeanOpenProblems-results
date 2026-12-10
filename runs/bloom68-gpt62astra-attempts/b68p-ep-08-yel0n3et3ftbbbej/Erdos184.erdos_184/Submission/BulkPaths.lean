import Submission.BulkBasic

/-! Long paths in an edge finset and the double count of the final remainder. -/
namespace EG.Bulk
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

structure Plain (W : Finset V) (E : ES V) (Q : List V) : Prop where
  nodup : Q.Nodup
  chain : Q.IsChain (link E)
  inside : ∀ x ∈ Q, x ∈ W

omit [DecidableEq V] in
lemma max_list {F : List V → Prop} {W : Finset V} (hx : ∃ Q, F Q)
    (hb : ∀ Q, F Q → Q.length ≤ W.card) : ∃ Q, F Q ∧ ∀ Q', F Q' → Q'.length ≤ Q.length := by
  classical
  let P (n : ℕ) := ∃ Q, F Q ∧ Q.length = n
  obtain ⟨q,hq⟩ := hx
  obtain ⟨Q,hQ,h⟩ := Nat.findGreatest_spec (P := P) (hb q hq) ⟨q,hq,rfl⟩
  exact ⟨Q,hQ,fun Q' h' => h ▸ Nat.le_findGreatest (P := P) (hb Q' h') ⟨Q',h',rfl⟩⟩

lemma Plain.length_le {E : ES V} {W : Finset V} {Q : List V} (hp : Plain W E Q) :
    Q.length ≤ W.card := by
  rw [← List.toFinset_card_of_nodup hp.nodup]
  exact card_le_card fun x hx => hp.inside x (List.mem_toFinset.mp hx)

/-- Degeneracy bound in the same ambient vertex type; `L` counts vertices, not edges. -/
theorem no_long {W : Finset V} {E : ES V} (h : On W E) (L : ℕ)
    (short : ∀ Q, Plain W E Q → Q.length ≤ L) : E.card ≤ W.card * L := by
  classical
  induction W using Finset.strongInduction generalizing E with
  | H W ih =>
    by_cases hn : W.Nonempty
    · obtain ⟨z,hz⟩ := hn
      have hz' : Plain W E [z] := ⟨by simp, .singleton _, by simpa using hz⟩
      obtain ⟨Q,hQ,hm⟩ := max_list (F := Plain W E) ⟨[z],hz'⟩ (fun _ hh => hh.length_le)
      have h1 := hm [z] hz'
      cases Q with
      | nil => simp at h1
      | cons x q =>
        have hxW := hQ.inside x List.mem_cons_self
        have hd : nb W E x ⊆ (x :: q).toFinset := by
          intro y hy
          obtain ⟨hyw,hxy⟩ := mem_filter.mp hy
          by_contra hnot
          have hnot' : y ∉ x :: q := fun hy' => hnot (List.mem_toFinset.mpr hy')
          have hlong : Plain W E (y :: x :: q) := by
            refine ⟨List.nodup_cons.mpr ⟨hnot',hQ.nodup⟩, .cons_cons ?_ hQ.chain, ?_⟩
            · simpa [link, Sym2.eq_swap] using hxy
            · intro a ha
              rcases List.mem_cons.mp ha with rfl | ha
              · exact hyw
              · exact hQ.inside _ ha
          simpa using hm _ hlong
        have hdeg : (inc E x).card ≤ L := (inc_card h x).le.trans ((card_le_card hd).trans
          ((List.toFinset_card_le _).trans (short _ hQ)))
        let F := E \ inc E x
        have hF : On (W.erase x) F := by
          intro e hef
          obtain ⟨he,he'⟩ := mem_sdiff.mp hef
          refine ⟨(h e he).1, fun y hy => mem_erase.mpr ⟨?_, (h e he).2 hy⟩⟩
          rintro rfl
          exact he' (mem_filter.mpr ⟨he, Sym2.mem_toFinset.mp hy⟩)
        have hb := ih (W.erase x) (erase_ssubset hxW) hF (fun q hq => short q ⟨hq.nodup,
          hq.chain.imp (fun _ _ hh => (mem_sdiff.mp hh).1), fun a ha => (mem_erase.mp (hq.inside a ha)).2⟩)
        have heq := card_sdiff_add_card_eq_card (filter_subset (fun e : Sym2 V => x ∈ e) E)
        change F.card + (inc E x).card = E.card at heq
        have hw : W.card = (W.erase x).card + 1 := (card_erase_add_one hxW).symm
        rw [hw, Nat.add_mul, one_mul]
        omega
    · have h0 : W = ∅ := not_nonempty_iff_eq_empty.mp hn
      have he0 : E = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro e he
        induction e using Sym2.ind with
        | h a b => simpa [h0] using (On.endpoints_mem h he).1)
      simp [he0]

open scoped Classical in
/-- For the *final* surviving edges, enough rounds avoid both endpoints to bound their total.
`hload` follows because each visit uses a fresh edge at the vertex. `havoid` follows
from maximality of the chain in each round and the short-path edge bound. -/
theorem round_count {V I : Type*} [DecidableEq V] (n L : ℕ) (hn : 0 < n)
    (E : Finset (Sym2 V)) (rs : Finset I) (A : I → Finset V)
    (hr : rs.card = 4 * n)
    (hload : ∀ v : V, (rs.filter fun i => v ∈ A i).card ≤ n)
    (havoid : ∀ i ∈ rs, (E.filter fun e => Disjoint e.toFinset (A i)).card ≤ n * L) :
    E.card ≤ 2 * n * L := by
  classical
  let rel (e : Sym2 V) (i : I) : Prop := Disjoint e.toFinset (A i)
  have low (e : Sym2 V) : 2 * n ≤ (rs.filter (rel e)).card := by
    induction e using Sym2.ind with
    | h a b =>
      have sub : (rs.filter fun i => ¬rel s(a,b) i) ⊆
          (rs.filter fun i => a ∈ A i) ∪ (rs.filter fun i => b ∈ A i) := by
        intro i hi
        obtain ⟨hi, hh⟩ := Finset.mem_filter.mp hi
        simp [rel, Finset.disjoint_left] at hh
        by_cases ha : a ∈ A i
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, ha⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hh ha⟩)
      have hbad := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      have htotal := Finset.card_filter_add_card_filter_not (s := rs) (p := rel s(a,b))
      have ha := hload a
      have hb := hload b
      omega
  have hmul : E.card * (2 * n) ≤ rs.card * (n * L) :=
    Finset.card_mul_le_card_mul rel (fun e _ => low e) (fun i hi => havoid i hi)
  apply Nat.le_of_mul_le_mul_right (c := 2*n) _ (by omega)
  calc
    E.card * (2*n) ≤ rs.card * (n * L) := hmul
    _ = 2 * n * L * (2*n) := by rw [hr]; ring



end EG.Bulk
